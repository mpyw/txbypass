// Package txcloser tells which instructions may end a transaction.
//
// A transaction ends when a method named Commit or Rollback is called on
// it, or on a field of it, as pop's tx.TX.Commit(). It may also end inside
// a function it is given. A function of this package is read to see
// whether it ends the parameter. A function of another package says so in
// a fact, which the analysis of its package exports. A function literal
// that is called is read as a function whose free variables are what it
// binds.
//
// In the function that holds the begin, a transaction that goes where this
// analysis does not follow, into a field, a map as a key or a value, a
// channel, even in a select, or a function literal that is given away, may be ended by code it does not read. That counts as
// an end too, so that nothing is reported after it. Inside a helper, only
// an end the helper writes counts: a library's own methods store their
// receiver in many places, and would otherwise seem to end it. A
// transaction given to a function value or an interface method, whose body
// is not known, is taken to stay open.
package txcloser

import (
	"go/types"
	"slices"

	"golang.org/x/tools/go/analysis"
	"golang.org/x/tools/go/ssa"

	"github.com/mpyw/txbypass/internal/declared"
	"github.com/mpyw/txbypass/internal/directive"
	"github.com/mpyw/txbypass/internal/fact"
	"github.com/mpyw/txbypass/internal/handle"
	"github.com/mpyw/txbypass/internal/program"
	"github.com/mpyw/txbypass/internal/txcall"
)

// Closer answers whether instructions end a transaction, for one pass.
type Closer struct {
	pass  *analysis.Pass
	paths *handle.Paths
	// decl tells what is declared, and which types are transactions.
	decl *declared.Set
	// ends holds, for each function asked about, the inputs a declaration
	// or a fact of another package says it ends, since every call is asked
	// about.
	ends map[*types.Func]closerEnds
	// known holds, for each function and root that has been asked about,
	// whether the function ends the transaction rooted at that parameter or
	// free variable. Every answer starts false and only turns true, in a
	// least fixpoint over all of them.
	known map[closerKey]bool
	// order lists the keys of known in the order they were asked about, so
	// that the fixpoint reads them the same way each time.
	order []closerKey
	// settled is how many keys of order are final. A completed fixpoint
	// leaves its keys final: a key they read was pulled into it. A later
	// fixpoint reads only the keys after them.
	settled int
	// solving reports that the fixpoint is being computed. A key asked about
	// then answers what is known so far, and is read in the same pass.
	solving bool
	// reads counts the reads of a function (rootEndsRead). They are at most
	// one for each key, and one more for each key that ends (#65): the
	// differential test holds the count to the Lean model's.
	reads int
}

// closerEnds is the inputs a declared function ends: all of them, or
// those in params, the receiver of a method as 0.
type closerEnds struct {
	all    bool
	params []int
}

// closerKey is a function, and the parameter or free variable of it that
// holds a transaction.
type closerKey struct {
	fn   *ssa.Function
	root ssa.Value
}

// New is a Closer for pass, which reads handles through paths. decl tells
// the functions declared to end every transaction they are given, and the
// types whose values are transactions.
func New(pass *analysis.Pass, paths *handle.Paths, decl *declared.Set) *Closer {
	return &Closer{pass: pass, paths: paths, decl: decl, ends: make(map[*types.Func]closerEnds), known: make(map[closerKey]bool)}
}

// Ends reports whether instr may end the transaction tx, which is any of
// the handles in txs. A deferred call does not end it where it is written:
// it runs when the function returns.
func (c *Closer) Ends(instr ssa.Instruction, txs []handle.Path) bool {
	if _, ok := instr.(*ssa.Defer); ok {
		return false
	}
	if call, ok := instr.(ssa.CallInstruction); ok {
		return c.callEnds(call.Common(), txs)
	}
	return c.escapes(instr, txs)
}

// escapes reports whether instr gives the transaction where this analysis
// does not follow it.
func (c *Closer) escapes(instr ssa.Instruction, txs []handle.Path) bool {
	switch instr := instr.(type) {
	case *ssa.Store:
		// A store into a variable of the function moves nothing out of
		// reach. Any other store gives the transaction away.
		_, local := instr.Addr.(*ssa.Alloc)
		return !local && c.within(instr.Val, txs)
	case *ssa.Send:
		return c.within(instr.X, txs)
	case *ssa.MapUpdate:
		return c.within(instr.Key, txs) || c.within(instr.Value, txs)
	case *ssa.Select:
		return slices.ContainsFunc(instr.States, func(st *ssa.SelectState) bool {
			return st.Dir == types.SendOnly && c.within(st.Send, txs)
		})
	case *ssa.MakeClosure:
		return c.closureGivenAway(instr, txs, false)
	}
	return false
}

// callEnds reports whether a call may end the transaction.
func (c *Closer) callEnds(call *ssa.CallCommon, txs []handle.Path) bool {
	if c.declaredEnds(call, txs) {
		return true
	}
	if recv, name, ok := receiver(call); ok && txcall.Ending(name) && !takesFunc(call.Signature()) && c.within(recv, txs) {
		return true
	}
	fn := call.StaticCallee()
	if fn == nil {
		return false
	}
	// declaredEnds already read the exported fact of a function with
	// no body here. Check the type before walking the argument too.
	// Walking every receiver of a filter chain reads every prefix (#265).
	callee := fn
	if origin := fn.Origin(); origin != nil {
		callee = origin
	}
	if callee.Blocks != nil {
		for i, arg := range call.Args {
			if c.decl.Holds(arg.Type()) && c.within(arg, txs) && c.rootEnds(callee, callee.Params[i]) {
				return true
			}
		}
	}
	if mc, ok := call.Value.(*ssa.MakeClosure); ok {
		for i, b := range mc.Bindings {
			if c.within(b, txs) && c.rootEnds(fn, fn.FreeVars[i]) {
				return true
			}
		}
	}
	return false
}

// declaredEnds reports whether call calls a function declared to end what
// it is given, and gives it the transaction. A declaration of another
// package says so in its fact, which an interface method has too: its body
// is never read. The fact is read whatever the transaction's type, as a
// declared begin may return one with no method txbypass knows ends it.
func (c *Closer) declaredEnds(call *ssa.CallCommon, txs []handle.Path) bool {
	var fn *types.Func
	if call.IsInvoke() {
		fn = call.Method
	} else if callee := call.StaticCallee(); callee != nil {
		fn, _ = callee.Object().(*types.Func)
	}
	if fn == nil {
		return false
	}
	e, ok := c.ends[fn]
	if !ok {
		var f fact.Closes
		e.all = c.decl.Declares(directive.KindCloses, fn)
		if !e.all && fn.Pkg() != c.pass.Pkg && c.pass.ImportObjectFact(fn.Origin(), &f) {
			e.params = f.Params
		}
		c.ends[fn] = e
	}
	ends := func(i int) bool { return e.all || slices.Contains(e.params, i) }
	// The receiver of an interface method is parameter 0, and not in Args.
	first := 0
	if call.IsInvoke() {
		if ends(0) && c.within(call.Value, txs) {
			return true
		}
		first = 1
	}
	for i, v := range call.Args {
		if ends(first+i) && c.within(v, txs) {
			return true
		}
	}
	return false
}

// takesFunc reports whether sig takes a function. pop's Rollback(fn) runs fn
// in a transaction of its own: it ends nothing it is called on.
func takesFunc(sig *types.Signature) bool {
	for p := range sig.Params().Variables() {
		if _, ok := p.Type().Underlying().(*types.Signature); ok {
			return true
		}
	}
	return false
}

// receiver is the receiver of a method call, and the method's name.
func receiver(call *ssa.CallCommon) (ssa.Value, string, bool) {
	if call.IsInvoke() {
		return call.Value, call.Method.Name(), true
	}
	if fn := call.StaticCallee(); fn != nil && fn.Signature.Recv() != nil {
		return call.Args[0], fn.Name(), true
	}
	return nil, "", false
}

// rootEnds reports whether fn ends the transaction rooted at root, one of
// its parameters or free variables. Its deferred calls count: they run
// before it returns.
//
// Helpers may call each other, so the answers are a least fixpoint. Every
// key starts false. Each pass reads every key still false, and a pass that
// turns none true ends it. An answer never turns back, so there are at most
// as many passes as keys, and a ring of helpers that never end the
// transaction takes one pass, whichever is read first.
func (c *Closer) rootEnds(fn *ssa.Function, root ssa.Value) bool {
	key := closerKey{fn, root}
	if done, ok := c.known[key]; ok {
		return done
	}
	c.known[key] = false
	c.order = append(c.order, key)
	if !c.solving {
		c.solve()
	}
	return c.known[key]
}

// solve computes the fixpoint over the keys not yet settled, and over the
// keys the reads ask about.
func (c *Closer) solve() {
	c.solving = true
	for changed := true; changed; {
		changed = false
		for i := c.settled; i < len(c.order); i++ {
			key := c.order[i]
			if !c.known[key] && c.rootEndsRead(key.fn, key.root) {
				c.known[key] = true
				changed = true
			}
		}
	}
	c.settled = len(c.order)
	c.solving = false
}

// rootEndsRead reads fn for a call that ends the transaction rooted at root,
// or a literal that ends it and is given away.
func (c *Closer) rootEndsRead(fn *ssa.Function, root ssa.Value) bool {
	c.reads++
	txs := []handle.Path{c.paths.Of(root)}
	for _, b := range fn.Blocks {
		for _, instr := range b.Instrs {
			if call, ok := instr.(ssa.CallInstruction); ok && c.callEnds(call.Common(), txs) {
				return true
			}
			// A literal that ends the transaction, given to a call such as
			// a retry, ends it as one the begin's function gives away.
			if mc, ok := instr.(*ssa.MakeClosure); ok && c.closureGivenAway(mc, txs, true) {
				return true
			}
		}
	}
	return false
}

// closureGivenAway reports whether mc makes a literal that ends the
// transaction, and gives it to something other than a call of it or a
// defer. In a helper, every end in the body of a range over a function
// counts: a path that returns from the helper has ended the parameter by
// then. Then it may run anywhere. A closure that nothing uses never runs,
// so it ends nothing.
func (c *Closer) closureGivenAway(mc *ssa.MakeClosure, txs []handle.Path, helper bool) bool {
	if !program.Used(mc) {
		return false
	}
	fn := mc.Fn.(*ssa.Function)
	ends := false
	for i, b := range mc.Bindings {
		if !c.within(b, txs) {
			continue
		}
		if program.Yield(fn) && !helper {
			ends = ends || c.yieldEnds(mc, fn.FreeVars[i])
		} else {
			ends = ends || c.rootEnds(fn, fn.FreeVars[i])
		}
	}
	if !ends {
		return false
	}
	for _, ref := range *mc.Referrers() {
		switch ref := ref.(type) {
		case *ssa.DebugRef:
		case ssa.CallInstruction:
			// t.Cleanup runs it after the test returns, as a defer does.
			if ref.Common().Value != mc && !program.Cleanup(ref.Common()) {
				return true
			}
		default:
			return true
		}
	}
	return false
}

// within reports whether v is stored where one of txs is, or in a field of
// one. A transaction kept in a variable assigned twice counts: a commit on
// a load of it may end the one this region began. So does a phi that one
// of its edges gives the transaction to, as tx after tx, err = db.Begin()
// in a loop that commits and begins again, and a field of such a phi, as
// pop's tx.TX.
func (c *Closer) within(v ssa.Value, txs []handle.Path) bool {
	return c.mayHold(c.paths.Of(v), txs, make(map[*ssa.Phi]bool))
}

// mayHold is within for the handle p, with the phis already read. A field
// of a phi is that field of each edge.
func (c *Closer) mayHold(p handle.Path, txs []handle.Path, seen map[*ssa.Phi]bool) bool {
	if slices.ContainsFunc(txs, p.Stored) {
		return true
	}
	phi, ok := p.Root().(*ssa.Phi)
	if !ok || seen[phi] {
		return false
	}
	seen[phi] = true
	return slices.ContainsFunc(phi.Edges, func(e ssa.Value) bool {
		return c.mayHold(c.paths.Of(e).With(p.Fields()), txs, seen)
	})
}

// Export exports the fact of each function of the package that ends a
// parameter.
func (c *Closer) Export(prog *program.Program) {
	for _, fn := range prog.Funcs() {
		obj, ok := fn.Object().(*types.Func)
		if !ok {
			continue
		}
		if c.decl.Declares(directive.KindCloses, obj) {
			// A directive's fact is exported already. A flag declares the
			// function in every package it is called from.
			continue
		}
		var params []int
		for i, p := range fn.Params {
			if c.decl.Holds(p.Type()) && c.rootEnds(fn, p) {
				params = append(params, i)
			}
		}
		if len(params) > 0 {
			c.pass.ExportObjectFact(obj, &fact.Closes{Params: params})
		}
	}
}

// yieldEnds reports whether the body of a range over a function, which mc
// makes, ends the transaction rooted at root and then goes on: to the next
// iteration, or out of the loop by a break. A path that returns from the
// function that holds the loop takes no part, as in a loop over a slice:
// if err != nil { tx.Rollback(); return err } leaves the transaction open
// after the loop.
func (c *Closer) yieldEnds(mc *ssa.MakeClosure, root ssa.Value) bool {
	fn := mc.Fn.(*ssa.Function)
	txs := []handle.Path{c.paths.Of(root)}
	for _, b := range fn.Blocks {
		for _, instr := range b.Instrs {
			if c.yieldStepEnds(instr, txs) && program.YieldGoesOn(mc, b) {
				return true
			}
		}
	}
	return false
}

// yieldStepEnds reports whether instr, in the body of a range over a
// function, ends the transaction: a call that ends it, or the body of an
// inner loop that does.
func (c *Closer) yieldStepEnds(instr ssa.Instruction, txs []handle.Path) bool {
	switch instr := instr.(type) {
	case ssa.CallInstruction:
		return c.callEnds(instr.Common(), txs)
	case *ssa.MakeClosure:
		return c.closureGivenAway(instr, txs, false)
	}
	return false
}
