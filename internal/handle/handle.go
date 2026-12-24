// Package handle tells whether two values are the same handle.
//
// A handle is a root value and the fields selected from it: db, r.db, or
// s.repo.db. The root is what the SSA form gives the value before any field
// is selected: a parameter, a package-level variable, the result of a call.
// Two values are one handle when they come from the same root through the
// same fields.
//
// The SSA form makes a copy the same value as what it copies, so d := db is
// one handle. A variable that a function literal captures lives in memory.
// When one store writes it, it is the value it holds. A method that returns
// the type of its receiver, as gorm's WithContext does, gives the same
// handle back. A struct that embeds a handle is not that handle: when s
// embeds *gorm.DB, s.Create(u) reaches s.DB, but s.validate(u) does not.
package handle

import (
	"go/token"
	"go/types"
	"math"
	"slices"
	"strings"

	"golang.org/x/tools/go/ssa"

	"github.com/mpyw/txbypass/internal/program"
	"github.com/mpyw/txbypass/internal/txcall"
)

// Path is a handle: a root value, and the fields selected from it.
type Path struct {
	base ssa.Value
	// fields are the fields selected from base, in order, including the
	// embedded fields a promoted field or method passes through.
	fields []*types.Var
	// unknown reports that base is a variable in memory written where this
	// analysis does not follow: by a function literal that captures it, or
	// through an address that goes elsewhere. Which handle it holds is not
	// known, so it is the same handle as nothing. It is still the same
	// storage as itself: see Stored.
	unknown bool
}

// Paths answers Of for one pass, and remembers what it reads. The SSA form
// does not change during a pass, so neither do the answers. A rule asks
// about every use in a scope, and a region about every instruction in it.
// A variable in memory is read through every use of it, so without the
// memory the time grew with the cube of a region's length.
type Paths struct {
	known  map[ssa.Value]Path
	stores map[*ssa.Alloc]allocStoreSet
	// stales holds each load read, with the stale load it is, or nil.
	stales map[*ssa.UnOp]*stale
	// module is the path of the module of the package read, or empty
	// outside module mode.
	module string
	// types tells the begins, and the types of transactions, each by a
	// declaration too.
	types Types
	// contexts reports that a value is read for the context it carries: see
	// NewContexts.
	contexts bool
	// walk is the walk of the last Of, kept for the next so that its maps
	// keep the room they grew to.
	walk *walk
}

// NewPaths is a Paths that has read nothing yet, for a package of module,
// which is empty outside module mode. types tells the begins, and the types
// of transactions.
func NewPaths(module string, kinds Types) *Paths {
	return &Paths{known: make(map[ssa.Value]Path), stores: make(map[*ssa.Alloc]allocStoreSet), stales: make(map[*ssa.UnOp]*stale), module: module, types: kinds}
}

// NewContexts is NewPaths for the question which context a value carries, not
// which handle it is. They differ at a method that puts another context in
// place of its receiver's: r.WithContext(ctx) is r as a handle, and ctx as a
// context (issue #278).
func NewContexts(module string, kinds Types) *Paths {
	ps := NewPaths(module, kinds)
	ps.contexts = true
	return ps
}

// Types tells the functions that begin a transaction, and the types whose
// values are transactions, as the tables and the declarations of a pass
// say.
type Types interface {
	Begins(fn *types.Func) bool
	Holds(t types.Type) bool
}

// Of is the handle v is.
func (ps *Paths) Of(v ssa.Value) Path {
	if p, ok := ps.known[v]; ok {
		return p
	}
	w := ps.walk
	if w == nil {
		w = &walk{on: make(map[ssa.Value]int), ways: make(map[wayStep]int), phis: make(map[*ssa.Phi]Path), leans: make(map[*ssa.Phi]leaning), backs: make(map[ssa.Value][]*stale)}
		ps.walk = w
	}
	// A walk that read no phi leaves its maps empty. Clearing a map takes
	// time in the room it has, so only what was written is cleared.
	if len(w.ways) > 0 {
		clear(w.on)
		clear(w.ways)
		clear(w.phis)
		clear(w.leans)
		clear(w.backs)
	}
	w.way, w.low, w.from, w.holds = w.way[:0], math.MaxInt, 0, anyFrom
	p := ps.of(v, w)
	ps.known[v] = p
	return p
}

// walk is what one Of has read. on holds the phis and variables still on
// the way, each with its depth, so that a loop of them ends. phis holds the
// phis already read: a phi met again through another path of the blocks
// gives the same handle, and reading it again would take time exponential
// in the branches.
//
// A phi read while an outer one is on the way may lean on it, as the phi of
// an inner loop leans on the phi of the outer one. Its answer holds only
// while the outer one is on the way, so it is not kept. low is the least
// depth met on the way since it was last reset, as Tarjan's lowlink.
type walk struct {
	on map[ssa.Value]int
	// way holds the id of each way from the outermost value up: way[d-1]
	// is the id of the way d deep. Its last is the id of the way now, or 0
	// when the way is empty.
	way []int
	// ways numbers the ways met. The way of id up, with v put on it, has
	// the id ways[wayStep{up, v}]. Two ways have one id just when they hold
	// the same values in the same order, so comparing ways takes constant
	// time, not time in their depth (issue #241).
	ways map[wayStep]int
	phis map[*ssa.Phi]Path
	// leans holds the answers that lean on a phi or a variable still on the
	// way. Each holds while the way is the one it was read on, and keeps a
	// chain of branches inside a loop linear.
	leans map[*ssa.Phi]leaning
	// backs holds, for each value on the way, the stale loads through which
	// an edge came back to it. Each reads the value of an earlier pass, so
	// the value's answer must be fixed for each (see Paths.settle).
	backs map[ssa.Value][]*stale
	low   int
	// from is the depth of the way when the innermost field selection
	// still being read began. A value deeper than from was put on the way
	// since, so no field lies between it and what is read now. An edge
	// that comes back to a value no deeper than from went around a loop
	// that selects a field, and gives more than that value (issue #236).
	from int
	// holds is the span of from that what was read for the innermost value
	// on the way, since the innermost field selection, holds for.
	holds span
}

// span is the values of walk.from that an answer holds for: above <= from
// and from < below. An answer that took an edge for one that comes back to
// the value at depth d holds while from < d, and one that did not, while
// from >= d. An answer read on one span holds on the whole of it, so it is
// reused under each field selection that a chain of branches makes, not
// read again for each (issue #236).
type span struct {
	above, below int
}

// anyFrom is the span of an answer that compared no depth with from.
var anyFrom = span{0, math.MaxInt}

// and is the span both s and t hold for.
func (s span) and(t span) span {
	return span{max(s.above, t.above), min(s.below, t.below)}
}

// has reports whether s holds for from.
func (s span) has(from int) bool {
	return s.above <= from && from < s.below
}

// note narrows s to the from that compare with depth d as from does.
func (s span) note(d, from int) span {
	if d > from {
		return span{s.above, min(s.below, d)}
	}
	return span{max(s.above, d), s.below}
}

// leaning is an answer that holds while the way is way, the way it was read
// on, and walk.from is in holds. It may have met any value on the way below
// what it leans on, and one of them may leave the way while what it leans on
// stays (issue #241).
type leaning struct {
	low   int
	path  Path
	way   int
	holds span
}

// mark is what enter returns, for leave to restore.
type mark struct {
	low   int
	holds span
}

// wayStep is a way, by its id, with one more value put on it.
type wayStep struct {
	up int
	v  ssa.Value
}

// id is the id of the way now.
func (w *walk) id() int {
	if len(w.way) == 0 {
		return 0
	}
	return w.way[len(w.way)-1]
}

// enter puts v on the way, and returns what to restore when it leaves.
func (w *walk) enter(v ssa.Value) mark {
	step := wayStep{w.id(), v}
	id, ok := w.ways[step]
	if !ok {
		id = len(w.ways) + 1
		w.ways[step] = id
	}
	w.way = append(w.way, id)
	w.on[v] = len(w.way)
	m := mark{w.low, w.holds}
	w.low = math.MaxInt
	w.holds = anyFrom
	return m
}

// leave takes v off the way. It reports whether what was read for v leans
// on nothing still on the way, and the span of from it holds for.
func (w *walk) leave(v ssa.Value, m mark) (bool, span) {
	lean := w.low
	own := lean >= w.on[v]
	delete(w.on, v)
	w.way = w.way[:len(w.way)-1]
	low := m.low
	if !own {
		low = min(low, lean)
	}
	w.low = low
	holds := w.holds
	w.holds = m.holds.and(holds)
	return own, holds
}

// leaned is the answer kept for v, while the way is the one it was read on
// and from is in the span it holds for. Restore the depth it leaned
// on too, even if the same way has been entered again.
func (w *walk) leaned(v *ssa.Phi) (Path, bool) {
	l, ok := w.leans[v]
	if !ok || l.way != w.id() || !l.holds.has(w.from) {
		return Path{}, false
	}
	w.low = min(w.low, l.low)
	w.holds = w.holds.and(l.holds)
	return l.path, true
}

// meet reports whether v is on the way, and notes its depth.
func (w *walk) meet(v ssa.Value) bool {
	d, ok := w.on[v]
	if ok {
		w.low = min(w.low, d)
	}
	return ok
}

// of is Of, with what the walk has read. A variable stored a call on itself, as q = q.Where(c), leads
// back to itself.
func (ps *Paths) of(v ssa.Value, w *walk) Path {
	switch v := v.(type) {
	case *ssa.UnOp:
		// A load gives what its address holds. Any other operator gives a
		// value of its own.
		if s, ok := ps.staleOf(v); ok {
			return ps.staleOn(v, s, w)
		}
		if v.Op == token.MUL {
			return ps.of(v.X, w)
		}
	case *ssa.FieldAddr:
		return ps.selected(v.X, v.Field, w)
	case *ssa.Field:
		return ps.selected(v.X, v.Field, w)
	case *ssa.ChangeType:
		return ps.of(v.X, w)
	case *ssa.MakeInterface:
		return ps.of(v.X, w)
	case *ssa.ChangeInterface:
		return ps.of(v.X, w)
	case *ssa.TypeAssert:
		// Only an assertion that panics when it fails gives the value
		// itself. The comma-ok form gives a tuple.
		if !v.CommaOk {
			return ps.of(v.X, w)
		}
	case *ssa.MakeClosure:
		// A method value, as db.Create, binds its receiver.
		if strings.HasPrefix(v.Fn.(*ssa.Function).Synthetic, "bound method wrapper") {
			return ps.of(v.Bindings[0], w)
		}
	case *ssa.FreeVar:
		if b, ok := binding(v); ok {
			return ps.of(b, w)
		}
	case *ssa.Alloc:
		// A variable written once as a whole is the value written. One
		// written more than once, or through a field, all in its own
		// function, is itself: a callback runs while it holds one value, and
		// a scope checks the writes inside it (see Address). One written
		// elsewhere is not known.
		whole, fields, ok := ps.allocStores(v)
		switch {
		case !ok:
			return Path{base: v, unknown: true}
		case len(whole) == 1 && !fields && !w.meet(v):
			m := w.enter(v)
			p := ps.settle(v, ps.of(whole[0].Val, w), w)
			w.leave(v, m)
			return p
		}
	case *ssa.Call:
		if ctx, ok := ps.Given(v); ok {
			return ps.of(ctx, w)
		}
		if recv, ok := ps.returnedReceiver(v); ok {
			return ps.of(recv, w)
		}
	case *ssa.Phi:
		if p, ok := w.phis[v]; ok {
			// The scan can skip this answer as a back edge even
			// though we did not walk to its root this time (#269).
			w.meet(p.base)
			return p
		}
		if w.meet(v) {
			return Path{base: v}
		}
		if p, ok := w.leaned(v); ok {
			return p
		}
		m := w.enter(v)
		p, ok := ps.samePhi(v, w)
		if !ok {
			p = Path{base: v}
		}
		p = ps.settle(v, p, w)
		// Both caches can give this path to several field selections.
		// Each must append to its own copy.
		p.fields = slices.Clip(p.fields)
		low := w.low
		if own, holds := w.leave(v, m); own {
			w.phis[v] = p
		} else {
			w.leans[v] = leaning{low: low, path: p, way: w.id(), holds: holds}
		}
		return p
	}
	return Path{base: v}
}

// selected is the handle of field i of x. It reads x with from set to the
// depth of the way now, so that no edge comes back to a value already on it
// (see walk.from). What it reads then holds whatever from is outside.
func (ps *Paths) selected(x ssa.Value, i int, w *walk) Path {
	from, holds := w.from, w.holds
	w.from, w.holds = len(w.way), anyFrom
	p := ps.of(x, w)
	w.from, w.holds = from, holds
	return p.with(fieldOf(x.Type(), i))
}

// with extends a path as the walk returns. Only cached phi answers
// are shared inside the walk. Clipping there lets a chain of fields
// grow one slice instead of copying every prefix (#267).
func (p Path) with(f *types.Var) Path {
	return Path{base: p.base, fields: append(p.fields, f), unknown: p.unknown}
}

// With extends p with fields, as the embedded fields a promoted method
// passes through.
func (p Path) With(fields []*types.Var) Path {
	p.fields = append(slices.Clip(p.fields), fields...)
	return p
}

// Promoted lists the embedded fields that a promoted method or field
// passes through, before the one it selects.
func Promoted(sel *types.Selection) []*types.Var {
	var fields []*types.Var
	t := sel.Recv()
	idx := sel.Index()
	for _, i := range idx[:len(idx)-1] {
		f := fieldOf(t, i)
		fields = append(fields, f)
		t = f.Type()
	}
	return fields
}

// fieldOf is field i of the struct that t is, or points to.
func fieldOf(t types.Type, i int) *types.Var {
	if ptr, ok := t.Underlying().(*types.Pointer); ok {
		t = ptr.Elem()
	}
	// A literal of a type parameter, as T{id} with T ~struct{ ID int },
	// selects a field of its core type.
	return program.Core(t).(*types.Struct).Field(i)
}

// binding is the value that the closure making v's function binds v to. A
// literal with free variables is made by a closure, when it is made at all.
// A synthetic function, such as the wrapper of a bound method value, has no
// parent to read, and a literal that is never made binds nothing. Their
// free variables are roots of their own.
func binding(v *ssa.FreeVar) (ssa.Value, bool) {
	fn := v.Parent()
	if fn.Parent() == nil {
		return nil, false
	}
	made, ok := program.Creation(fn)
	if !ok {
		return nil, false
	}
	return made.(*ssa.MakeClosure).Bindings[slices.Index(fn.FreeVars, v)], true
}

// allocStores lists the stores that write a variable in memory as a whole,
// and reports whether any store writes a field of it. ok is false when
// something this analysis does not follow may write it: a function literal
// that captures it, or its address, or a field's, going anywhere but to a
// load, a store to it, a debug reference, a field, a capture, or a call of a
// library, as libraryCall says. Such a call takes it as the receiver of a
// method of a value, as db.Begin() does on a db held by value.
func (ps *Paths) allocStores(a *ssa.Alloc) (whole []*ssa.Store, fields, ok bool) {
	set, read := ps.stores[a]
	if !read {
		set.module = ps.module
		set.ok = set.collect(a, false)
		for _, st := range append(slices.Clip(set.whole), set.fields...) {
			if st.Parent() != a.Parent() {
				set.ok = false
			}
		}
		set.visited = nil
		ps.stores[a] = set
	}
	if !set.ok {
		return nil, false, false
	}
	return set.whole, len(set.fields) > 0, true
}

// allocStoreSet is what allocStores finds.
type allocStoreSet struct {
	whole  []*ssa.Store
	fields []*ssa.Store
	// ok reports that the address goes only where allocStores allows.
	ok bool
	// module is Paths.module.
	module string
	// visited holds the variables whose loads are already walked. A pointer
	// copied back and forth between two variables leads back to one.
	visited map[allocStep]bool
}

// allocStep is a variable that holds the address, as collectLoads walks it.
type allocStep struct {
	v     ssa.Value
	field bool
}

// visit reports whether step is new, and marks it walked. Each address is
// reached once: a load, a field, or a free variable has one way in.
func (set *allocStoreSet) visit(step allocStep) bool {
	if set.visited == nil {
		set.visited = make(map[allocStep]bool)
	}
	if set.visited[step] {
		return false
	}
	set.visited[step] = true
	return true
}

// collect adds the stores to the address v to the set, as whole stores or,
// when field is set, as stores to a field. It reports whether the address
// goes only where allocStores allows.
func (set *allocStoreSet) collect(v ssa.Value, field bool) bool {
	for _, ref := range *v.Referrers() {
		switch ref := ref.(type) {
		case *ssa.UnOp, *ssa.DebugRef:
		case ssa.CallInstruction:
			if !libraryCall(ref.Common(), v, set.module) {
				return false
			}
		case *ssa.FieldAddr:
			if !set.collect(ref, true) {
				return false
			}
		case *ssa.Store:
			switch {
			case ref.Addr != v:
				// The address kept in a variable of the function, as the
				// pointer r := &Repo{db: db} a literal captures, is still
				// this address wherever the variable is loaded.
				local, ok := ref.Addr.(*ssa.Alloc)
				if !ok || !set.collectLoads(local, field) {
					return false
				}
			case field:
				set.fields = append(set.fields, ref)
			default:
				set.whole = append(set.whole, ref)
			}
		case *ssa.MakeClosure:
			fv := ref.Fn.(*ssa.Function).FreeVars[slices.Index(ref.Bindings, v)]
			if !set.collect(fv, field) {
				return false
			}
		default:
			return false
		}
	}
	return true
}

// libraryCall reports whether call, which takes the address v, is of a
// library: a function of another module, as db.Begin() on a db held by
// value is. A function of the module, as a repository's Bind(tx), may store
// another handle there, in the package or in another. So may a function
// value. A library's own method does not rebind a field of the caller's
// struct. Outside module mode, module is empty, and another package is a
// library.
func libraryCall(call *ssa.CallCommon, v ssa.Value, module string) bool {
	fn := call.StaticCallee()
	if fn == nil || fn.Pkg == nil {
		return false
	}
	path := fn.Pkg.Pkg.Path()
	if module != "" {
		return path != module && !strings.HasPrefix(path, module+"/")
	}
	return fn.Pkg != v.Parent().Pkg
}

// collectLoads collects, as collect does, through every load of the
// variable in memory v that holds the address. Another store to v changes
// what v holds, not the address. A literal that captures v loads it
// through its free variable.
func (set *allocStoreSet) collectLoads(v ssa.Value, field bool) bool {
	if !set.visit(allocStep{v: v, field: field}) {
		return true
	}
	for _, ref := range *v.Referrers() {
		switch ref := ref.(type) {
		case *ssa.UnOp:
			if !set.collect(ref, field) {
				return false
			}
		case *ssa.Store, *ssa.DebugRef:
		case *ssa.MakeClosure:
			fv := ref.Fn.(*ssa.Function).FreeVars[slices.Index(ref.Bindings, v)]
			if !set.collectLoads(fv, field) {
				return false
			}
		default:
			return false
		}
	}
	return true
}

// Address is the storage that a store to addr writes: a variable, or a field
// of a handle.
func (ps *Paths) Address(addr ssa.Value) Path {
	switch a := addr.(type) {
	case *ssa.Alloc:
		return Path{base: a}
	case *ssa.FreeVar:
		if b, ok := binding(a); ok {
			return ps.Address(b)
		}
	}
	return ps.Of(addr)
}

// returnedReceiver is the receiver of a method call that returns a value of
// the receiver's own type, as db.WithContext(ctx) or db.Session(cfg) do in
// gorm. Two kinds of method give another handle of that type: a begin, as
// gorm's db.Begin(), gives the transaction, and sqlc's q.WithTx(tx) gives
// queries bound to it.
func (ps *Paths) returnedReceiver(call *ssa.Call) (ssa.Value, bool) {
	c := call.Common()
	var recv ssa.Value
	var fn *types.Func
	switch {
	case c.IsInvoke():
		recv, fn = c.Value, c.Method
	case c.Signature().Recv() != nil:
		recv, fn = c.Args[0], c.StaticCallee().Object().(*types.Func)
	default:
		return nil, false
	}
	same := types.Identical(call.Type(), recv.Type())
	return recv, same && fn.Name() != "WithTx" && !ps.types.Begins(fn) && !ps.binds(fn, recv.Type())
}

// Given is the argument whose context v carries, when v is a call of a method
// that returns its receiver with another context, as r.WithContext(ctx) or
// r.WithHTTP(req). The method gives the type of its receiver, and takes a
// context, or a value that has one, as *http.Request. A Paths that reads
// handles gives none.
func (ps *Paths) Given(v ssa.Value) (ssa.Value, bool) {
	call, ok := v.(*ssa.Call)
	if !ok || !ps.contexts {
		return nil, false
	}
	if _, ok := ps.returnedReceiver(call); !ok {
		return nil, false
	}
	c := call.Common()
	params := c.Signature().Params()
	for i := range params.Len() {
		if txcall.HasContext(params.At(i).Type()) {
			// The receiver of a method called statically is an argument too.
			return c.Args[len(c.Args)-params.Len()+i], true
		}
	}
	return nil, false
}

// binds reports whether fn takes a value of its receiver's type, or one that
// can end a transaction. Such a method binds a new value to what it is
// given, as repo.Using(tx) does, whatever its name.
func (ps *Paths) binds(fn *types.Func, recv types.Type) bool {
	for p := range fn.Signature().Params().Variables() {
		if types.Identical(p.Type(), recv) || ps.types.Holds(p.Type()) {
			return true
		}
	}
	return false
}

// samePhi is the handle every edge of a phi gives, when they all give one.
// An edge that comes back around a loop, to this phi or to the phi of an
// outer loop still on the way, gives nothing new, unless a field is selected
// on the way back to that phi (issue #236). A phi whose every edge comes
// back is the outermost phi it comes back to.
func (ps *Paths) samePhi(v *ssa.Phi, w *walk) (Path, bool) {
	var p, back Path
	found := false
	for _, e := range v.Edges {
		q := ps.of(e, w)
		if d, on := w.on[q.base]; on && q.Depth() == 0 {
			w.holds = w.holds.note(d, w.from)
			if d > w.from {
				if back.base == nil || d < w.on[back.base] {
					back = q
				}
				continue
			}
		}
		if found && !q.Equal(p) {
			return Path{}, false
		}
		p, found = q, true
	}
	if !found && back.base != nil && back.base != v {
		// Every edge comes back around a loop, as the phi of a branch in
		// a loop body does. It is the phi it comes back to.
		return back, true
	}
	return p, found
}

// Equal reports whether p and q are the same handle: the same root, and the
// same fields. A handle that is not known is the same as nothing.
func (p Path) Equal(q Path) bool {
	return !p.unknown && !q.unknown && p.base == q.base && slices.Equal(p.fields, q.fields)
}

// Within reports whether p is q, or a field selected from q. Reading
// db.Error reads the handle db. A value that embeds q is not within it: it
// may hold other things. A handle that is not known is within nothing.
func (p Path) Within(q Path) bool {
	return !p.unknown && !q.unknown && p.Stored(q)
}

// Stored reports whether p is stored where q is, or in a field of it, known
// or not. A transaction kept in a variable assigned twice is still that
// variable: a commit through a load of it ends what it holds. A method of
// tx.TX is a method of the transaction tx.
func (p Path) Stored(q Path) bool {
	return p.base == q.base && len(p.fields) >= len(q.fields) && slices.Equal(p.fields[:len(q.fields)], q.fields)
}

// Root is the value p selects its fields from.
func (p Path) Root() ssa.Value {
	return p.base
}

// Fields are the fields p selects from its root, in order.
func (p Path) Fields() []*types.Var {
	return slices.Clip(p.fields)
}

// Depth is the number of fields p selects from its root.
func (p Path) Depth() int {
	return len(p.fields)
}
