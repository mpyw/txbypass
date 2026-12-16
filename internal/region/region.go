// Package region finds where a transaction from a begin is open.
//
// A transaction from database/sql's BeginTx, or any other begin, is open from
// the begin until it may have ended. Region reads the SSA form of the
// function that holds the begin. An instruction is inside when the
// transaction is open there on every path from the function's entry: the
// begin comes before it, and nothing that may end the transaction comes
// between. What may end it is closer's to say.
//
// The analysis asks "on every path", so a branch that might have committed
// leaves the code after it outside. The branch where the begin's error is
// set is outside too: the transaction did not begin there. A path that
// never comes back, through a panic or a call such as log.Fatal, takes no
// part.
package region

import (
	"go/constant"
	"go/token"
	"go/types"
	"maps"
	"slices"

	"golang.org/x/tools/go/ssa"

	"github.com/mpyw/txbypass/internal/handle"
	"github.com/mpyw/txbypass/internal/program"
	"github.com/mpyw/txbypass/internal/txcloser"
)

// status is whether the transaction is open at a point.
type status int

const (
	// dead is a point no path that takes part reaches. It joins any other
	// state as that state.
	dead status = iota
	// open is a point where the transaction is open on every path.
	open
	// closed is a point where it is not open on some path.
	closed
)

// state is what is known of the transaction at a point, on the paths that
// take part. A path where a check sees the begin's error set takes no part:
// the begin failed there, or the error was seen nil before, so no run takes
// it. all holds the values that hold the begin's error on every such path,
// and closedAll, where the status is closed, those that hold it on every
// such path where the transaction is closed. beginErr stands for the
// begin's own error, and a variable in memory for what it holds. A state
// never changes a set in place: states share them.
type state struct {
	status         status
	all, closedAll map[ssa.Value]bool
}

// join is the state where two paths meet.
func join(a, b state) state {
	switch {
	case a.status == dead:
		return b
	case b.status == dead:
		return a
	case a.status == open && b.status == open:
		return state{status: open, all: meet(a.all, b.all)}
	case a.status == open:
		return state{closed, meet(a.all, b.all), b.closedAll}
	case b.status == open:
		return state{closed, meet(a.all, b.all), a.closedAll}
	}
	return state{closed, meet(a.all, b.all), meet(a.closedAll, b.closedAll)}
}

// meet is the values in both a and b.
func meet(a, b map[ssa.Value]bool) map[ssa.Value]bool {
	if maps.Equal(a, b) {
		return a
	}
	m := make(map[ssa.Value]bool)
	for v := range a {
		if b[v] {
			m[v] = true
		}
	}
	return m
}

func (s state) equal(t state) bool {
	return s.status == t.status && maps.Equal(s.all, t.all) && maps.Equal(s.closedAll, t.closedAll)
}

// beginErr stands for the begin's error in a state. It is no value of the
// function: the begin's own value is not its error. For a begin with no
// error result, as gorm's Begin, that value is the transaction, and a check
// of it is not a check of the error.
var beginErr ssa.Value = new(ssa.Const)

// with is s where v holds the begin's error on the paths that x does.
func (s state) with(v, x ssa.Value) state {
	return s.from(s, v, x)
}

// from is s where v holds the begin's error on the paths that x does in
// src, a state of the same paths.
func (s state) from(src state, v, x ssa.Value) state {
	s.all = set(s.all, v, src.all[x])
	if s.status == closed {
		s.closedAll = set(s.closedAll, v, src.closedAll[x])
	}
	return s
}

// set is m with v in it or not.
func set(m map[ssa.Value]bool, v ssa.Value, in bool) map[ssa.Value]bool {
	if m[v] == in {
		return m
	}
	c := make(map[ssa.Value]bool, len(m)+1)
	maps.Copy(c, m)
	if in {
		c[v] = true
	} else {
		delete(c, v)
	}
	return c
}

// failed is s after a check that sees v set: the paths where v holds the
// begin's error take no part.
func (s state) failed(v ssa.Value) state {
	switch {
	case s.all[v]:
		return state{status: dead}
	case s.status == closed && s.closedAll[v]:
		// The paths left are open.
		return state{status: open, all: s.all}
	}
	return s
}

// Region is where one begun transaction is open.
type Region struct {
	begin *ssa.Call
	// tx is the begin's value, and txAddr the variable in memory that holds
	// it, or nil.
	tx     ssa.Value
	txAddr *ssa.Alloc
	txs    []handle.Path
	err    ssa.Value
	closer *txcloser.Closer
	// entry holds the state at the entry of each block.
	entry map[*ssa.BasicBlock]state
	// ends remembers what closer said of each instruction. The fixpoint
	// steps through a block once for each time its entry changes.
	ends map[ssa.Instruction]bool
	// at holds the status before each instruction, once the fixpoint is
	// done. A rule asks about every use in the region.
	at map[ssa.Instruction]status
	// bodies holds the bodies of ranges over functions already read.
	bodies map[*ssa.Function]bool
}

// build computes the region of the transaction that begin returns, in begin's
// function. tx is the transaction's value. err is the begin's error, or
// nil. A transaction kept in a variable in memory is also every load of it,
// so its address is given as txAddr, or nil. Handles are read through
// paths.
func build(begin *ssa.Call, tx, err ssa.Value, txAddr *ssa.Alloc, c *txcloser.Closer, paths *handle.Paths) *Region {
	r := &Region{
		begin: begin, tx: tx, txAddr: txAddr, txs: []handle.Path{paths.Of(tx)}, err: err, closer: c,
		entry: make(map[*ssa.BasicBlock]state), ends: make(map[ssa.Instruction]bool), at: make(map[ssa.Instruction]status),
		bodies: make(map[*ssa.Function]bool),
	}
	if txAddr != nil {
		r.txs = append(r.txs, paths.Of(txAddr))
	}
	r.solve(begin.Parent(), closed)
	return r
}

// Begun computes the region of the transaction that begin returns. The
// transaction is the begin's first result, and its error the second. A
// transaction kept in a variable that a literal captures lives in memory, at
// the address it is stored to.
func Begun(begin *ssa.Call, c *txcloser.Closer, paths *handle.Paths) *Region {
	var tx, err ssa.Value = begin, nil
	for _, ref := range *begin.Referrers() {
		if ex, ok := ref.(*ssa.Extract); ok {
			switch ex.Index {
			case 0:
				tx = ex
			case 1:
				err = ex
			}
		}
	}
	var addr *ssa.Alloc
	for _, ref := range *tx.Referrers() {
		// A store to a field, after the variable's own, does not forget the
		// variable.
		if st, ok := ref.(*ssa.Store); ok {
			if a, ok := st.Addr.(*ssa.Alloc); ok {
				addr = a
			}
		}
	}
	return build(begin, tx, err, addr, c, paths)
}

// Txs are the values of the transaction: the begin's, and the variable in
// memory that holds it, if any.
func (r *Region) Txs() []handle.Path {
	return r.txs
}

// GivesErr reports whether v, returned beside the transaction, is the
// begin's error, or nil. For a begin with no error result, as gorm's Begin,
// the begin's error is the transaction's Error field. A named result that a
// deferred literal reads lives in memory, so v may be a load of it, and
// return tx, nil stores the nil there first.
func (r *Region) GivesErr(v ssa.Value) bool {
	return Stored(v, func(x ssa.Value) bool {
		c, ok := x.(*ssa.Const)
		return ok && c.IsNil() || r.isBeginErr(x)
	})
}

// solve computes the status before each instruction of fn, whose entry has
// status start, where no value holds the begin's error.
func (r *Region) solve(fn *ssa.Function, start status) {
	for _, b := range fn.Blocks[1:] {
		r.entry[b] = state{status: dead}
	}
	r.entry[fn.Blocks[0]] = state{status: start, all: map[ssa.Value]bool{}, closedAll: map[ssa.Value]bool{}}
	for changed := true; changed; {
		changed = false
		for _, b := range fn.Blocks[1:] {
			in := state{status: dead}
			for _, p := range b.Preds {
				in = join(in, r.edge(p, b))
			}
			if !in.equal(r.entry[b]) {
				r.entry[b] = in
				changed = true
			}
		}
	}
	for _, b := range fn.Blocks {
		s := r.entry[b]
		for _, instr := range b.Instrs {
			r.at[instr] = s.status
			s = r.step(instr, s)
		}
	}
}

// InsideBody reports whether the transaction is open at instr, in body, the
// function the builder makes of the body of a range over a function. The
// body is entered where the transaction is open, on the first iteration.
// It is entered again where it returns true for the next one, so an end
// that goes on to the next iteration leaves the entry outside.
func (r *Region) InsideBody(body *ssa.Function, instr ssa.Instruction) bool {
	if !r.bodies[body] {
		r.bodies[body] = true
		r.solve(body, open)
		if r.endsIteration(body) {
			r.solve(body, closed)
		}
	}
	return r.at[instr] == open
}

// endsIteration reports whether body returns true, for the next iteration,
// where the transaction may have ended.
func (r *Region) endsIteration(body *ssa.Function) bool {
	for _, b := range body.Blocks {
		ret, ok := b.Instrs[len(b.Instrs)-1].(*ssa.Return)
		if !ok {
			continue
		}
		next, ok := ret.Results[0].(*ssa.Const)
		if ok && constant.BoolVal(next.Value) && r.at[ret] == closed {
			return true
		}
	}
	return false
}

// edge is the state on the edge from p to b. On the edge of a check where
// the value is set, the paths where it holds the begin's error take no
// part, and so do the paths on the edge of a check where the transaction is
// nil. Then each φ-node of b takes the value of the edge.
func (r *Region) edge(p, b *ssa.BasicBlock) state {
	s := r.entry[p]
	for _, instr := range p.Instrs {
		s = r.step(instr, s)
	}
	if s.status == dead {
		return s
	}
	if v, set := check(p, b); set {
		s = s.failed(r.key(v))
	} else if v != nil && v == r.tx && r.err != nil {
		// A begin with an error result gives a nil transaction only where
		// the error is set.
		s = s.failed(beginErr)
	}
	// The φ-nodes read the edge all at once, so each reads s.
	i := slices.Index(b.Preds, p)
	t := s
	for _, instr := range b.Instrs {
		phi, ok := instr.(*ssa.Phi)
		if !ok {
			break
		}
		t = t.from(s, phi, r.key(phi.Edges[i]))
	}
	return t
}

// step is the state after instr. A store makes the variable hold the
// begin's error where the value stored does, and a load holds it where its
// variable does.
func (r *Region) step(instr ssa.Instruction, s state) state {
	switch {
	case s.status == dead:
		return s
	case instr == r.begin:
		return state{status: open, all: map[ssa.Value]bool{beginErr: true}}
	case r.endsAt(instr):
		return state{closed, s.all, s.all}
	}
	if v, ok := requiresFailure(instr); ok {
		return s.failed(r.key(v))
	}
	switch instr := instr.(type) {
	case *ssa.Store:
		return s.with(r.key(instr.Addr), r.key(instr.Val))
	case *ssa.UnOp:
		if instr.Op == token.MUL {
			return s.with(r.key(instr), r.key(instr.X))
		}
	}
	return s
}

// key is the value that stands for v in a state: beginErr, for the begin's
// own error, or v.
func (r *Region) key(v ssa.Value) ssa.Value {
	if r.isBeginErr(v) {
		return beginErr
	}
	return v
}

// requireFailures are the functions of testify's require, and the methods of
// its Assertions, that return only when the error they are given is set.
var requireFailures = map[string]bool{
	"Error": true, "Errorf": true,
	"ErrorIs": true, "ErrorIsf": true,
	"ErrorAs": true, "ErrorAsf": true,
	"ErrorContains": true, "ErrorContainsf": true,
}

// requiresFailure reads instr as a call of testify's require that asserts
// an error is set, as require.Error(t, err), and gives the error. The test
// goes on only when it is set, so where it is the begin's error, the begin
// failed. The error is argument 1 of the function, after t, and of the
// method, after the receiver.
func requiresFailure(instr ssa.Instruction) (ssa.Value, bool) {
	call, ok := instr.(*ssa.Call)
	if !ok {
		return nil, false
	}
	fn := call.Common().StaticCallee()
	if fn == nil || fn.Pkg == nil || fn.Pkg.Pkg.Path() != "github.com/stretchr/testify/require" || !requireFailures[fn.Name()] {
		return nil, false
	}
	return call.Common().Args[1], true
}

// endsAt reports whether instr may end the transaction, as closer says.
func (r *Region) endsAt(instr ssa.Instruction) bool {
	ends, ok := r.ends[instr]
	if !ok {
		ends = r.closer.Ends(instr, r.txs)
		r.ends[instr] = ends
	}
	return ends
}

// check reads the comparison with nil that p ends in, if any: the value
// compared, and whether the edge to b is taken when it is set. That is the
// true edge of "v != nil", and the false edge of "v == nil".
func check(p, b *ssa.BasicBlock) (v ssa.Value, set bool) {
	cond, ok := p.Instrs[len(p.Instrs)-1].(*ssa.If)
	if !ok {
		return nil, false
	}
	cmp, ok := cond.Cond.(*ssa.BinOp)
	if !ok {
		return nil, false
	}
	v = cmp.X
	if !program.IsNil(cmp.Y) {
		if !program.IsNil(cmp.X) {
			return nil, false
		}
		v = cmp.Y
	}
	return v, cmp.Op == token.NEQ && b == p.Succs[0] || cmp.Op == token.EQL && b == p.Succs[1]
}

// Stored reports whether v is a value that is accepts, or a load of a
// variable in memory that last stored such a value on every path. A value
// stored may itself be such a load: a return of named results, before
// deferred calls, loads each result and stores it back.
func Stored(v ssa.Value, is func(ssa.Value) bool) bool {
	return loaded(v, is, make(map[*ssa.UnOp]bool))
}

// loaded is Stored. A load met again around a loop leaves the answer to the
// other paths.
func loaded(v ssa.Value, is func(ssa.Value) bool, seen map[*ssa.UnOp]bool) bool {
	if is(v) {
		return true
	}
	load, ok := v.(*ssa.UnOp)
	if !ok || load.Op != token.MUL {
		return false
	}
	if seen[load] {
		return true
	}
	seen[load] = true
	return program.LastStored(load.Block(), slices.Index(load.Block().Instrs, ssa.Instruction(load)), load.X, func(x ssa.Value) bool { return loaded(x, is, seen) }, make(map[*ssa.BasicBlock]bool))
}

// isBeginErr reports whether v is the begin's error itself: its error
// result, or for a begin with none, its Error field.
func (r *Region) isBeginErr(v ssa.Value) bool {
	if r.err == nil {
		return r.isErrorField(v)
	}
	return v == r.err
}

// isErrorField reports whether v reads the field Error of the transaction
// itself: of the begin's value, or of a load of the variable that holds it.
// tx.Create(u).Error is the error of another statement, not the begin's.
func (r *Region) isErrorField(v ssa.Value) bool {
	if load, ok := v.(*ssa.UnOp); ok && load.Op == token.MUL {
		v = load.X
	}
	f, ok := v.(*ssa.FieldAddr)
	if !ok {
		return false
	}
	load, loaded := f.X.(*ssa.UnOp)
	if f.X != r.tx && (!loaded || load.Op != token.MUL || r.txAddr == nil || load.X != r.txAddr) {
		return false
	}
	return f.X.Type().Underlying().(*types.Pointer).Elem().Underlying().(*types.Struct).Field(f.Field).Name() == "Error"
}

// Inside reports whether the transaction is open at instr, on every path.
func (r *Region) Inside(instr ssa.Instruction) bool {
	return r.at[instr] == open
}
