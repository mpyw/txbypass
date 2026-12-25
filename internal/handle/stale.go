//declscope:namespace handle

package handle

import (
	"go/token"
	"slices"

	"golang.org/x/tools/go/ssa"

	"github.com/mpyw/txbypass/internal/program"
)

// A load of a variable with one store reads the value stored there only
// when the store dominates the load. Otherwise it reads what the store wrote
// the last time it ran, which may be in an earlier iteration of a loop, or
// nothing yet (issue #257). A value defined in the loop may have been
// defined again since. So the load is the stored value's handle only when
// that handle is the same on every path from the store to the load: its
// root is fixed there (see Paths.fixed). Otherwise the load is a root of
// its own. A nil read is left out: a use of it panics.
//
// The properties in stale_property_test.go hold this file to the paths and
// runs of generated functions.

// stale is a load of a variable with one store that the store does not
// dominate, with the blocks between the store and the load.
type stale struct {
	alloc *ssa.Alloc
	store *ssa.Store
	// at is where the load reads: the load, or, for a load in a function
	// literal, the instruction of alloc's function that makes the literal.
	at ssa.Instruction
	// fwd holds the blocks a path from the store reaches without running
	// alloc again, and bwd those that reach at without running it. tail
	// reports that the instructions of alloc's block after alloc reach at.
	fwd, bwd map[*ssa.BasicBlock]bool
	tail     bool
}

// staleOf is the stale load v is, if it is one.
func (ps *Paths) staleOf(v *ssa.UnOp) (*stale, bool) {
	if s, ok := ps.stales[v]; ok {
		return s, s != nil
	}
	s := ps.readStale(v)
	ps.stales[v] = s
	return s, s != nil
}

func (ps *Paths) readStale(v *ssa.UnOp) *stale {
	if v.Op != token.MUL {
		return nil
	}
	a, at, ok := loadAt(v.X, v)
	if !ok {
		return nil
	}
	whole, fields, ok := ps.allocStores(a)
	if !ok || len(whole) != 1 || fields {
		return nil
	}
	st := whole[0]
	if dominates(st, at) || guardedStore(st.Block(), at.Block()) {
		return nil
	}
	s := &stale{alloc: a, store: st, at: at, fwd: make(map[*ssa.BasicBlock]bool), bwd: make(map[*ssa.BasicBlock]bool)}
	ab := a.Block()
	queue := slices.Clone(st.Block().Succs)
	for len(queue) > 0 {
		b := queue[len(queue)-1]
		queue = queue[:len(queue)-1]
		if b == ab || s.fwd[b] {
			continue
		}
		s.fwd[b] = true
		queue = append(queue, b.Succs...)
	}
	if at.Block() != ab {
		queue = slices.Clone(at.Block().Preds)
		for len(queue) > 0 {
			b := queue[len(queue)-1]
			queue = queue[:len(queue)-1]
			if b == ab {
				s.tail = true
				continue
			}
			if s.bwd[b] {
				continue
			}
			s.bwd[b] = true
			queue = append(queue, b.Preds...)
		}
	}
	return s
}

// loadAt is the variable that the address x of the load v names, and where
// the load reads it: v, or the instruction of the variable's function that
// makes the literal v is in, through the closures that bind its free
// variables.
func loadAt(x ssa.Value, v ssa.Instruction) (*ssa.Alloc, ssa.Instruction, bool) {
	at := v
	for {
		switch a := x.(type) {
		case *ssa.Alloc:
			return a, at, true
		case *ssa.FreeVar:
			b, ok := binding(a)
			if !ok {
				return nil, nil, false
			}
			made, _ := program.Creation(a.Parent())
			x, at = b, made
		default:
			return nil, nil, false
		}
	}
}

// guardedStore reports whether the sole entry to the store is one
// branch of a test of a parameter that every path to the load takes.
// The parameter is an SSA value fixed for this invocation. Once a store
// has run, every visit to the test must take the same branch. Otherwise
// the load has only the initial nil to read. A load in the test block
// itself precedes the branch.
func guardedStore(store, load *ssa.BasicBlock) bool {
	if store == load || len(store.Preds) != 1 {
		return false
	}
	test := store.Preds[0]
	branch, ok := test.Instrs[len(test.Instrs)-1].(*ssa.If)
	if ok && test != load && test.Dominates(load) {
		_, param := branch.Cond.(*ssa.Parameter)
		return param
	}
	return false
}

// dominates reports whether every path to b runs a first.
func dominates(a, b ssa.Instruction) bool {
	if a.Block() == b.Block() {
		return index(a) < index(b)
	}
	return a.Block().Dominates(b.Block())
}

// index is the place of in in its block.
func index(in ssa.Instruction) int {
	return slices.Index(in.Block().Instrs, in)
}

// on reports whether a path from the store to the load that does not run
// the variable's alloc again runs in.
func (s *stale) on(in ssa.Instruction) bool {
	b, i := in.Block(), index(in)
	ab, ai := s.alloc.Block(), index(s.alloc)
	after := s.fwd[b] || b == s.store.Block() && i > index(s.store)
	before := s.bwd[b] ||
		b == s.at.Block() && i < index(s.at) && (b != ab || i > ai) ||
		s.tail && b == ab && i > ai
	return after && before
}

// fixed reports whether u holds one value on every path from the store to
// the load s that does not run the variable's alloc again: u is not defined
// on such a path, and, when it is a variable, not written there either. A
// value of another function, a parameter or a constant is fixed.
func (ps *Paths) fixed(s *stale, u ssa.Value) bool {
	in, ok := u.(ssa.Instruction)
	if !ok || in.Block() == nil || in.Parent() != s.alloc.Parent() {
		return true
	}
	if s.on(in) {
		return false
	}
	a, ok := u.(*ssa.Alloc)
	if !ok {
		return true
	}
	if _, _, ok := ps.allocStores(a); !ok {
		return false
	}
	set := ps.stores[a]
	on := func(st *ssa.Store) bool { return s.on(st) }
	return !slices.ContainsFunc(set.whole, on) && !slices.ContainsFunc(set.fields, on)
}

// staleOn is the handle of the stale load v: the handle of what its
// variable holds, when that handle is fixed, or is a value still on the way.
// The answer for a value on the way is checked once it is read (settle).
func (ps *Paths) staleOn(v *ssa.UnOp, s *stale, w *walk) Path {
	p := ps.of(s.alloc, w)
	if _, on := w.on[p.base]; on {
		w.backs[p.base] = append(w.backs[p.base], s)
		return p
	}
	if ps.fixed(s, p.base) {
		return p
	}
	return Path{base: v}
}

// settle is p, the answer read for v, a value on the way, unless an edge
// came back to v through a stale load and p is not fixed for it. That load
// read v in an earlier pass, which is p only when p is the same on every
// pass between. Otherwise v is a root of its own.
func (ps *Paths) settle(v ssa.Value, p Path, w *walk) Path {
	for _, s := range w.backs[v] {
		if !ps.fixed(s, p.base) {
			p = Path{base: v}
			break
		}
	}
	delete(w.backs, v)
	return p
}
