//declscope:namespace closer
package txcloser

import (
	"testing"

	"golang.org/x/tools/go/ssa"

	"github.com/mpyw/txbypass/internal/handle"
)

// A field of a φ-node is that field of each edge (#252): x.T, with x either
// a or b, may hold a.T. Read without the field, the edge a holds a, and a
// is not stored where a.T is.
func TestWithinFieldOfPhiKeepsFields(t *testing.T) {
	p, closer := buildCloser(t, `package p

type Tx struct{}

func (*Tx) Commit() error { return nil }

type H struct{ T *Tx }

func cond() bool { return true }

func f(a, b *H) {
	_ = a.T
	x := a
	if cond() {
		x = b
	}
	x.T.Commit()
}
`)
	fn := p.Func("f")
	var ofA, ofPhi ssa.Value
	for _, blk := range fn.Blocks {
		for _, instr := range blk.Instrs {
			addr, ok := instr.(*ssa.FieldAddr)
			if !ok {
				continue
			}
			switch addr.X.(type) {
			case *ssa.Parameter:
				ofA = addr
			case *ssa.Phi:
				ofPhi = addr
			}
		}
	}
	if ofA == nil || ofPhi == nil {
		t.Fatalf("a.T %v, x.T %v: one is missing", ofA, ofPhi)
	}
	if !closer.within(ofPhi, []handle.Path{closer.paths.Of(ofA)}) {
		t.Errorf("within(x.T, a.T) = false, want true: the edge a is read without the field T")
	}
}
