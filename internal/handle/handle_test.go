package handle

import (
	"fmt"
	"go/ast"
	"go/importer"
	"go/parser"
	"go/token"
	"go/types"
	"math"
	"runtime"
	"strings"
	"testing"
	"time"

	"golang.org/x/tools/go/ssa"
	"golang.org/x/tools/go/ssa/ssautil"

	"github.com/mpyw/txbypass/internal/txcall"
)

// TestFreeVarOfNeverMadeLiteral reads the free variable of a literal that is
// never made: assigned to the blank identifier, it is bound by nothing. The
// rules skip such a literal, so they never ask, but the answer must still be
// safe: the free variable is a root of its own.
func TestFreeVarOfNeverMadeLiteral(t *testing.T) {
	pkg := literalPackage(t)
	f := pkg.Func("f")
	fv := f.AnonFuncs[0].FreeVars[0]
	ps := NewPaths("", libraryTypes{})
	if _, _, ok := loadAt(fv, nil); ok {
		t.Error("found a binding for a literal that is never made")
	}
	if !ps.Of(fv).Equal(ps.Of(fv)) {
		t.Error("the free variable is not the same handle as itself")
	}
	if ps.Of(fv).Equal(ps.Of(f.Params[0])) {
		t.Error("the free variable of a literal that is never made is bound to the parameter")
	}
}

func TestStaleEscapedRoot(t *testing.T) {
	pkg := literalPackage(t)
	ps := NewPaths("", libraryTypes{})
	for _, block := range pkg.Func("g").Blocks {
		for _, inst := range block.Instrs {
			load, ok := inst.(*ssa.UnOp)
			if !ok {
				continue
			}
			if _, stale := ps.staleOf(load); stale {
				if ps.Of(load).base != load {
					t.Error("a stale load from an escaped variable must be its own root")
				}
				return
			}
		}
	}
	t.Fatal("no stale load in g")
}

func literalPackage(t *testing.T) *ssa.Package {
	t.Helper()
	const src = `package p

func escape(p **int) { *p = nil }

func g(x *int) *int {
	escape(&x)
	var q *int
	defer func() { _ = q }()
	for i := 0; i < 2; i++ {
		if i > 0 { return q }
		q = x
	}
	return nil
}

func f(x *int) {
	_ = func() { _ = x }
}
`
	fset := token.NewFileSet()
	file, err := parser.ParseFile(fset, "p.go", src, 0)
	if err != nil {
		t.Fatal(err)
	}
	pkg, _, err := ssautil.BuildPackage(&types.Config{Importer: importer.Default()}, fset,
		types.NewPackage("p", "p"), []*ast.File{file}, ssa.GlobalDebug)
	if err != nil {
		t.Fatal(err)
	}
	return pkg
}

// TestOfLinearInBranches reads a loop whose body is a chain of n branches,
// each of which may reassign q, as q = q.Where(…). Each branch joins in a
// phi that leans on the phi of the loop, and Of reuses each answer once on a
// way n deep. Checking that the way is the one an answer was read on must
// take constant time, or Of takes time quadratic in n (issue #241). Eight
// times the branches must take less than 24 times as long: linear gives 8,
// quadratic 64, and caches alone have given more than 8 in CI. The two sizes
// take turns, and each keeps its least time, so that load from other tests
// slows both alike.
func TestOfLinearInBranches(t *testing.T) {
	const n = 2000
	readSmall, readLarge := ofBranches(t, n), ofBranches(t, 8*n)
	small, large := time.Duration(math.MaxInt64), time.Duration(math.MaxInt64)
	for range 10 {
		small = min(small, readSmall())
		large = min(large, readLarge())
	}
	t.Logf("%d branches: %v; %d branches: %v", n, small, 8*n, large)
	if large > 24*small {
		t.Errorf("Of takes %v on %d branches and %v on %d: more than linear", small, n, large, 8*n)
	}
}

// ofBranches builds a loop of n branches, and returns a function that reads
// q after it with a new Paths, and gives the time Of took. Each time q is the
// parameter.
func ofBranches(t *testing.T, n int) func() time.Duration {
	t.Helper()
	var b strings.Builder
	b.WriteString("package p\n\ntype Q struct{}\n\nfunc (q *Q) Where(string) *Q { return q }\n\n")
	b.WriteString("func f(q *Q, fs []int) *Q {\n\tfor _, f := range fs {\n")
	for i := range n {
		fmt.Fprintf(&b, "\t\tif f == %d {\n\t\t\tq = q.Where(\"\")\n\t\t}\n", i)
	}
	b.WriteString("\t}\n\treturn q\n}\n")
	fset := token.NewFileSet()
	file, err := parser.ParseFile(fset, "p.go", b.String(), 0)
	if err != nil {
		t.Fatal(err)
	}
	pkg, _, err := ssautil.BuildPackage(&types.Config{Importer: importer.Default()}, fset,
		types.NewPackage("p", "p"), []*ast.File{file}, 0)
	if err != nil {
		t.Fatal(err)
	}
	f := pkg.Func("f")
	var ret *ssa.Return
	for _, blk := range f.Blocks {
		if r, ok := blk.Instrs[len(blk.Instrs)-1].(*ssa.Return); ok {
			ret = r
		}
	}
	return func() time.Duration {
		ps := NewPaths("", libraryTypes{})
		runtime.GC()
		start := time.Now()
		got := ps.Of(ret.Results[0])
		took := time.Since(start)
		if !got.Equal(ps.Of(f.Params[0])) {
			t.Fatalf("q after the loop of %d branches is not the parameter q", n)
		}
		return took
	}
}

// libraryTypes knows the begins and the transactions of the tables alone.
type libraryTypes struct{}

func (libraryTypes) Begins(fn *types.Func) bool { return txcall.IsBeginFunc(fn) }

func (libraryTypes) Holds(t types.Type) bool { return txcall.HoldsTx(t) }

// TestFieldPrefixes checks both sides of #267. A private chain grows
// one slice, and extending a shared prefix cannot change its sibling.
func TestFieldPrefixes(t *testing.T) {
	f := types.NewField(token.NoPos, nil, "F", types.Typ[types.Int], false)
	g := types.NewField(token.NoPos, nil, "G", types.Typ[types.Int], false)
	var p Path
	allocs := testing.AllocsPerRun(5, func() {
		p = Path{}
		for range 1024 {
			p = p.with(f)
		}
	})
	if p.Depth() != 1024 || allocs > 32 {
		t.Errorf("depth %d in %.0f allocations", p.Depth(), allocs)
	}
	p.fields = p.fields[:1]
	left := p.With([]*types.Var{f})
	right := p.With([]*types.Var{g})
	if left.Fields()[1] != f || right.Fields()[1] != g {
		t.Error("extending one path changed another")
	}
}
