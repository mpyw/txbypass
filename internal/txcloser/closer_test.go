//declscope:namespace closer
package txcloser

import (
	"fmt"
	"go/ast"
	"go/parser"
	"go/token"
	"go/types"
	"math"
	"runtime"
	"strings"
	"testing"
	"time"

	"golang.org/x/tools/go/analysis"
	"golang.org/x/tools/go/ssa"

	"github.com/mpyw/txbypass/internal/declared"
	"github.com/mpyw/txbypass/internal/handle"
)

// buildCloser builds the package src, and a Closer for it that has asked
// nothing. No fact of another package is known.
func buildCloser(t *testing.T, src string) (*ssa.Package, *Closer) {
	t.Helper()
	fset := token.NewFileSet()
	f, err := parser.ParseFile(fset, "p.go", src, 0)
	if err != nil {
		t.Fatal(err)
	}
	info := &types.Info{
		Types:        make(map[ast.Expr]types.TypeAndValue),
		Defs:         make(map[*ast.Ident]types.Object),
		Uses:         make(map[*ast.Ident]types.Object),
		Implicits:    make(map[ast.Node]types.Object),
		Selections:   make(map[*ast.SelectorExpr]*types.Selection),
		Scopes:       make(map[ast.Node]*types.Scope),
		Instances:    make(map[*ast.Ident]types.Instance),
		FileVersions: make(map[*ast.File]string),
	}
	pkg := types.NewPackage("p", "p")
	if err := types.NewChecker(&types.Config{}, fset, pkg, info).Files([]*ast.File{f}); err != nil {
		t.Fatalf("%v\n%s", err, src)
	}
	prog := ssa.NewProgram(fset, ssa.SanityCheckFunctions)
	p := prog.CreatePackage(pkg, []*ast.File{f}, info, false)
	p.Build()
	pass := &analysis.Pass{
		Pkg:              pkg,
		TypesInfo:        info,
		ImportObjectFact: func(types.Object, analysis.Fact) bool { return false },
		ExportObjectFact: func(types.Object, analysis.Fact) {},
	}
	decl, _ := declared.New(pass, nil, nil)

	return p, New(pass, handle.NewPaths("", decl), decl)
}

// TestRootEndsLinearInHelpers asks about n helpers that end nothing and call
// nothing, one after another, as Export does. Each question settles its key,
// so the next fixpoint reads only its own (issue #65): the reads are n.
// Before settled, each fixpoint read every key from the first, n(n+1)/2 in
// all. Eight times the helpers must take less than 24 times as long: linear
// gives 8, quadratic 64, and caches alone may give more than 8, as they did
// for TestOfLinearInBranches. The two sizes take turns, and each keeps its
// least time, so that load from other tests slows both alike.
func TestRootEndsLinearInHelpers(t *testing.T) {
	const n = 500
	askSmall, askLarge := rootEndsHelpers(t, n), rootEndsHelpers(t, 8*n)
	small, large := time.Duration(math.MaxInt64), time.Duration(math.MaxInt64)
	for range 10 {
		small = min(small, askSmall())
		large = min(large, askLarge())
	}
	t.Logf("%d helpers: %v; %d helpers: %v", n, small, 8*n, large)
	if large > 24*small {
		t.Errorf("rootEnds takes %v on %d helpers and %v on %d: more than linear", small, n, large, 8*n)
	}
}

// rootEndsHelpers builds n helpers that each take a transaction and end
// nothing, and returns a function that asks about each with a new Closer,
// and gives the time the questions took.
func rootEndsHelpers(t *testing.T, n int) func() time.Duration {
	t.Helper()
	var b strings.Builder
	b.WriteString("package p\n\ntype Tx struct{}\n\nfunc (*Tx) Commit() error { return nil }\n")
	for i := range n {
		fmt.Fprintf(&b, "\nfunc h%d(tx *Tx) {}\n", i)
	}
	p, c := buildCloser(t, b.String())
	fns := make([]*ssa.Function, n)
	for i := range n {
		fns[i] = p.Func(fmt.Sprintf("h%d", i))
	}
	return func() time.Duration {
		closer := New(c.pass, handle.NewPaths("", c.decl), c.decl)
		runtime.GC()
		start := time.Now()
		for _, fn := range fns {
			if closer.rootEnds(fn, fn.Params[0]) {
				t.Fatalf("%v ends its parameter, though it does nothing", fn)
			}
		}
		return time.Since(start)
	}
}

// A chain of calls to a method without a body here has no closing
// parameter unless the fact says so. Counting the calls to Begins made
// by handle.Of detects a walk of each prefix without a timing threshold.
type closerReads struct {
	*declared.Set
	reads int
}

func (r *closerReads) Begins(fn *types.Func) bool {
	r.reads++
	return r.Set.Begins(fn)
}

func TestCloserSkipsFilterPrefixes(t *testing.T) {
	p, c := buildCloser(t, `package p
type DB struct{}
func (*DB) Commit() {}
func (*DB) Where() *DB
func f(db *DB) {
	q := db
	`+strings.Repeat("q = q.Where()\n", 128)+`
	q.Commit()
}`)
	r := &closerReads{Set: c.decl}
	c.paths = handle.NewPaths("", r)
	fn := p.Func("f")
	if !c.rootEnds(fn, fn.Params[0]) {
		t.Fatal("commit through the chain did not end db")
	}
	if r.reads != 128 {
		t.Errorf("read %d calls for 128 filters", r.reads)
	}
}
