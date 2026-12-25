//declscope:namespace handle

package handle

import (
	"fmt"
	"go/ast"
	"go/importer"
	"go/parser"
	"go/token"
	"go/types"
	"strings"
	"testing"

	"golang.org/x/tools/go/ssa"
	"golang.org/x/tools/go/ssa/ssautil"
	"pgregory.net/rapid"
)

// staleHeader declares what the functions of these tests call.
const staleHeader = `package p

type T struct{}

func mk() *T { return new(T) }
func c() bool { return false }
func use(*T) {}
`

// staleVars is how many variables a generated function declares at its top.
const staleVars = 4

// staleGen writes one function whose variables hold pointers. A literal
// captures each variable, so that the SSA form keeps it in memory and has no
// φ-node. Most variables get one store, which is what a stale load needs.
type staleGen struct {
	t    *rapid.T
	out  strings.Builder
	vars []string
	// stored holds the variables that have a store.
	stored map[string]bool
	made   int
}

func (g *staleGen) line(depth int, format string, args ...any) {
	fmt.Fprintf(&g.out, strings.Repeat("\t", depth)+format+"\n", args...)
}

func (g *staleGen) pick(n int) int { return rapid.IntRange(0, n-1).Draw(g.t, "pick") }

func (g *staleGen) variable() string { return g.vars[g.pick(len(g.vars))] }

// value is a parameter, a new value or what a variable holds.
func (g *staleGen) value() string {
	switch g.pick(5) {
	case 0:
		return "p"
	case 1, 2:
		return "mk()"
	default:
		return g.variable()
	}
}

func (g *staleGen) declare(depth int) {
	v := fmt.Sprintf("v%d", g.made)
	g.made++
	g.line(depth, "var %s *T", v)
	g.line(depth, "defer func() { use(%s) }()", v)
	g.vars = append(g.vars, v)
}

func (g *staleGen) block(depth int) {
	scope := len(g.vars)
	for range 1 + g.pick(4) {
		g.stmt(depth)
	}
	g.vars = g.vars[:scope]
}

func (g *staleGen) stmt(depth int) {
	k := g.pick(12)
	if depth > 4 {
		k %= 7
	}
	switch k {
	case 0, 1, 2, 3:
		v := g.variable()
		if g.stored[v] && g.pick(8) > 0 {
			g.line(depth, "use(%s)", v)
			return
		}
		g.stored[v] = true
		g.line(depth, "%s = %s", v, g.value())
	case 4, 5:
		g.line(depth, "use(%s)", g.variable())
	case 6:
		g.line(depth, "func() { use(%s) }()", g.variable())
	case 7, 8:
		g.line(depth, "if c() {")
		g.block(depth + 1)
		g.line(depth, "}")
	case 9, 10:
		g.line(depth, "for c() {")
		g.block(depth + 1)
		g.line(depth, "}")
	case 11:
		scope := len(g.vars)
		g.line(depth, "{")
		g.declare(depth + 1)
		g.block(depth + 1)
		g.vars = g.vars[:scope]
		g.line(depth, "}")
	}
}

// staleFunction draws a function, and gives its SSA form and its source.
func staleFunction(t *rapid.T) (*ssa.Function, string) {
	g := &staleGen{t: t, stored: make(map[string]bool)}
	g.out.WriteString(staleHeader + "\nfunc f(p *T) {\n")
	for range staleVars {
		g.declare(1)
	}
	g.line(1, "for c() {")
	for range 3 {
		g.block(2)
	}
	g.line(1, "}")
	g.block(1)
	g.out.WriteString("}\n")
	src := g.out.String()
	return staleBuild(t, src), src
}

// staleBuild gives the SSA form of f in the package src.
func staleBuild(t rapid.TB, src string) *ssa.Function {
	t.Helper()
	fset := token.NewFileSet()
	file, err := parser.ParseFile(fset, "p.go", src, 0)
	if err != nil {
		t.Fatalf("%v\n%s", err, src)
	}
	pkg, _, err := ssautil.BuildPackage(&types.Config{Importer: importer.Default()}, fset,
		types.NewPackage("p", "p"), []*ast.File{file}, 0)
	if err != nil {
		t.Fatalf("%v\n%s", err, src)
	}
	return pkg.Func("f")
}

// staleInstrs are the instructions of fn in the order of its blocks.
func staleInstrs(fn *ssa.Function) []ssa.Instruction {
	var out []ssa.Instruction
	for _, b := range fn.Blocks {
		out = append(out, b.Instrs...)
	}
	return out
}

// staleNext are the instructions that may run right after in.
func staleNext(in ssa.Instruction) []ssa.Instruction {
	b := in.Block()
	if i := index(in); i+1 < len(b.Instrs) {
		return b.Instrs[i+1 : i+2]
	}
	var out []ssa.Instruction
	for _, s := range b.Succs {
		out = append(out, s.Instrs[0])
	}
	return out
}

// staleReach are the instructions that a path of one step or more from from
// runs, on a path that does not run stop. It is the meaning of stale.on taken
// one instruction at a time, with no reasoning about blocks.
func staleReach(from, stop ssa.Instruction) map[ssa.Instruction]bool {
	seen := make(map[ssa.Instruction]bool)
	queue := staleNext(from)
	for len(queue) > 0 {
		in := queue[0]
		queue = queue[1:]
		if in == stop || seen[in] {
			continue
		}
		seen[in] = true
		queue = append(queue, staleNext(in)...)
	}
	return seen
}

// staleLoads are the loads of the variables of fn, in fn and in its literals.
func staleLoads(fn *ssa.Function) []*ssa.UnOp {
	var out []*ssa.UnOp
	for _, f := range append([]*ssa.Function{fn}, fn.AnonFuncs...) {
		for _, in := range staleInstrs(f) {
			if v, ok := in.(*ssa.UnOp); ok && v.Op == token.MUL {
				out = append(out, v)
			}
		}
	}
	return out
}

// TestStaleFixedMatchesPaths holds Paths.fixed to its meaning: a value is
// fixed for a stale load exactly when no path from the store to the load,
// which does not make the variable again, defines the value or writes the
// variable it is.
func TestStaleFixedMatchesPaths(t *testing.T) {
	stales, moved, kept := 0, 0, 0
	rapid.Check(t, func(t *rapid.T) {
		fn, src := staleFunction(t)
		ps := NewPaths("", libraryTypes{})
		instrs := staleInstrs(fn)
		for _, v := range staleLoads(fn) {
			s, ok := ps.staleOf(v)
			if !ok {
				continue
			}
			stales++
			after := staleReach(s.store, s.alloc)
			between := func(in ssa.Instruction) bool {
				return after[in] && staleReach(in, s.alloc)[s.at]
			}
			for _, in := range instrs {
				u, ok := in.(ssa.Value)
				if !ok {
					continue
				}
				want := !between(in)
				if a, ok := u.(*ssa.Alloc); ok {
					for _, w := range instrs {
						if st, ok := w.(*ssa.Store); ok && st.Addr == a && between(st) {
							want = false
						}
					}
				}
				if got := ps.fixed(s, u); got != want {
					t.Fatalf("fixed(%s = %s) for the load at %q is %v, and the paths say %v\n%s", u.Name(), u, s.at, got, want, src)
				}
				if want {
					kept++
				} else {
					moved++
				}
			}
		}
	})
	t.Logf("%d stale loads, %d fixed values, %d others", stales, kept, moved)
	if stales < 100 || kept < 100 || moved < 100 {
		t.Errorf("the generator makes too few stale loads: %d, with %d fixed values and %d others", stales, kept, moved)
	}
}

// staleRun runs a function on a drawn choice at each branch, and holds the
// handle of each stale load to the run: what the handle's root holds when the
// store runs, it still holds when the load does. A nil read is left out, as in
// the rule. Each pointer is a number, and 0 is nil.
type staleRun struct {
	ps    *Paths
	loads []*ssa.UnOp
	vals  map[ssa.Value]int
	mem   map[int]int
	made  int
	// atStore is what the root of each stale load held when the store ran.
	atStore map[*ssa.UnOp]int
	// followed counts the stale loads whose handle is another value.
	followed int
}

// held is what a root holds: its value, or for a variable, its contents.
func (r *staleRun) held(root ssa.Value) int {
	if _, ok := root.(*ssa.Alloc); ok {
		return r.mem[r.vals[root]]
	}
	return r.vals[root]
}

func (r *staleRun) fresh() int {
	r.made++
	return r.made
}

// step runs one instruction, and reports a stale load whose root moved.
func (r *staleRun) step(in ssa.Instruction) error {
	switch in := in.(type) {
	case *ssa.Alloc:
		r.vals[in] = r.fresh()
		r.mem[r.vals[in]] = 0
	case *ssa.Call:
		r.vals[in] = r.fresh()
	case *ssa.Store:
		r.mem[r.vals[in.Addr]] = r.vals[in.Val]
		for _, v := range r.loads {
			if s, ok := r.ps.staleOf(v); ok && s.store == in {
				r.atStore[v] = r.held(r.ps.Of(v).base)
			}
		}
	case *ssa.UnOp:
		if in.Op != token.MUL {
			return nil
		}
		r.vals[in] = r.mem[r.vals[in.X]]
		base := r.ps.Of(in).base
		if _, stale := r.ps.staleOf(in); !stale || base == in || r.vals[in] == 0 {
			return nil
		}
		r.followed++
		if now := r.held(base); now != r.atStore[in] {
			return fmt.Errorf("the handle of %s = %s is %s = %s, which held %d at the store and %d at the load", in.Name(), in, base.Name(), base, r.atStore[in], now)
		}
	}
	return nil
}

// TestStaleHandleHoldsOnRuns runs generated functions with loops, and holds
// the handle of every stale load to the run. It is about what Of answers, so it covers a load that comes back to a variable still being read
// (Paths.settle), which TestStaleFixedMatchesPaths does not.
func TestStaleHandleHoldsOnRuns(t *testing.T) {
	followed := 0
	rapid.Check(t, func(t *rapid.T) {
		fn, src := staleFunction(t)
		for range 8 {
			// Of remembers its answers, so each run asks anew.
			r := &staleRun{
				ps: NewPaths("", libraryTypes{}), loads: staleLoads(fn), atStore: make(map[*ssa.UnOp]int),
				vals: make(map[ssa.Value]int), mem: make(map[int]int),
			}
			r.vals[fn.Params[0]] = r.fresh()
			b := fn.Blocks[0]
			for range 60 {
				for _, in := range b.Instrs {
					if err := r.step(in); err != nil {
						t.Fatalf("%v\n%s", err, src)
					}
				}
				if len(b.Succs) == 0 {
					break
				}
				b = b.Succs[rapid.IntRange(0, len(b.Succs)-1).Draw(t, "branch")]
			}
			followed += r.followed
		}
	})
	t.Logf("%d stale loads whose handle is another value", followed)
	if followed < 30 {
		t.Errorf("only %d stale loads have a handle that is another value", followed)
	}
}

// TestStaleComesBack reads a loop whose φ-node takes a stale load of a variable
// that holds the φ-node. The load comes back to a value still being read, so
// whether the answer holds for the load is asked once the answer is known
// (Paths.settle). A value made in each pass of the outer loop is another one
// when the load reads the store of an earlier pass. One made before the loop
// is the same.
func TestStaleComesBack(t *testing.T) {
	for _, tc := range []struct {
		name          string
		before, inner string
		followed      bool
	}{
		{name: "made before the loop", before: "t := mk()", followed: true},
		{name: "made in each pass", inner: "t := mk()", followed: false},
	} {
		t.Run(tc.name, func(t *testing.T) {
			fn := staleBuild(t, staleHeader+`
func f() {
	var a *T
	defer func() { use(a) }()
	`+tc.before+`
	for c() {
		`+tc.inner+`
		x := t
		for c() {
			if c() {
				a = x
			}
			x = a
		}
		use(x)
	}
}
`)
			ps := NewPaths("", libraryTypes{})
			var made, used ssa.Value
			for _, in := range staleInstrs(fn) {
				call, ok := in.(*ssa.Call)
				if !ok || call.Call.StaticCallee() == nil {
					continue
				}
				switch call.Call.StaticCallee().Name() {
				case "mk":
					made = call
				case "use":
					used = call.Call.Args[0]
				}
			}
			if _, ok := used.(*ssa.Phi); !ok {
				t.Fatalf("use is given %v, and the test needs a φ-node", used)
			}
			if got := ps.Of(used).base == made; got != tc.followed {
				t.Errorf("the φ-node has the handle of the value made: %v, want %v", got, tc.followed)
			}
		})
	}
}
