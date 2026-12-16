//go:build leanmodel

// The differential test of scopeOnlyBound and scopeVarBound: it builds the
// real SSA of generated functions that keep a value built on the handle in
// variables, copy it between them, capture them in literals and use it, and
// holds the walk from each such value to the Lean port,
// proof/Txbypass/Bound/Walk.lean. The Lean model proves the port's yes sound
// on every graph that passes Graph.wf (Graph.bound_sound), and ends on every
// graph (Graph.bound_ends). The functions keep the value in a field, a
// pointer to a variable, a variable a literal writes, and a package-level
// variable too (#250, #251), and in a field of a struct variable or literal,
// used as a whole, copied, or through the field (#258).
//
//declscope:namespace scope
package internal

import (
	"encoding/json"
	"fmt"
	"go/ast"
	"go/importer"
	"go/parser"
	"go/token"
	"go/types"
	"math/rand/v2"
	"slices"
	"strings"
	"testing"
	"time"

	"golang.org/x/tools/go/ssa"
	"golang.org/x/tools/go/ssa/ssautil"

	"github.com/mpyw/txbypass/internal/handle"
	"github.com/mpyw/txbypass/internal/leanmodel"
)

const (
	// scopeBoundPackages packages of scopeBoundPerPackage functions each are generated.
	scopeBoundPackages   = 20
	scopeBoundPerPackage = 100
	// scopeBoundMinPerShape is how many values each shape needs. Observed: at
	// least 147, for a pointer copied back and forth.
	scopeBoundMinPerShape = 100
)

// scopeBoundHeader declares what the generated functions use.
const scopeBoundHeader = `package p

type DB struct{}

type Tx struct{}

type Manager struct {
	DB *DB
	N  int
}

func NewManager(db *DB) *Manager { return &Manager{DB: db} }

func (m *Manager) Exists(name string) bool               { return false }
func (m *Manager) CreateWithTx(tx *Tx, name string) error { return nil }
func (m *Manager) Self() *Manager                        { return m }

type holder struct{ m *Manager }

type Service struct {
	m *Manager
	n int
}

func (s Service) Run(tx *Tx) error { return nil }
func (s Service) Count() int       { return 0 }

type PService struct{ m, m2 *Manager }

func (s *PService) Run(tx *Tx) error { return nil }
func (s *PService) Count() int       { return 0 }

var global *Manager

func cond() bool { return false }
func use(any)    {}
`

// scopeBoundVars is how many variables of *Manager each function has.
const scopeBoundVars = 3

// scopeBoundGen writes the body of one function.
type scopeBoundGen struct {
	rng *rand.Rand
	out strings.Builder
}

func (g *scopeBoundGen) line(depth int, s string) {
	g.out.WriteString(strings.Repeat("\t", depth+1))
	g.out.WriteString(s)
	g.out.WriteByte('\n')
}

func (g *scopeBoundGen) m() string { return fmt.Sprintf("m%d", g.rng.IntN(scopeBoundVars)) }

func (g *scopeBoundGen) made() string {
	if g.rng.IntN(2) == 0 {
		return "&Manager{DB: db}"
	}
	return "NewManager(db)"
}

func (g *scopeBoundGen) block(depth int) {
	for range 1 + g.rng.IntN(4) {
		g.stmt(depth)
	}
}

func (g *scopeBoundGen) stmt(depth int) {
	deep := depth < 3
	switch k := g.rng.IntN(54); {
	case k < 8:
		g.line(depth, "_ = "+g.m()+".CreateWithTx(tx, name)")
	case k < 10:
		g.line(depth, "_ = "+g.m()+".Exists(name)")
	case k < 11:
		g.line(depth, "_ = "+g.m()+".DB")
	case k < 12:
		g.line(depth, g.m()+".N = 1")
	case k < 16:
		g.line(depth, g.m()+" = "+g.m())
	case k < 20:
		// A literal copies one variable to another: both are captured, so
		// both live in memory (#208).
		if g.rng.IntN(2) == 0 {
			g.line(depth, "defer func() { "+g.m()+" = "+g.m()+" }()")
		} else {
			g.line(depth, "func() { "+g.m()+" = "+g.m()+" }()")
		}
	case k < 23:
		g.line(depth, "func() { _ = "+g.m()+".CreateWithTx(tx, name) }()")
	case k < 24:
		g.line(depth, "func() { _ = "+g.m()+".Exists(name) }()")
	case k < 25:
		g.line(depth, "func() { func() { "+g.m()+" = "+g.m()+" }() }()")
	case k < 27:
		g.line(depth, g.m()+" = "+g.made())
	case k < 28:
		g.line(depth, "use("+g.m()+")")
	case k < 29:
		m := g.m()
		g.line(depth, m+" = "+m+".Self()")
	case k < 30:
		g.line(depth, "use(&"+g.m()+")")
	case k < 31 && g.rng.IntN(12) == 0:
		// #251: a literal writes the variable it captures.
		m := g.m()
		g.line(depth, "func() { "+m+" = "+g.made()+"; _ = "+m+".CreateWithTx(tx, name) }()")
	case k < 32 && g.rng.IntN(12) == 0:
		// #251: a pointer to the variable, read back.
		g.line(depth, "{ p := &"+g.m()+"; func() { _ = p }(); _ = (*p).Exists(name) }")
	case k < 33 && g.rng.IntN(12) == 0:
		// #251: the value kept in a field, read back through another address.
		g.line(depth, "{ var h holder; h.m = "+g.m()+"; _ = h.m.Exists(name) }")
	case k < 34 && g.rng.IntN(12) == 0:
		// #250: a package-level variable.
		g.line(depth, "global = "+g.m())
	case k < 37 && deep:
		g.line(depth, "if cond() {")
		g.block(depth + 1)
		if g.rng.IntN(2) == 0 {
			g.line(depth, "} else {")
			g.block(depth + 1)
		}
		g.line(depth, "}")
	case k < 40 && deep:
		g.line(depth, "for cond() {")
		g.block(depth + 1)
		g.line(depth, "}")
	case k < 42:
		// #208: orig := m; defer func() { m = orig }(); m = orig.
		a, b := g.m(), g.m()
		g.line(depth, "defer func() { "+a+" = "+b+" }()")
		g.line(depth, b+" = "+a)
	// #258: the value kept in a field of a struct variable, h for the whole
	// function.
	case k < 44:
		g.line(depth, "h.m = "+g.m())
	case k < 46:
		g.line(depth, g.m()+" = h.m")
	case k < 48:
		g.line(depth, "_ = h.m.CreateWithTx(tx, name)")
	case k < 49:
		g.line(depth, "h.m = h.m")
	case k < 50 && g.rng.IntN(3) == 0:
		g.line(depth, "_ = h.m.Exists(name)")
	case k < 51 && g.rng.IntN(3) == 0:
		g.line(depth, "func() { h.m = "+g.m()+" }()")
	case k < 54:
		g.service(depth)
	default:
		g.line(depth, "_ = "+g.m()+".CreateWithTx(tx, name)")
	}
}

// service writes a struct literal that keeps the value, used as a whole or
// through its field (#258).
func (g *scopeBoundGen) service(depth int) {
	m := g.m()
	switch g.rng.IntN(11) {
	case 0, 1:
		g.line(depth, "{ svc := Service{m: "+m+"}; _ = svc.Run(tx) }")
	case 2, 3:
		g.line(depth, "{ svc := &PService{m: "+m+", m2: "+g.m()+"}; _ = svc.Run(tx) }")
	case 4, 5:
		g.line(depth, "{ svc := Service{m: "+m+", n: 1}; _ = svc.n; _ = svc.m.CreateWithTx(tx, name) }")
	case 6:
		g.line(depth, "{ svc := Service{m: "+m+"}; _ = svc.Count() }")
	case 7:
		g.line(depth, "{ svc := &PService{m: "+m+"}; _ = svc.m.Exists(name) }")
	case 8:
		g.line(depth, "{ svc := Service{m: "+m+"}; use(svc) }")
	case 9:
		g.line(depth, "{ svc := &PService{m: "+m+"}; _ = svc.Count() }")
	default:
		g.line(depth, "{ svc := Service{m: "+m+"}; s2 := svc; _ = s2.Run(tx); "+g.m()+" = svc.m }")
	}
}

// scopeBoundTypes tells no begins and no transactions: the test names the
// transaction itself.
type scopeBoundTypes struct{}

func (scopeBoundTypes) Begins(*types.Func) bool { return false }
func (scopeBoundTypes) Holds(types.Type) bool   { return false }

// scopeBoundCase is one value asked about, read into the Lean model's terms.
type scopeBoundCase struct {
	name    string
	src     string
	request map[string]any
	// bound, only and seen are what the Go walk answered.
	bound, only bool
	seen        []string
	shapes      []string
}

// scopeBoundIDs numbers the values of one function.
type scopeBoundIDs struct {
	ids  map[ssa.Value]int
	next int
}

func (ids *scopeBoundIDs) of(v ssa.Value) int {
	if n, ok := ids.ids[v]; ok {
		return n
	}
	ids.ids[v] = ids.fresh()
	return ids.ids[v]
}

// fresh is a number no value has, for an instruction that defines none.
func (ids *scopeBoundIDs) fresh() int {
	ids.next++
	return ids.next - 1
}

// scopeBoundRead reads fn and its literals, as the Lean model takes them. starts
// are the values built on the handle, and defs the instruction that
// defines each, which the request leaves out: the value asked about holds
// obj from the start.
func scopeBoundRead(fn *ssa.Function, ids *scopeBoundIDs) (instrs [][]any, defs map[ssa.Value]int, starts []ssa.Value) {
	defs = make(map[ssa.Value]int)
	var read func(fn *ssa.Function)
	read = func(fn *ssa.Function) {
		for _, b := range fn.Blocks {
			for _, instr := range b.Instrs {
				instrs = append(instrs, scopeBoundInstr(instr, ids))
				switch instr := instr.(type) {
				case *ssa.Alloc:
					if instr.Comment == "complit" && types.Identical(instr.Type(), types.NewPointer(scopeBoundManager(fn))) {
						starts = append(starts, instr)
						defs[instr] = len(instrs) - 1
					}
				case *ssa.Call:
					if callee := instr.Common().StaticCallee(); callee != nil && callee.Name() == "NewManager" {
						starts = append(starts, instr)
					}
				}
			}
		}
		for _, anon := range fn.AnonFuncs {
			read(anon)
		}
	}
	read(fn)
	return instrs, defs, starts
}

func scopeBoundManager(fn *ssa.Function) types.Type {
	return fn.Pkg.Pkg.Scope().Lookup("Manager").Type()
}

func scopeBoundIDList(vs []ssa.Value, ids *scopeBoundIDs) []int {
	out := []int{}
	for _, v := range vs {
		out = append(out, ids.of(v))
	}
	return out
}

func scopeBoundInstr(instr ssa.Instruction, ids *scopeBoundIDs) []any {
	switch instr := instr.(type) {
	case *ssa.DebugRef:
		return []any{"debug", ids.of(instr.X)}
	case ssa.CallInstruction:
		c := instr.Common()
		return []any{"call", ids.of(c.Value), scopeBoundIDList(c.Args, ids)}
	case *ssa.FieldAddr:
		return []any{"field", ids.of(instr.X), ids.of(instr), instr.Field}
	case *ssa.Store:
		return []any{"store", ids.of(instr.Addr), ids.of(instr.Val)}
	case *ssa.UnOp:
		if instr.Op == token.MUL {
			if _, ok := instr.Type().Underlying().(*types.Struct); ok {
				return []any{"copy", ids.of(instr.X), ids.of(instr)}
			}
			return []any{"load", ids.of(instr.X), ids.of(instr)}
		}
	case *ssa.Field:
		return []any{"ext", ids.of(instr.X), ids.of(instr), instr.Field}
	case *ssa.Alloc:
		return []any{"alloc", ids.of(instr)}
	case *ssa.MakeClosure:
		free := instr.Fn.(*ssa.Function).FreeVars
		bs := [][]int{}
		for i, b := range instr.Bindings {
			bs = append(bs, []int{ids.of(b), ids.of(free[i])})
		}
		return []any{"close", bs}
	}
	var ops []ssa.Value
	for _, op := range instr.Operands(nil) {
		if *op != nil {
			ops = append(ops, *op)
		}
	}
	d := 0
	if v, ok := instr.(ssa.Value); ok {
		d = ids.of(v)
	} else {
		d = ids.fresh()
	}
	return []any{"other", d, scopeBoundIDList(ops, ids)}
}

// scopeBoundAsk runs the Go walk from v. vars are the variables it read, and
// fields the struct variables, each with a field it read.
func scopeBoundAsk(c *checker, s txScope, v ssa.Value) (bound, only bool, vars map[ssa.Value]bool, fields []scopePlace) {
	seen := make(map[scopePlace]bool)
	bound, only = c.scopeOnlyBound(s, v, seen)
	vars = make(map[ssa.Value]bool)
	for p := range seen {
		if p.field < 0 {
			vars[p.addr] = true
		} else {
			fields = append(fields, p)
		}
	}
	return bound, only, vars, fields
}

// scopeBoundCopied reports whether a struct variable of fields is read as a
// whole: copied, as svc in svc.Run(tx) with a value receiver.
func scopeBoundCopied(fields []scopePlace) bool {
	return slices.ContainsFunc(fields, func(p scopePlace) bool {
		return slices.ContainsFunc(*p.addr.Referrers(), func(r ssa.Instruction) bool {
			_, ok := r.(*ssa.UnOp)
			return ok
		})
	})
}

// scopeBoundVar is the variable a free variable is bound to, through every
// literal that captures it, or a itself.
func scopeBoundVar(a ssa.Value) ssa.Value {
	for {
		fv, ok := a.(*ssa.FreeVar)
		if !ok {
			return a
		}
		fn := fv.Parent()
		made := (*fn.Referrers())[0].(*ssa.MakeClosure)
		a = made.Bindings[slices.Index(fn.FreeVars, fv)]
	}
}

// scopeBoundCycle reports whether a variable of seen is stored a load of another
// that is, in turn, stored a load of it, through any chain of copies: a
// pointer copied back and forth (#208). A free variable counts as the
// variable it is bound to.
func scopeBoundCycle(seen map[ssa.Value]bool) bool {
	next := make(map[ssa.Value][]ssa.Value)
	for a := range seen {
		for _, ref := range *a.Referrers() {
			if st, ok := ref.(*ssa.Store); ok && st.Addr == a {
				if l, ok := st.Val.(*ssa.UnOp); ok && l.Op == token.MUL && seen[l.X] {
					from, to := scopeBoundVar(l.X), scopeBoundVar(a)
					if from != to {
						next[from] = append(next[from], to)
					}
				}
			}
		}
	}
	for start := range next {
		reached := map[ssa.Value]bool{}
		todo := slices.Clone(next[start])
		for len(todo) > 0 {
			v := todo[len(todo)-1]
			todo = todo[:len(todo)-1]
			if v == start {
				return true
			}
			if !reached[v] {
				reached[v] = true
				todo = append(todo, next[v]...)
			}
		}
	}
	return false
}

func scopeBoundBuild(t *testing.T, src string) *ssa.Package {
	t.Helper()
	fset := token.NewFileSet()
	file, err := parser.ParseFile(fset, "p.go", src, 0)
	if err != nil {
		t.Fatalf("%v\n%s", err, src)
	}
	pkg, _, err := ssautil.BuildPackage(&types.Config{Importer: importer.Default()}, fset,
		types.NewPackage("p", "p"), []*ast.File{file}, ssa.SanityCheckFunctions|ssa.GlobalDebug)
	if err != nil {
		t.Fatalf("%v\n%s", err, src)
	}
	return pkg
}

func TestBoundAgreesWithLean(t *testing.T) {
	rng := rand.New(rand.NewPCG(235, 7))
	var cases []*scopeBoundCase
	for pi := range scopeBoundPackages {
		var src strings.Builder
		src.WriteString(scopeBoundHeader)
		bodies := make([]string, scopeBoundPerPackage)
		for fi := range scopeBoundPerPackage {
			g := &scopeBoundGen{rng: rng}
			g.block(0)
			bodies[fi] = g.out.String()
			fmt.Fprintf(&src, "\nfunc f%d(db *DB, tx *Tx, name string) {\n\tvar h holder\n", fi)
			for i := range scopeBoundVars {
				if i == 0 || g.rng.IntN(2) == 0 {
					fmt.Fprintf(&src, "\tm%d := %s\n", i, g.made())
				} else {
					fmt.Fprintf(&src, "\tvar m%d *Manager\n", i)
				}
			}
			src.WriteString(bodies[fi])
			for i := range scopeBoundVars {
				fmt.Fprintf(&src, "\t_ = m%d\n", i)
			}
			src.WriteString("\t_ = h\n")
			src.WriteString("}\n")
		}
		p := scopeBoundBuild(t, src.String())
		for fi := range scopeBoundPerPackage {
			fn := p.Func(fmt.Sprintf("f%d", fi))
			c := &checker{paths: handle.NewPaths("", scopeBoundTypes{})}
			s := txScope{txs: []handle.Path{c.paths.Of(fn.Params[1])}}
			ids := &scopeBoundIDs{ids: make(map[ssa.Value]int)}
			instrs, defs, starts := scopeBoundRead(fn, ids)
			// The values that are the transaction, as scopeOnlyBound tells
			// them.
			txs, globals := []int{}, []int{}
			for v, id := range ids.ids {
				if slices.ContainsFunc(s.txs, c.paths.Of(v).Within) {
					txs = append(txs, id)
				}
				// A package-level variable, a function and a constant have
				// no referrers.
				if v.Referrers() == nil {
					globals = append(globals, id)
				}
			}
			for si, v := range starts {
				kept := instrs
				if d, ok := defs[v]; ok {
					kept = slices.Delete(slices.Clone(instrs), d, d+1)
				}
				bc := &scopeBoundCase{
					name: fmt.Sprintf("package %d, f%d, value %d (%v)", pi, fi, si, v),
					src:  bodies[fi],
					request: map[string]any{
						"fn": "bound", "instrs": kept, "txs": txs, "globals": globals, "v": ids.of(v),
					},
				}
				bound, only, seen, fields := scopeBoundAsk(c, s, v)
				bc.bound, bc.only = bound, only
				for a := range seen {
					bc.seen = append(bc.seen, fmt.Sprint(ids.of(a)))
				}
				for _, p := range fields {
					bc.seen = append(bc.seen, fmt.Sprintf("[%d,%d]", ids.of(p.addr), p.field))
				}
				slices.Sort(bc.seen)
				if only {
					if bound {
						bc.shapes = append(bc.shapes, "bound")
					}
					if len(seen) > 0 {
						bc.shapes = append(bc.shapes, "a variable read")
					}
					if len(seen) > 1 {
						bc.shapes = append(bc.shapes, "two variables read")
					}
					for a := range seen {
						if _, ok := a.(*ssa.FreeVar); ok {
							bc.shapes = append(bc.shapes, "a free variable read")
							break
						}
					}
					if scopeBoundCycle(seen) {
						bc.shapes = append(bc.shapes, "copied back and forth")
					}
					if len(fields) > 0 {
						bc.shapes = append(bc.shapes, "a field read")
						if bound {
							bc.shapes = append(bc.shapes, "bound through a field")
						}
					}
					if scopeBoundCopied(fields) {
						bc.shapes = append(bc.shapes, "a struct copied")
					}
				} else {
					bc.shapes = append(bc.shapes, "not bound")
				}
				cases = append(cases, bc)
			}
		}
	}
	requests := make([]map[string]any, len(cases))
	for i, c := range cases {
		requests[i] = c.request
	}
	asked := time.Now()
	answers := leanmodel.Ask(t, requests)
	t.Logf("the Lean model took %v", time.Since(asked))
	shapes := make(map[string]int)
	for i, c := range cases {
		var ans struct {
			Wf    bool              `json:"wf"`
			Bound bool              `json:"bound"`
			Only  bool              `json:"only"`
			Seen  []json.RawMessage `json:"seen"`
		}
		if err := json.Unmarshal(answers[i], &ans); err != nil {
			t.Fatal(err)
		}
		if !ans.Wf {
			t.Fatalf("%s: the graph fails Graph.wf, so the theorems say nothing of it\n%s\n%v", c.name, c.src, c.request["instrs"])
		}
		for _, s := range c.shapes {
			shapes[s]++
		}
		seen := make([]string, len(ans.Seen))
		for i, p := range ans.Seen {
			seen[i] = string(p)
		}
		slices.Sort(seen)
		if c.bound != ans.Bound || c.only != ans.Only {
			t.Errorf("%s: Go gives bound %v, only %v, the Lean port %v, %v\nfunc:\n%s", c.name, c.bound, c.only, ans.Bound, ans.Only, c.src)
			continue
		}
		// A walk that failed returned at the first referrer that failed,
		// which depends on the order of the referrers.
		if c.only && !slices.Equal(c.seen, seen) {
			t.Errorf("%s: Go read the places %v, the Lean port %v\nfunc:\n%s", c.name, c.seen, seen, c.src)
		}
	}
	t.Logf("compared %d values, shapes %v", len(cases), shapes)
	for _, s := range []string{"bound", "not bound", "a variable read", "two variables read", "a free variable read", "copied back and forth",
		"a field read", "bound through a field", "a struct copied"} {
		if shapes[s] < scopeBoundMinPerShape {
			t.Errorf("only %d values of shape %q, fewer than %d", shapes[s], s, scopeBoundMinPerShape)
		}
	}
}
