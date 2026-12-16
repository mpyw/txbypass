//go:build leanmodel

// The differential test of solve: it builds the real SSA of generated
// functions, runs solve on each, and holds the state before every
// instruction to what the Lean port, proof/Txbypass/Region/Solve.lean, gives
// for the same blocks. The Lean model proves that state is the one on every
// path from the entry, for every graph that passes Graph.wf, so the test also
// requires each graph to pass it.
//
//declscope:namespace region
package region

import (
	"encoding/json"
	"fmt"
	"go/ast"
	"go/parser"
	"go/token"
	"go/types"
	"math/rand/v2"
	"strings"
	"testing"
	"time"

	"golang.org/x/tools/go/ssa"

	"github.com/mpyw/txbypass/internal/leanmodel"
)

const (
	// leanPackages packages of leanPerPackage functions each are generated.
	leanPackages   = 20
	leanPerPackage = 100
	// leanMinPerShape is how many compared functions each shape needs.
	// Observed: at least 448, for a check that another error reaches.
	leanMinPerShape = 400
	// leanMaxSkipped is how many functions may lose their begin to the
	// builder, which deletes a begin after a return. Observed: 0.
	leanMaxSkipped = leanPackages * leanPerPackage / 4
)

// leanHeader declares what the generated functions call. fatal never
// returns, and the builder is told so.
const leanHeader = `package p

type Tx struct{}

func begin() (*Tx, error) { return nil, nil }
func end(*Tx)            {}
func use(*Tx)            {}
func step()              {}
func cond() bool         { return false }
func fail() error        { return nil }
func fatal()             { panic(0) }
`

// leanGen writes the body of one function.
type leanGen struct {
	rng    *rand.Rand
	out    strings.Builder
	placed bool
}

func (g *leanGen) line(depth int, s string) {
	g.out.WriteString(strings.Repeat("\t", depth+1))
	g.out.WriteString(s)
	g.out.WriteByte('\n')
}

// block writes a list of statements. hasTx is whether tx and err are in
// scope, loops how many loops hold the list.
func (g *leanGen) block(depth, loops int, hasTx bool) {
	n := 1 + g.rng.IntN(4)
	for range n {
		if !g.placed && g.rng.IntN(3) == 0 {
			g.placed = true
			hasTx = true
			g.line(depth, "tx, err := begin()")
			g.line(depth, "_, _ = tx, err")

			continue
		}
		g.stmt(depth, loops, hasTx)
	}
	switch k := g.rng.IntN(12); {
	case k == 0:
		g.line(depth, "return")
	case k == 1:
		g.line(depth, "fatal()")
	case k == 2 && loops > 0:
		g.line(depth, "break")
	case k == 3 && loops > 0:
		g.line(depth, "continue")
	}
}

func (g *leanGen) stmt(depth, loops int, hasTx bool) {
	deep := depth < 4
	switch k := g.rng.IntN(11); {
	case k < 2 && hasTx:
		g.line(depth, "end(tx)")
	case k < 3 && hasTx:
		g.line(depth, "use(tx)")
	case k == 10 && hasTx:
		g.line(depth, "err = fail()")
	case k < 5 && hasTx && deep:
		op := "!="
		if g.rng.IntN(3) == 0 {
			op = "=="
		}
		g.line(depth, "if err "+op+" nil {")
		g.block(depth+1, loops, hasTx)
		g.line(depth, "}")
	case k < 7 && deep:
		g.line(depth, "if cond() {")
		g.block(depth+1, loops, hasTx)
		if g.rng.IntN(2) == 0 {
			g.line(depth, "} else {")
			g.block(depth+1, loops, hasTx)
		}
		g.line(depth, "}")
	case k < 9 && deep:
		g.line(depth, "for cond() {")
		g.block(depth+1, loops+1, hasTx)
		g.line(depth, "}")
	default:
		g.line(depth, "step()")
	}
}

// leanFunc returns the body of a function that holds a begin.
func leanFunc(rng *rand.Rand) string {
	for {
		g := &leanGen{rng: rng}
		g.block(0, 0, false)
		if g.placed {
			return g.out.String()
		}
	}
}

// leanBuild builds the SSA of src, with fatal known never to return.
func leanBuild(t *testing.T, src string) *ssa.Package {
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
	prog.SetNoReturn(func(fn *types.Func) bool { return fn.Name() == "fatal" })
	p := prog.CreatePackage(pkg, []*ast.File{f}, info, false)
	p.Build()

	return p
}

// leanCase is one generated function, read into the Lean model's terms.
type leanCase struct {
	name   string
	fn     *ssa.Function
	begin  *ssa.Call
	err    ssa.Value
	ends   map[ssa.Instruction]bool
	stores map[ssa.Instruction]bool
	blocks []map[string]any
	shapes []string
}

// leanRead reads fn's blocks as the Lean model takes them, with err as one
// variable: a call of fail stores another error in it, and every comparison
// with nil is a check of it, since the generator compares nothing else. It
// does not read the φ-nodes of err, which solve follows.
func leanRead(p *ssa.Package, fn *ssa.Function) *leanCase {
	c := &leanCase{name: fn.Name(), fn: fn, ends: make(map[ssa.Instruction]bool), stores: make(map[ssa.Instruction]bool)}
	for _, b := range fn.Blocks {
		for _, instr := range b.Instrs {
			call, ok := instr.(*ssa.Call)
			if !ok {
				continue
			}
			switch call.Common().StaticCallee() {
			case p.Func("begin"):
				c.begin = call
			case p.Func("end"):
				c.ends[instr] = true
			case p.Func("fail"):
				c.stores[instr] = true
			}
		}
	}
	if c.begin == nil {
		return nil
	}
	for _, ref := range *c.begin.Referrers() {
		if ex, ok := ref.(*ssa.Extract); ok && ex.Index == 1 {
			c.err = ex
		}
	}
	for _, b := range fn.Blocks {
		c.blocks = append(c.blocks, map[string]any{
			"instrs": c.instrs(b),
			"succs":  leanIndices(b.Succs),
			"preds":  leanIndices(b.Preds),
			"failed": leanFailedSucc(b),
		})
	}
	c.shapes = c.shapesOf(p)

	return c
}

func (c *leanCase) instrs(b *ssa.BasicBlock) []string {
	out := make([]string, 0, len(b.Instrs))
	for _, instr := range b.Instrs {
		switch {
		case instr == ssa.Instruction(c.begin):
			out = append(out, "begin")
		case c.ends[instr]:
			out = append(out, "ends")
		case c.stores[instr]:
			out = append(out, "store")
		default:
			if _, ok := instr.(*ssa.Panic); ok {
				out = append(out, "exit")
			} else {
				out = append(out, "other")
			}
		}
	}

	return out
}

func leanIndices(bs []*ssa.BasicBlock) []int {
	out := make([]int, 0, len(bs))
	for _, b := range bs {
		out = append(out, b.Index)
	}

	return out
}

// leanFailedSucc is the place in b.Succs of the edge taken when err is set, or
// nil.
func leanFailedSucc(b *ssa.BasicBlock) any {
	cond, ok := b.Instrs[len(b.Instrs)-1].(*ssa.If)
	if !ok {
		return nil
	}
	cmp, ok := cond.Cond.(*ssa.BinOp)
	if !ok {
		return nil
	}
	isNil := func(v ssa.Value) bool {
		k, ok := v.(*ssa.Const)
		return ok && k.IsNil()
	}
	if !isNil(cmp.X) && !isNil(cmp.Y) {
		return nil
	}
	switch cmp.Op {
	case token.NEQ:
		return 0
	case token.EQL:
		return 1
	}

	return nil
}

// shapesOf names the shapes the test needs a floor of.
func (c *leanCase) shapesOf(p *ssa.Package) []string {
	var shapes []string
	var headers []*ssa.BasicBlock
	ends := 0
	fatal := false
	join := false
	// other is a check of err that another error may reach.
	other := false
	for _, b := range c.fn.Blocks {
		for _, s := range b.Succs {
			if s.Dominates(b) {
				headers = append(headers, s)
			}
		}
		_, panics := b.Instrs[len(b.Instrs)-1].(*ssa.Panic)
		for _, instr := range b.Instrs {
			if c.ends[instr] {
				ends++
			}
			if call, ok := instr.(*ssa.Call); ok && panics && call.Common().StaticCallee() == p.Func("fatal") {
				fatal = true
			}
		}
		if leanFailedSucc(b) != nil && leanMeet(b.Succs[0], b.Succs[1]) {
			join = true
		}
		if leanFailedSucc(b) != nil {
			cmp := b.Instrs[len(b.Instrs)-1].(*ssa.If).Cond.(*ssa.BinOp)
			if cmp.X != c.err && cmp.Y != c.err {
				other = true
			}
		}
	}
	if len(headers) > 0 {
		shapes = append(shapes, "loop")
	}
	if leanNested(headers) {
		shapes = append(shapes, "nested loops")
	}
	if join {
		shapes = append(shapes, "join after an error check")
	}
	if fatal {
		shapes = append(shapes, "call that never returns")
	}
	if other {
		shapes = append(shapes, "check that another error reaches")
	}
	if ends >= 2 {
		shapes = append(shapes, "two ends or more")
	}

	return shapes
}

// leanNested reports whether one loop's header is inside another loop: the
// outer header dominates it, and it reaches the outer header again.
func leanNested(headers []*ssa.BasicBlock) bool {
	for _, h := range headers {
		for _, h2 := range headers {
			if h != h2 && h.Dominates(h2) && leanReaches(h2, h) {
				return true
			}
		}
	}

	return false
}

func leanReachable(from *ssa.BasicBlock) map[*ssa.BasicBlock]bool {
	seen := map[*ssa.BasicBlock]bool{from: true}
	stack := []*ssa.BasicBlock{from}
	for len(stack) > 0 {
		b := stack[len(stack)-1]
		stack = stack[:len(stack)-1]
		for _, s := range b.Succs {
			if !seen[s] {
				seen[s] = true
				stack = append(stack, s)
			}
		}
	}

	return seen
}

func leanReaches(from, to *ssa.BasicBlock) bool {
	return leanReachable(from)[to]
}

// leanMeet reports whether some block is reached from both a and b.
func leanMeet(a, b *ssa.BasicBlock) bool {
	ra := leanReachable(a)
	for x := range leanReachable(b) {
		if ra[x] {
			return true
		}
	}

	return false
}

// goStates runs solve on the case from start, and returns the state before
// each instruction, block by block, as the Lean model names them.
func (c *leanCase) goStates(start status) [][]string {
	ends := make(map[ssa.Instruction]bool)
	for _, b := range c.fn.Blocks {
		for _, instr := range b.Instrs {
			ends[instr] = c.ends[instr]
		}
	}
	r := &Region{
		begin: c.begin, err: c.err, ends: ends,
		entry: make(map[*ssa.BasicBlock]state), at: make(map[ssa.Instruction]status),
		bodies: make(map[*ssa.Function]bool),
	}
	r.solve(c.fn, start)
	names := map[status]string{dead: "dead", open: "open", closed: "closed"}
	out := make([][]string, len(c.fn.Blocks))
	for i, b := range c.fn.Blocks {
		out[i] = []string{}
		for _, instr := range b.Instrs {
			out[i] = append(out[i], names[r.at[instr]])
		}
	}

	return out
}

func TestSolveAgreesWithLean(t *testing.T) {
	rng := rand.New(rand.NewPCG(235, 4))
	var cases []*leanCase
	var srcs []string
	skipped := 0
	for pi := range leanPackages {
		var src strings.Builder
		src.WriteString(leanHeader)
		bodies := make([]string, leanPerPackage)
		for fi := range leanPerPackage {
			bodies[fi] = leanFunc(rng)
			fmt.Fprintf(&src, "\nfunc f%d() {\n%s}\n", fi, bodies[fi])
		}
		p := leanBuild(t, src.String())
		for fi := range leanPerPackage {
			c := leanRead(p, p.Func(fmt.Sprintf("f%d", fi)))
			if c == nil {
				skipped++

				continue
			}
			c.name = fmt.Sprintf("package %d, f%d", pi, fi)
			cases = append(cases, c)
			srcs = append(srcs, bodies[fi])
		}
	}
	if skipped > leanMaxSkipped {
		t.Fatalf("%d functions lost their begin, more than %d", skipped, leanMaxSkipped)
	}
	starts := []status{closed, open}
	startNames := map[status]string{closed: "closed", open: "open"}
	var requests []map[string]any
	for _, c := range cases {
		for _, s := range starts {
			requests = append(requests, map[string]any{"fn": "region", "start": startNames[s], "blocks": c.blocks})
		}
	}
	asked := time.Now()
	answers := leanmodel.Ask(t, requests)
	t.Logf("the Lean model took %v", time.Since(asked))
	shapes := make(map[string]int)
	maxPasses := 0
	for i, c := range cases {
		for j, s := range starts {
			var ans struct {
				Wf     bool       `json:"wf"`
				Passes int        `json:"passes"`
				At     [][]string `json:"at"`
			}
			if err := json.Unmarshal(answers[i*len(starts)+j], &ans); err != nil {
				t.Fatal(err)
			}
			if !ans.Wf {
				t.Fatalf("%s: the graph fails Graph.wf, so the theorems say nothing of it\n%s\n%v", c.name, srcs[i], c.blocks)
			}
			maxPasses = max(maxPasses, ans.Passes)
			got := c.goStates(s)
			if s == closed && strings.Contains(fmt.Sprint(got), "dead") {
				shapes["point only a failed begin reaches"]++
			}
			if fmt.Sprint(got) != fmt.Sprint(ans.At) {
				t.Errorf("%s, from %s: solve gives\n%v\nthe Lean model gives\n%v\nfunc:\n%s", c.name, startNames[s], got, ans.At, srcs[i])
			}
		}
		for _, s := range c.shapes {
			shapes[s]++
		}
	}
	t.Logf("compared %d functions, skipped %d, at most %d passes, shapes %v", len(cases), skipped, maxPasses, shapes)
	for _, s := range []string{"loop", "nested loops", "join after an error check", "call that never returns", "two ends or more", "check that another error reaches", "point only a failed begin reaches"} {
		if shapes[s] < leanMinPerShape {
			t.Errorf("only %d functions of shape %q, fewer than %d", shapes[s], s, leanMinPerShape)
		}
	}
}
