//go:build leanmodel

// The differential test of Stored: it builds the real SSA of generated
// functions whose error lives in memory, asks Stored about every load, and
// holds each answer to what the Lean port, proof/Txbypass/Memory/Stored.lean,
// gives for the same blocks. The Lean model proves that answer exact for
// every graph that passes Graph.wf, loops included, so the test also requires
// each graph to pass it.
//
//declscope:namespace region
package region

import (
	"encoding/json"
	"fmt"
	"go/token"
	"math/rand/v2"
	"strings"
	"testing"
	"time"

	"golang.org/x/tools/go/ssa"

	"github.com/mpyw/txbypass/internal/leanmodel"
)

const (
	// storedPackages packages of storedPerPackage functions each are
	// generated.
	storedPackages   = 20
	storedPerPackage = 100
	// storedMinPerShape is how many functions each shape needs. Observed: at
	// least 986, for a load stored in another block.
	storedMinPerShape = 400
)

// storedHeader declares what the generated functions call.
const storedHeader = `package p

type Tx struct{}

type E struct{}

func (E) Error() string { return "" }

func begin() (*Tx, error) { return nil, nil }
func mk() error           { return E{} }
func use(error)           {}
func step()               {}
func cond() bool          { return false }
`

// storedGen writes the body of one function. err and other are named
// results that a deferred literal reads, so they live in memory.
type storedGen struct {
	rng *rand.Rand
	out strings.Builder
	// locals counts the locals declared, for fresh names.
	locals int
}

func (g *storedGen) line(depth int, s string) {
	g.out.WriteString(strings.Repeat("\t", depth+1))
	g.out.WriteString(s)
	g.out.WriteByte('\n')
}

func (g *storedGen) block(depth, loops int) {
	for range 1 + g.rng.IntN(4) {
		g.stmt(depth, loops)
	}
	switch k := g.rng.IntN(14); {
	case k == 0:
		g.line(depth, "return")
	case k == 1:
		g.line(depth, "return err, other")
	case k == 2 && loops > 0:
		g.line(depth, "break")
	case k == 3 && loops > 0:
		g.line(depth, "continue")
	}
}

func (g *storedGen) stmt(depth, loops int) {
	deep := depth < 4
	switch k := g.rng.IntN(16); {
	case k < 3:
		g.line(depth, "_, err = begin()")
	case k < 4:
		g.line(depth, "err = mk()")
	case k < 5:
		g.line(depth, "other = err")
	case k < 6:
		g.line(depth, "err = other")
	case k < 7:
		g.line(depth, "use(err)")
	case k < 8:
		// A local holds a load across blocks, and is stored later.
		g.locals++
		e := fmt.Sprintf("e%d", g.locals)
		g.line(depth, e+" := err")
		if g.rng.IntN(2) == 0 {
			g.line(depth, "err = mk()")
		}
		if deep {
			g.line(depth, "if cond() {")
			g.block(depth+1, loops)
			g.line(depth, "}")
		}
		target := "other"
		if g.rng.IntN(2) == 0 {
			target = "err"
		}
		g.line(depth, target+" = "+e)
	case k < 10 && deep:
		g.line(depth, "if err != nil {")
		g.block(depth+1, loops)
		g.line(depth, "}")
	case k < 12 && deep:
		g.line(depth, "if cond() {")
		g.block(depth+1, loops)
		if g.rng.IntN(2) == 0 {
			g.line(depth, "} else {")
			g.block(depth+1, loops)
		}
		g.line(depth, "}")
	case k < 15 && deep:
		if g.rng.IntN(2) == 0 {
			g.line(depth, "_, err = begin()")
		}
		g.line(depth, "for cond() {")
		if g.rng.IntN(2) == 0 {
			g.line(depth+1, "if err != nil {")
			g.line(depth+2, "step()")
			g.line(depth+1, "}")
		}
		g.block(depth+1, loops+1)
		g.line(depth, "}")
	default:
		g.line(depth, "step()")
	}
}

// storedCase is one generated function, read into the Lean model's terms.
type storedCase struct {
	name    string
	src     string
	blocks  []map[string]any
	acc     []int
	queries []int
	// goAnswers is what Stored gives each query.
	goAnswers []bool
	shapes    []string
}

// storedRead reads fn's stores and loads as the Lean model takes them, and
// asks Stored about each load.
func storedRead(fn *ssa.Function) *storedCase {
	ids := make(map[ssa.Value]int)
	id := func(v ssa.Value) int {
		if n, ok := ids[v]; ok {
			return n
		}
		ids[v] = len(ids)

		return ids[v]
	}
	// The test accepts the error of every begin, as GivesErr accepts more
	// than one value.
	errs := make(map[ssa.Value]bool)
	c := &storedCase{acc: []int{}, queries: []int{}}
	for _, b := range fn.Blocks {
		for _, instr := range b.Instrs {
			if ex, ok := instr.(*ssa.Extract); ok && ex.Index == 1 {
				errs[ex] = true
				c.acc = append(c.acc, id(ex))
			}
		}
	}
	is := func(v ssa.Value) bool { return errs[v] }
	var loads []*ssa.UnOp
	for _, b := range fn.Blocks {
		instrs := []any{}
		for _, instr := range b.Instrs {
			switch instr := instr.(type) {
			case *ssa.Store:
				instrs = append(instrs, []any{"store", id(instr.Addr), id(instr.Val)})
			case *ssa.UnOp:
				if instr.Op == token.MUL {
					instrs = append(instrs, []any{"load", id(instr.X), id(instr)})
					loads = append(loads, instr)

					continue
				}
				instrs = append(instrs, []any{"other"})
			default:
				instrs = append(instrs, []any{"other"})
			}
		}
		c.blocks = append(c.blocks, map[string]any{
			"instrs": instrs, "succs": leanIndices(b.Succs), "preds": leanIndices(b.Preds),
		})
	}
	loop, cross, trueInLoop, falses := false, false, false, false
	headers := make(map[*ssa.BasicBlock]bool)
	for _, b := range fn.Blocks {
		for _, s := range b.Succs {
			if s.Dominates(b) {
				loop = true
				headers[s] = true
			}
		}
		for _, instr := range b.Instrs {
			if st, ok := instr.(*ssa.Store); ok {
				if l, ok := st.Val.(*ssa.UnOp); ok && l.Op == token.MUL && l.Block() != b {
					cross = true
				}
			}
		}
	}
	for _, l := range loads {
		got := Stored(l, is)
		c.queries = append(c.queries, id(l))
		c.goAnswers = append(c.goAnswers, got)
		if !got && l.Block() != fn.Recover {
			falses = true
		}
		for h := range headers {
			if got && h.Dominates(l.Block()) && leanReaches(l.Block(), h) {
				trueInLoop = true
			}
		}
	}
	for _, s := range []struct {
		on   bool
		name string
	}{{loop, "loop"}, {cross, "load stored in another block"}, {trueInLoop, "yes in a loop"}, {falses, "a no outside Recover"}} {
		if s.on {
			c.shapes = append(c.shapes, s.name)
		}
	}

	return c
}

func TestStoredAgreesWithLean(t *testing.T) {
	rng := rand.New(rand.NewPCG(235, 5))
	var cases []*storedCase
	for pi := range storedPackages {
		var src strings.Builder
		src.WriteString(storedHeader)
		bodies := make([]string, storedPerPackage)
		for fi := range storedPerPackage {
			g := &storedGen{rng: rng}
			g.block(0, 0)
			bodies[fi] = g.out.String()
			fmt.Fprintf(&src, "\nfunc f%d() (err, other error) {\n\tdefer func() { _, _ = err, other }()\n%s\treturn\n}\n", fi, bodies[fi])
		}
		p := leanBuild(t, src.String())
		for fi := range storedPerPackage {
			c := storedRead(p.Func(fmt.Sprintf("f%d", fi)))
			c.name = fmt.Sprintf("package %d, f%d", pi, fi)
			c.src = bodies[fi]
			cases = append(cases, c)
		}
	}
	requests := make([]map[string]any, len(cases))
	for i, c := range cases {
		requests[i] = map[string]any{"fn": "stored", "blocks": c.blocks, "acc": c.acc, "queries": c.queries}
	}
	asked := time.Now()
	answers := leanmodel.Ask(t, requests)
	t.Logf("the Lean model took %v", time.Since(asked))
	shapes := make(map[string]int)
	queries := 0
	for i, c := range cases {
		var ans struct {
			Wf     bool   `json:"wf"`
			Stored []bool `json:"stored"`
		}
		if err := json.Unmarshal(answers[i], &ans); err != nil {
			t.Fatal(err)
		}
		if !ans.Wf {
			t.Fatalf("%s: the graph fails Graph.wf, so the theorems say nothing of it\n%s\n%v", c.name, c.src, c.blocks)
		}
		if fmt.Sprint(ans.Stored) != fmt.Sprint(c.goAnswers) {
			t.Errorf("%s: Stored gives %v for the loads %v, the Lean model %v\nfunc:\n%s", c.name, c.goAnswers, c.queries, ans.Stored, c.src)
		}
		queries += len(c.queries)
		for _, s := range c.shapes {
			shapes[s]++
		}
	}
	t.Logf("compared %d functions, %d loads, shapes %v", len(cases), queries, shapes)
	for _, s := range []string{"loop", "load stored in another block", "yes in a loop", "a no outside Recover"} {
		if shapes[s] < storedMinPerShape {
			t.Errorf("only %d functions of shape %q, fewer than %d", shapes[s], s, storedMinPerShape)
		}
	}
}
