//go:build leanmodel

// The differential test of the body of a range over a function: it builds
// the real SSA of generated loops, and holds InsideBody, endsIteration and
// program.YieldGoesOn to the Lean model, proof/Txbypass/Region/Body.lean,
// for the same blocks. The model proves InsideBody exact against the runs of
// the loop, and yieldEnds exact against the runs after which the function
// goes on.
//
// The way out each return takes is read from the source, not from the jump
// variable that program.yieldReturns reads: the generator calls markReturn,
// markBreak or markGoto right before each way out by return false. So a
// break or a goto that the Go code takes for a return, as in #110 and #123,
// makes YieldGoesOn differ from the model.
//
//declscope:namespace region
package region

import (
	"bytes"
	"encoding/json"
	"fmt"
	"go/constant"
	"math/rand/v2"
	"strings"
	"testing"
	"time"

	"golang.org/x/tools/go/ssa"

	"github.com/mpyw/txbypass/internal/leanmodel"
	"github.com/mpyw/txbypass/internal/program"
)

const (
	// bodyPackages packages of bodyPerPackage functions each are generated.
	bodyPackages   = 20
	bodyPerPackage = 100
	// bodyMinPerShape is how many functions each shape needs. Observed: at
	// least 148, for a labeled break.
	bodyMinPerShape = 100
)

// bodyHeader declares what the generated functions call.
const bodyHeader = `package p

type Tx struct{}

func begin() (*Tx, error) { return nil, nil }
func end(*Tx)            {}
func use(*Tx)            {}
func step()              {}
func cond() bool         { return false }
func markReturn()        {}
func markBreak()         {}
func markGoto()          {}
`

// bodyGen writes one function with a range over a function.
type bodyGen struct {
	rng   *rand.Rand
	out   strings.Builder
	outer bool
	// gotos is whether a goto to the label after the loop was written, and
	// shapes the ways out written.
	gotos  bool
	shapes map[string]bool
}

func (g *bodyGen) line(depth int, s string) {
	g.out.WriteString(strings.Repeat("\t", depth+1))
	g.out.WriteString(s)
	g.out.WriteByte('\n')
}

// block writes statements of the body. inner is how many plain loops inside
// the body hold them.
func (g *bodyGen) block(depth, inner int) {
	for range 1 + g.rng.IntN(3) {
		g.stmt(depth, inner)
	}
	switch k := g.rng.IntN(14); {
	case k == 0:
		g.line(depth, "markReturn()")
		g.line(depth, "return")
		g.shapes["return"] = true
	case k == 1:
		g.line(depth, "markGoto()")
		g.line(depth, "goto done")
		g.gotos = true
		g.shapes["goto"] = true
	case k == 2 && inner == 0:
		g.line(depth, "markBreak()")
		g.line(depth, "break")
		g.shapes["break"] = true
	case k == 3 && inner == 0:
		g.line(depth, "continue")
	case k == 4 && g.outer:
		g.line(depth, "markBreak()")
		g.line(depth, "break outer")
		g.shapes["labeled break"] = true
	case k == 5 && g.outer:
		g.line(depth, "markBreak()")
		g.line(depth, "continue outer")
	case k == 6 && inner > 0:
		g.line(depth, "break")
	}
}

func (g *bodyGen) stmt(depth, inner int) {
	deep := depth < 5
	switch k := g.rng.IntN(10); {
	case k < 3:
		g.line(depth, "end(tx)")
	case k < 5:
		g.line(depth, "use(tx)")
	case k < 8 && deep:
		g.line(depth, "if cond() {")
		g.block(depth+1, inner)
		if g.rng.IntN(2) == 0 {
			g.line(depth, "} else {")
			g.block(depth+1, inner)
		}
		g.line(depth, "}")
	case k < 9 && deep:
		g.line(depth, "for cond() {")
		g.block(depth+1, inner+1)
		g.line(depth, "}")
	default:
		g.line(depth, "step()")
	}
}

// bodyFunc returns one function with a range over a function.
func bodyFunc(rng *rand.Rand, name string) (string, map[string]bool) {
	g := &bodyGen{rng: rng, outer: rng.IntN(3) == 0, shapes: make(map[string]bool)}
	fmt.Fprintf(&g.out, "func %s(seq func(func(int) bool)) {\n", name)
	g.line(0, "tx, err := begin()")
	g.line(0, "_ = err")
	depth := 0
	if g.outer {
		g.out.WriteString("outer:\n")
		g.line(0, "for cond() {")
		depth = 1
	}
	g.line(depth, "for x := range seq {")
	g.line(depth+1, "_ = x")
	g.block(depth+1, 0)
	g.line(depth, "}")
	if g.outer {
		// The label is used even when the body does not leave by it.
		g.line(1, "if cond() {")
		g.line(2, "continue outer")
		g.line(1, "}")
		g.line(0, "}")
	}
	g.line(0, "use(tx)")
	g.line(0, "return")
	if g.gotos {
		// The label has no other way in, so the optimizer fuses it into the
		// block that reads the exit, as in #123.
		g.out.WriteString("done:\n")
		g.line(0, "use(tx)")
		g.line(0, "return")
	}
	g.out.WriteString("}\n")

	return g.out.String(), g.shapes
}

// bodyCase is one body, read into the Lean model's terms.
type bodyCase struct {
	name   string
	src    string
	fn     *ssa.Function
	mc     *ssa.MakeClosure
	ends   map[ssa.Instruction]bool
	blocks []map[string]any
	exits  []string
	shapes map[string]bool
}

// bodyRead reads the yield function made of the body in fn.
func bodyRead(t *testing.T, p *ssa.Package, fn *ssa.Function) *bodyCase {
	t.Helper()
	var body *ssa.Function
	for _, anon := range fn.AnonFuncs {
		if program.Yield(anon) {
			body = anon
		}
	}
	if body == nil {
		t.Fatalf("%s has no yield function", fn.Name())
	}
	made, _ := program.Creation(body)
	c := &bodyCase{fn: body, mc: made.(*ssa.MakeClosure), ends: make(map[ssa.Instruction]bool)}
	marks := map[*ssa.Function]string{p.Func("markReturn"): "ret", p.Func("markBreak"): "jump", p.Func("markGoto"): "jump"}
	markIn := func(b *ssa.BasicBlock) string {
		for _, instr := range b.Instrs {
			if call, ok := instr.(*ssa.Call); ok {
				if m, ok := marks[call.Common().StaticCallee()]; ok {
					return m
				}
			}
		}

		return ""
	}
	for _, b := range body.Blocks {
		instrs := make([]string, 0, len(b.Instrs))
		for _, instr := range b.Instrs {
			name := "other"
			if call, ok := instr.(*ssa.Call); ok && call.Common().StaticCallee() == p.Func("end") {
				name = "ends"
				c.ends[instr] = true
			}
			if _, ok := instr.(*ssa.Panic); ok {
				name = "exit"
			}
			instrs = append(instrs, name)
		}
		// The ways out by the same exit share the block that returns, so its
		// mark is in the block, or the same in each predecessor.
		mark := markIn(b)
		if mark == "" {
			for _, pred := range b.Preds {
				m := markIn(pred)
				if m == "" || mark != "" && m != mark {
					mark = "?"

					break
				}
				mark = m
			}
		}
		exit := "none"
		if ret, ok := b.Instrs[len(b.Instrs)-1].(*ssa.Return); ok {
			k, ok := ret.Results[0].(*ssa.Const)
			switch {
			case !ok:
				t.Fatalf("%s: a return of a value that is not a constant", fn.Name())
			case constant.BoolVal(k.Value):
				exit = "next"
			case mark == "" || mark == "?":
				var dump bytes.Buffer
				ssa.WriteFunction(&dump, body)
				t.Fatalf("%s: a return of false with no one mark before it, in block %d\n%s", fn.Name(), b.Index, dump.String())
			default:
				exit = mark
			}
		}
		c.blocks = append(c.blocks, map[string]any{
			"instrs": instrs, "succs": leanIndices(b.Succs), "preds": leanIndices(b.Preds), "failed": nil,
		})
		c.exits = append(c.exits, exit)
	}

	return c
}

// region returns a region with no begin in the body, and the ends of the
// case.
func (c *bodyCase) region() *Region {
	ends := make(map[ssa.Instruction]bool)
	for _, b := range c.fn.Blocks {
		for _, instr := range b.Instrs {
			ends[instr] = c.ends[instr]
		}
	}

	return &Region{
		ends: ends, entry: make(map[*ssa.BasicBlock]state), at: make(map[ssa.Instruction]status),
		bodies: make(map[*ssa.Function]bool),
	}
}

// goAnswers runs InsideBody, endsIteration and YieldGoesOn on the case.
func (c *bodyCase) goAnswers() (states [][]string, endsIteration bool, goesOn []bool) {
	r := c.region()
	names := map[bool]string{true: "open", false: "closed"}
	for _, b := range c.fn.Blocks {
		row := []string{}
		for _, instr := range b.Instrs {
			in := r.InsideBody(c.fn, instr)
			name := names[in]
			if !in && r.at[instr] == dead {
				name = "dead"
			}
			row = append(row, name)
		}
		states = append(states, row)
		goesOn = append(goesOn, program.YieldGoesOn(c.mc, b))
	}
	r = c.region()
	r.solve(c.fn, open)

	return states, r.endsIteration(c.fn), goesOn
}

func TestBodyAgreesWithLean(t *testing.T) {
	rng := rand.New(rand.NewPCG(235, 6))
	var cases []*bodyCase
	for pi := range bodyPackages {
		var src strings.Builder
		src.WriteString(bodyHeader)
		srcs := make([]string, bodyPerPackage)
		shapes := make([]map[string]bool, bodyPerPackage)
		for fi := range bodyPerPackage {
			srcs[fi], shapes[fi] = bodyFunc(rng, fmt.Sprintf("f%d", fi))
			src.WriteString("\n" + srcs[fi])
		}
		p := leanBuild(t, src.String())
		for fi := range bodyPerPackage {
			c := bodyRead(t, p, p.Func(fmt.Sprintf("f%d", fi)))
			c.name = fmt.Sprintf("package %d, f%d", pi, fi)
			c.src = srcs[fi]
			c.shapes = shapes[fi]
			cases = append(cases, c)
		}
	}
	requests := make([]map[string]any, len(cases))
	for i, c := range cases {
		requests[i] = map[string]any{"fn": "body", "blocks": c.blocks, "exits": c.exits}
	}
	asked := time.Now()
	answers := leanmodel.Ask(t, requests)
	t.Logf("the Lean model took %v", time.Since(asked))
	shapes := make(map[string]int)
	for i, c := range cases {
		var ans struct {
			Wf            bool       `json:"wf"`
			EndsIteration bool       `json:"endsIteration"`
			At            [][]string `json:"at"`
			GoesOn        []bool     `json:"goesOn"`
		}
		if err := json.Unmarshal(answers[i], &ans); err != nil {
			t.Fatal(err)
		}
		if !ans.Wf {
			t.Fatalf("%s: the body fails Body.wf, so the theorems say nothing of it\n%s\n%v %v", c.name, c.src, c.blocks, c.exits)
		}
		states, endsIteration, goesOn := c.goAnswers()
		if fmt.Sprint(states) != fmt.Sprint(ans.At) {
			t.Errorf("%s: InsideBody gives\n%v\nthe Lean model gives\n%v\nfunc:\n%s", c.name, states, ans.At, c.src)
		}
		if endsIteration != ans.EndsIteration {
			t.Errorf("%s: endsIteration is %v, the Lean model's %v\nfunc:\n%s", c.name, endsIteration, ans.EndsIteration, c.src)
		}
		if fmt.Sprint(goesOn) != fmt.Sprint(ans.GoesOn) {
			t.Errorf("%s: YieldGoesOn gives %v, the Lean model %v, for the exits %v\nfunc:\n%s", c.name, goesOn, ans.GoesOn, c.exits, c.src)
		}
		if ans.EndsIteration {
			shapes["an end that goes on to the next iteration"]++
		}
		returnsOnly := false
		for b, blk := range c.blocks {
			for _, in := range blk["instrs"].([]string) {
				if in == "ends" && !ans.GoesOn[b] {
					returnsOnly = true
				}
			}
		}
		if returnsOnly {
			shapes["an end on paths that only return"]++
		}
		for s := range c.shapes {
			shapes[s]++
		}
	}
	t.Logf("compared %d bodies, shapes %v", len(cases), shapes)
	for _, s := range []string{
		"an end that goes on to the next iteration", "an end on paths that only return",
		"return", "break", "goto", "labeled break",
	} {
		if shapes[s] < bodyMinPerShape {
			t.Errorf("only %d bodies of shape %q, fewer than %d", shapes[s], s, bodyMinPerShape)
		}
	}
}
