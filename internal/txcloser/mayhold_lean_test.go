//go:build leanmodel

// The differential test of within and mayHold: it builds the real SSA of
// generated functions that keep transactions in variables assigned again in
// branches and loops, so that the values used are φ-nodes of begins, or a
// field of one, as pop's tx.TX (#252), and holds within, for each value used
// and each begin, to what the Lean port, proof/Txbypass/Closer/Hold.lean,
// gives. The graphs have no variable in memory, and the begins' handles no
// field, so the test also holds within to the runs: the Lean model proves a
// yes is a run (mayHold_sound), and that seen loses nothing
// (mayHold_complete).
//
//declscope:namespace closer
package txcloser

import (
	"encoding/json"
	"fmt"
	"math/rand/v2"
	"strings"
	"testing"

	"golang.org/x/tools/go/ssa"

	"github.com/mpyw/txbypass/internal/handle"
	"github.com/mpyw/txbypass/internal/leanmodel"
)

const (
	// holdPackages packages of holdPerPackage functions each are generated.
	holdPackages   = 20
	holdPerPackage = 50
	// holdVars is how many variables hold a transaction.
	holdVars = 3
	// holdMinPerShape is how many queries each shape needs.
	holdMinPerShape = 500
)

const holdHeader = `package p

type Tx struct{ TX *Tx }

func (*Tx) Commit() error { return nil }

func begin() *Tx { return nil }
func end(*Tx)    {}
func cond() bool { return false }
`

// holdGen writes the body of one function.
type holdGen struct {
	rng *rand.Rand
	out strings.Builder
}

func (g *holdGen) line(depth int, s string) {
	g.out.WriteString(strings.Repeat("\t", depth+1))
	g.out.WriteString(s)
	g.out.WriteByte('\n')
}

func (g *holdGen) v() string { return fmt.Sprintf("x%d", g.rng.IntN(holdVars)) }

func (g *holdGen) block(depth int) {
	for range 1 + g.rng.IntN(4) {
		switch k := g.rng.IntN(9); {
		case k < 3:
			g.line(depth, g.v()+" = "+g.v())
		case k < 5:
			g.line(depth, g.v()+" = begin()")
		case k < 6 || depth >= 3:
			g.line(depth, "end("+g.v()+")")
		case k < 7:
			g.line(depth, "end("+g.v()+".TX)")
		case k == 7:
			g.line(depth, "if cond() {")
			g.block(depth + 1)
			g.line(depth, "} else {")
			g.block(depth + 1)
			g.line(depth, "}")
		default:
			g.line(depth, "for cond() {")
			g.block(depth + 1)
			g.line(depth, "}")
		}
	}
}

func holdFunc(rng *rand.Rand) string {
	g := &holdGen{rng: rng}
	g.line(0, "x0, x1, x2 := begin(), begin(), begin()")
	g.block(0)
	g.line(0, "end(x0)")
	g.line(0, "end(x1)")
	g.line(0, "end(x2)")
	g.line(0, "end(x0.TX)")

	return g.out.String()
}

// holdCase is one function, read as a graph of the Lean model's values.
type holdCase struct {
	src    string
	ids    map[ssa.Value]int
	nodes  []any
	begins []ssa.Value
	used   []ssa.Value
}

// holdRead numbers the begins' results, each a root, the φ-nodes, with their
// edges, and each x.TX used: the address of the field, and the load of it.
func holdRead(t *testing.T, fn *ssa.Function, src string) *holdCase {
	t.Helper()
	c := &holdCase{src: src, ids: make(map[ssa.Value]int)}
	var phis []*ssa.Phi
	var loads []*ssa.UnOp
	for _, b := range fn.Blocks {
		for _, instr := range b.Instrs {
			switch instr := instr.(type) {
			case *ssa.Phi:
				c.ids[instr] = len(c.ids)
				phis = append(phis, instr)
			case *ssa.Call:
				switch callee := instr.Common().StaticCallee(); callee.Name() {
				case "begin":
					c.ids[instr] = len(c.ids)
					c.begins = append(c.begins, instr)
				case "end":
					arg := instr.Common().Args[0]
					if load, ok := arg.(*ssa.UnOp); ok {
						c.ids[load.X] = len(c.ids)
						c.ids[load] = len(c.ids)
						loads = append(loads, load)
					}
					c.used = append(c.used, arg)
				}
			}
		}
	}
	c.nodes = make([]any, len(c.ids))
	for _, v := range c.begins {
		c.nodes[c.ids[v]] = []any{"root"}
	}
	for _, phi := range phis {
		edges := []int{}
		for _, e := range phi.Edges {
			id, ok := c.ids[e]
			if !ok {
				t.Fatalf("an edge of %v is %v, neither a begin nor a φ-node\n%s", phi, e, src)
			}
			edges = append(edges, id)
		}
		c.nodes[c.ids[phi]] = []any{"phi", edges}
	}
	for _, load := range loads {
		addr := load.X.(*ssa.FieldAddr)
		x, ok := c.ids[addr.X]
		if !ok {
			t.Fatalf("%v selects a field of %v, neither a begin nor a φ-node\n%s", addr, addr.X, src)
		}
		c.nodes[c.ids[addr]] = []any{"field", x, addr.Field}
		c.nodes[c.ids[load]] = []any{"copy", c.ids[addr]}
	}

	return c
}

func TestMayHoldAgreesWithLean(t *testing.T) {
	rng := rand.New(rand.NewPCG(235, 112))
	type query struct {
		c     *holdCase
		v, tx ssa.Value
		got   bool
	}
	var queries []query
	var requests []map[string]any
	shapes := make(map[string]int)
	for range holdPackages {
		var src strings.Builder
		src.WriteString(holdHeader)
		bodies := make([]string, holdPerPackage)
		for fi := range holdPerPackage {
			bodies[fi] = holdFunc(rng)
			fmt.Fprintf(&src, "\nfunc f%d() {\n%s}\n", fi, bodies[fi])
		}
		p, closer := buildCloser(t, src.String())
		for fi := range holdPerPackage {
			c := holdRead(t, p.Func(fmt.Sprintf("f%d", fi)), bodies[fi])
			var qs [][]any
			for _, v := range c.used {
				id, ok := c.ids[v]
				if !ok {
					t.Fatalf("a used value %v is neither a begin nor a φ-node\n%s", v, c.src)
				}
				for _, tx := range c.begins {
					got := closer.within(v, []handle.Path{closer.paths.Of(tx)})
					queries = append(queries, query{c, v, tx, got})
					qs = append(qs, []any{id, []int{c.ids[tx]}})
					holdShapes(shapes, closer, v, tx, got)
				}
			}
			requests = append(requests, map[string]any{"fn": "mayhold", "nodes": c.nodes, "queries": qs})
		}
	}
	answers := leanmodel.Ask(t, requests)
	n := 0
	for _, raw := range answers {
		var ans struct {
			Answers []struct {
				May  bool `json:"may"`
				Runs bool `json:"runs"`
			} `json:"answers"`
		}
		if err := json.Unmarshal(raw, &ans); err != nil {
			t.Fatal(err)
		}
		for _, a := range ans.Answers {
			q := queries[n]
			n++
			if q.got != a.May || q.got != a.Runs {
				t.Errorf("within(%v, %v): Go gives %v, the Lean model %v, the runs %v\n%v\n%s", q.v, q.tx, q.got, a.May, a.Runs, q.c.nodes, q.c.src)
			}
		}
	}
	if n != len(queries) {
		t.Fatalf("the Lean model answered %d of %d queries", n, len(queries))
	}
	t.Logf("compared %d queries, shapes %v", n, shapes)
	for _, s := range []string{"φ-node of two begins", "φ-node of a loop", "yes through an edge", "no", "field of a φ-node", "yes on a field of a φ-node"} {
		if shapes[s] < holdMinPerShape {
			t.Errorf("only %d queries of shape %q, fewer than %d", shapes[s], s, holdMinPerShape)
		}
	}
}

// holdShapes counts the shapes of one query.
func holdShapes(shapes map[string]int, closer *Closer, v, tx ssa.Value, got bool) {
	if !got {
		shapes["no"]++
	}
	if got && !closer.paths.Of(v).Stored(closer.paths.Of(tx)) {
		shapes["yes through an edge"]++
	}
	if load, ok := v.(*ssa.UnOp); ok {
		if _, ok := load.X.(*ssa.FieldAddr).X.(*ssa.Phi); ok {
			shapes["field of a φ-node"]++
			if got {
				shapes["yes on a field of a φ-node"]++
			}
		}
	}
	phi, ok := v.(*ssa.Phi)
	if !ok {
		return
	}
	begins := make(map[ssa.Value]bool)
	for _, e := range phi.Edges {
		if call, ok := e.(*ssa.Call); ok {
			begins[call] = true
		}
	}
	if len(begins) >= 2 {
		shapes["φ-node of two begins"]++
	}
	for _, pred := range phi.Block().Preds {
		if phi.Block().Dominates(pred) {
			shapes["φ-node of a loop"]++

			break
		}
	}
}
