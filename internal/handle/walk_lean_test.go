//go:build leanmodel

//declscope:namespace handle
package handle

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

	"golang.org/x/tools/go/ssa"
	"golang.org/x/tools/go/ssa/ssautil"

	"github.com/mpyw/txbypass/internal/leanmodel"
)

// The differential test of Of against its Lean model, the walk with its
// memory in proof/Txbypass/Handle/Walk.lean, which txbypassmodel runs as
// the function "walk" (see internal/leanmodel).
//
// A graph of the model is laid onto the values of one function built from
// walkLeanSource: a parameter for a root, a conversion for a copy, a field
// selection for a field, a variable that a literal captures, with one store,
// for a variable, and a φ-node for a φ-node. Each takes its operands from
// the graph: the test sets ChangeType.X, Field.X, Store.Val and Phi.Edges.
// Of reads only those, and the types of the values it selects fields from,
// which every value the test sets keeps. The SSA form does not have to come
// from a program, so the test reaches shapes no fixture builds.

// walkLeanSource has ten values of each kind, all of type *T or T.
const walkLeanSource = `package p

type T struct{ a, b *T }

type U *T

func sink(...any) {}

func g() T { return T{} }

func f(r0, r1, r2, r3, r4, r5, r6, r7, r8, r9 *T, c bool) {
	sink(U(r0), U(r1), U(r2), U(r3), U(r4), U(r5), U(r6), U(r7), U(r8), U(r9))
	sink(g().a, g().a, g().a, g().a, g().a, g().a, g().a, g().a, g().a, g().a)
	var x0, x1, x2, x3, x4, x5, x6, x7, x8, x9 *T
	sink(func() { sink(x0, x1, x2, x3, x4, x5, x6, x7, x8, x9) })
	x0, x1, x2, x3, x4, x5, x6, x7, x8, x9 = r0, r1, r2, r3, r4, r5, r6, r7, r8, r9
	p0, p1, p2, p3, p4, p5, p6, p7, p8, p9 := r0, r1, r2, r3, r4, r5, r6, r7, r8, r9
	for c {
		p0, p1, p2, p3, p4, p5, p6, p7, p8, p9 = p1, p2, p3, p4, p5, p6, p7, p8, p9, p0
	}
	sink(p0, p1, p2, p3, p4, p5, p6, p7, p8, p9)
}
`

// walkLeanMax is the most values of one kind a graph has.
const walkLeanMax = 10

// walkLeanPools holds the values of each kind that a graph is laid onto.
type walkLeanPools struct {
	roots  []ssa.Value
	copies []*ssa.ChangeType
	fields []*ssa.Field
	vars   []*ssa.Alloc
	stores map[*ssa.Alloc]*ssa.Store
	phis   []*ssa.Phi
	// struct is T, whose fields a and b are the model's fields 0 and 1.
	strct *types.Struct
}

func walkLeanBuild(t *testing.T) *walkLeanPools {
	t.Helper()
	fset := token.NewFileSet()
	file, err := parser.ParseFile(fset, "p.go", walkLeanSource, 0)
	if err != nil {
		t.Fatal(err)
	}
	pkg, _, err := ssautil.BuildPackage(&types.Config{Importer: importer.Default()}, fset,
		types.NewPackage("p", "p"), []*ast.File{file}, ssa.SanityCheckFunctions)
	if err != nil {
		t.Fatal(err)
	}
	f := pkg.Func("f")
	ps := &walkLeanPools{stores: make(map[*ssa.Alloc]*ssa.Store)}
	for _, p := range f.Params[:walkLeanMax] {
		ps.roots = append(ps.roots, p)
	}
	for _, b := range f.Blocks {
		for _, in := range b.Instrs {
			switch in := in.(type) {
			case *ssa.ChangeType:
				ps.copies = append(ps.copies, in)
			case *ssa.Field:
				ps.fields = append(ps.fields, in)
			case *ssa.Alloc:
				// The arrays of the calls of sink are allocated too.
				if strings.HasPrefix(in.Comment, "x") {
					ps.vars = append(ps.vars, in)
				}
			case *ssa.Store:
				if a, ok := in.Addr.(*ssa.Alloc); ok {
					ps.stores[a] = in
				}
			case *ssa.Phi:
				ps.phis = append(ps.phis, in)
			}
		}
	}
	for name, n := range map[string]int{"copies": len(ps.copies), "fields": len(ps.fields), "vars": len(ps.vars), "stores": len(ps.stores), "phis": len(ps.phis)} {
		if n != walkLeanMax {
			t.Fatalf("the function has %d %s, not %d", n, name, walkLeanMax)
		}
	}
	ps.strct = pkg.Func("g").Signature.Results().At(0).Type().Underlying().(*types.Struct)
	return ps
}

// walkLeanNode is a value of the model: "root", "copy", "field", "var" or
// "phi", with its operands.
type walkLeanNode struct {
	kind  string
	x     int
	field int
	edges []int
}

func (n walkLeanNode) MarshalJSON() ([]byte, error) {
	switch n.kind {
	case "root":
		return json.Marshal([]any{n.kind})
	case "field":
		return json.Marshal([]any{n.kind, n.x, n.field})
	case "phi":
		return json.Marshal([]any{n.kind, n.edges})
	default:
		return json.Marshal([]any{n.kind, n.x})
	}
}

// walkLeanGraph is a graph that passes Graph.before and Graph.inRange: a
// copy or a field reads a value before it. A field never reads a variable,
// which the SSA form loads first.
func walkLeanGraph(r *rand.Rand) []walkLeanNode {
	n := 1 + r.IntN(walkLeanMax)
	g := make([]walkLeanNode, n)
	count := map[string]int{}
	for v := range g {
		for {
			var node walkLeanNode
			switch k := r.IntN(10); {
			case k < 2 || v == 0:
				node = walkLeanNode{kind: "root"}
			case k < 4:
				node = walkLeanNode{kind: "copy", x: r.IntN(v)}
			case k < 5:
				node = walkLeanNode{kind: "field", x: r.IntN(v), field: r.IntN(2)}
				if g[node.x].kind == "var" {
					continue
				}
			case k < 6:
				node = walkLeanNode{kind: "var", x: r.IntN(n)}
			default:
				node = walkLeanNode{kind: "phi", edges: make([]int, 1+r.IntN(3))}
				for i := range node.edges {
					node.edges[i] = r.IntN(n)
				}
			}
			if count[node.kind] == walkLeanMax {
				continue
			}
			count[node.kind]++
			g[v] = node
			break
		}
	}
	return g
}

// walkLeanLay sets the operands of the pools' values to the graph's, and
// returns the value that stands for each node.
func (ps *walkLeanPools) walkLeanLay(g []walkLeanNode) []ssa.Value {
	vals := make([]ssa.Value, len(g))
	next := map[string]int{}
	for v, node := range g {
		i := next[node.kind]
		next[node.kind]++
		switch node.kind {
		case "root":
			vals[v] = ps.roots[i]
		case "copy":
			vals[v] = ps.copies[i]
		case "field":
			vals[v] = ps.fields[i]
		case "var":
			vals[v] = ps.vars[i]
		case "phi":
			vals[v] = ps.phis[i]
		}
	}
	for v, node := range g {
		switch val := vals[v].(type) {
		case *ssa.ChangeType:
			val.X = vals[node.x]
		case *ssa.Field:
			val.X, val.Field = vals[node.x], node.field
		case *ssa.Alloc:
			ps.stores[val].Val = vals[node.x]
		case *ssa.Phi:
			val.Edges = val.Edges[:0]
			for _, e := range node.edges {
				val.Edges = append(val.Edges, vals[e])
			}
		}
	}
	return vals
}

// walkLeanAnswer is what the model answers for one graph. A handle is a
// root and its fields.
type walkLeanAnswer struct {
	Walk  [][2]json.RawMessage `json:"walk"`
	Rule  [][2]json.RawMessage `json:"rule"`
	Exact bool                 `json:"exact"`
}

func walkLeanAsk(t *testing.T, graphs [][]walkLeanNode) []walkLeanAnswer {
	t.Helper()
	requests := make([]map[string]any, len(graphs))
	for i, g := range graphs {
		requests[i] = map[string]any{"fn": "walk", "nodes": g}
	}
	answers := make([]walkLeanAnswer, len(graphs))
	for i, raw := range leanmodel.Ask(t, requests) {
		if err := json.Unmarshal(raw, &answers[i]); err != nil {
			t.Fatal(err)
		}
	}
	return answers
}

// walkLeanPath spells a handle as the model does: the index of its root, and
// the index of each field in T.
func (ps *walkLeanPools) walkLeanPath(vals []ssa.Value, p Path) string {
	if p.unknown {
		return "unknown"
	}
	fields := make([]int, len(p.fields))
	for i, f := range p.fields {
		fields[i] = -1
		for j := range ps.strct.NumFields() {
			if ps.strct.Field(j) == f {
				fields[i] = j
			}
		}
	}
	return fmt.Sprintf("[%d,%s]", slices.Index(vals, p.base), walkLeanInts(fields))
}

func walkLeanInts(xs []int) string {
	b, _ := json.Marshal(xs)
	if string(b) == "null" {
		return "[]"
	}
	return string(b)
}

// walkLeanModelPath spells a handle of the model as walkLeanPath does, and
// returns its root.
func walkLeanModelPath(p [2]json.RawMessage) (string, int) {
	var base int
	var fields []int
	_ = json.Unmarshal(p[0], &base)
	_ = json.Unmarshal(p[1], &fields)
	return fmt.Sprintf("[%d,%s]", base, walkLeanInts(fields)), base
}

// walkLeanDeep is leanDeep of proof/Txbypass/Handle/WalkCounter.lean, where
// Of gives φ-node 5 the handle of φ-node 1, and the rule its own.
var walkLeanDeep = []walkLeanNode{
	{kind: "root"},
	{kind: "phi", edges: []int{2, 4, 2}},
	{kind: "field", x: 0, field: 0},
	{kind: "phi", edges: []int{5, 4}},
	{kind: "phi", edges: []int{1, 0, 3}},
	{kind: "phi", edges: []int{1, 3}},
}

// walkLeanGraphs is how many graphs the test generates. Each has at most
// walkLeanMax values of a kind.
const walkLeanGraphs = 200000

// walkLeanRuleCeiling is how many values of the exact graphs may get from Of
// a handle other than the rule's, Graph.of. Each is a φ-node that both
// answer, so neither is a handle: the walk reuses an answer that leans on a
// φ-node at its depth, though it also read a φ-node deeper on the way that
// is no longer there (issue #241). Lower it when the count falls.
const walkLeanRuleCeiling = 5

// TestWalkAgreesWithLean holds Of to the walk of the Lean model, with its
// memory, on every generated graph, and to the rule of the model on the
// graphs that pass Graph.exact, but for a counted few φ-nodes.
func TestWalkAgreesWithLean(t *testing.T) {
	ps := walkLeanBuild(t)
	r := rand.New(rand.NewPCG(235, 3))
	graphs := [][]walkLeanNode{walkLeanDeep}
	for range walkLeanGraphs {
		graphs = append(graphs, walkLeanGraph(r))
	}
	answers := walkLeanAsk(t, graphs)
	failed, exact, offRule := 0, 0, 0
	for i, g := range graphs {
		vals := ps.walkLeanLay(g)
		paths := NewPaths("", libraryTypes{})
		if answers[i].Exact {
			exact++
		}
		for v := range g {
			p := paths.Of(vals[v])
			got := ps.walkLeanPath(vals, p)
			want, _ := walkLeanModelPath(answers[i].Walk[v])
			if got != want {
				failed++
				if failed <= 5 {
					t.Errorf("graph %s, value %d: Of gives %s, the Lean walk %s", walkLeanJSON(g), v, got, want)
				}
			}
			rule, ruleBase := walkLeanModelPath(answers[i].Rule[v])
			if answers[i].Exact && got != rule {
				offRule++
				_, gotPhi := p.base.(*ssa.Phi)
				if !gotPhi || len(p.fields) > 0 || g[ruleBase].kind != "phi" {
					t.Errorf("graph %s, value %d: Of gives %s, the rule %s, and one of them is a handle", walkLeanJSON(g), v, got, rule)
				}
			}
		}
	}
	if failed > 0 {
		t.Errorf("Of and the Lean walk differ on %d values", failed)
	}
	t.Logf("%d graphs, %d of them exact; Of differs from the rule on %d values of the exact ones", len(graphs), exact, offRule)
	if offRule > walkLeanRuleCeiling {
		t.Errorf("Of differs from the rule on %d values of the exact graphs, more than the ceiling of %d", offRule, walkLeanRuleCeiling)
	}
	if exact < len(graphs)/10 {
		t.Errorf("only %d of %d graphs are exact", exact, len(graphs))
	}
}

func walkLeanJSON(g []walkLeanNode) string {
	b, _ := json.Marshal(g)
	return string(b)
}
