//go:build leanmodel

// The differential test of rootEnds and solve: it builds the real SSA of
// generated helpers that give the transaction to each other, asks Closer
// about their keys in a random order, and holds each answer, order, settled
// and the number of reads to what the Lean port,
// proof/Txbypass/Closer/Solve.lean, gives for the same keys. The Lean model proves its answers are the runs, for every
// order of questions, on every program that passes Prog.wf, so the test also
// requires each program to pass it.
//
//declscope:namespace closer
package txcloser

import (
	"encoding/json"
	"fmt"
	"go/token"
	"go/types"
	"math/rand/v2"
	"slices"
	"strings"
	"testing"
	"time"

	"golang.org/x/tools/go/ssa"

	"github.com/mpyw/txbypass/internal/leanmodel"
)

const (
	// leanPackages packages of leanHelpers helpers each are generated.
	leanPackages = 2000
	leanHelpers  = 6
	// leanMinPerShape is how many packages each shape needs.
	leanMinPerShape = 500
)

// leanHeader declares the transaction and what the helpers call.
const leanHeader = `package p

type Tx struct{}

func (*Tx) Commit() error { return nil }

func run(f func()) { f() }
func cond() bool    { return false }
`

// leanGen writes the helpers of one package.
type leanGen struct {
	rng *rand.Rand
	out strings.Builder
	// commit is the chance, in 100, that a statement commits.
	commit int
}

func (g *leanGen) line(depth int, s string) {
	g.out.WriteString(strings.Repeat("\t", depth+1))
	g.out.WriteString(s)
	g.out.WriteByte('\n')
}

// arg is a, b or nil.
func (g *leanGen) arg() string {
	return []string{"a", "b", "nil"}[g.rng.IntN(3)]
}

func (g *leanGen) call() string {
	return fmt.Sprintf("h%d(%s, %s)", g.rng.IntN(leanHelpers), g.arg(), g.arg())
}

// block writes a list of statements. depth is how deep it is, in blocks and
// literals.
func (g *leanGen) block(depth int) {
	for range 1 + g.rng.IntN(4) {
		g.stmt(depth)
	}
}

func (g *leanGen) stmt(depth int) {
	deep := depth < 3
	if g.rng.IntN(100) < g.commit {
		g.line(depth, []string{"a", "b"}[g.rng.IntN(2)]+".Commit()")

		return
	}
	switch k := g.rng.IntN(14); {
	case k < 6 || !deep:
		g.line(depth, g.call())
	case k == 6:
		g.line(depth, "defer "+g.call())
	case k == 7:
		g.line(depth, "go "+g.call())
	case k == 8:
		g.line(depth, "func() {")
		g.block(depth + 1)
		g.line(depth, "}()")
	case k == 9:
		g.line(depth, "defer func() {")
		g.block(depth + 1)
		g.line(depth, "}()")
	case k == 10:
		g.line(depth, "run(func() {")
		g.block(depth + 1)
		g.line(depth, "})")
	case k == 11:
		g.line(depth, "if cond() {")
		g.block(depth + 1)
		g.line(depth, "}")
	default:
		g.line(depth, "for cond() {")
		g.block(depth + 1)
		g.line(depth, "}")
	}
}

// leanSource is a package of helpers h0 to h5, each given two transactions.
func leanSource(rng *rand.Rand) string {
	g := &leanGen{rng: rng, commit: []int{0, 2, 6}[rng.IntN(3)]}
	g.out.WriteString(leanHeader)
	for i := range leanHelpers {
		fmt.Fprintf(&g.out, "\nfunc h%d(a, b *Tx) {\n", i)
		g.block(0)
		g.out.WriteString("}\n")
	}

	return g.out.String()
}

// leanCase is one package, read into the Lean model's terms.
type leanCase struct {
	src    string
	closer *Closer
	keys   []closerKey
	ids    map[closerKey]int
	bodies [][]any
	// shapes are the shapes of the items, as the test needs a floor of.
	shapes map[string]bool
}

// leanRead numbers the keys of every function of p: each parameter and free
// variable that is a transaction. Then it reads each key's items as
// rootEndsRead reads them, with the transaction the root itself, as it is in
// these helpers.
func leanRead(p *ssa.Package, src string) *leanCase {
	c := &leanCase{src: src, ids: make(map[closerKey]int), shapes: make(map[string]bool)}
	var fns []*ssa.Function
	var add func(fn *ssa.Function)
	add = func(fn *ssa.Function) {
		fns = append(fns, fn)
		for _, anon := range fn.AnonFuncs {
			add(anon)
		}
	}
	var names []string
	for name, m := range p.Members {
		if _, ok := m.(*ssa.Function); ok {
			names = append(names, name)
		}
	}
	slices.Sort(names)
	for _, name := range names {
		add(p.Func(name))
	}
	tx := p.Pkg.Scope().Lookup("Tx").Type()
	commit := p.Prog.FuncValue(p.Pkg.Scope().Lookup("Tx").(*types.TypeName).Type().(*types.Named).Method(0))
	add(commit)
	for _, fn := range fns {
		var roots []ssa.Value
		for _, v := range fn.Params {
			roots = append(roots, v)
		}
		for _, v := range fn.FreeVars {
			roots = append(roots, v)
		}
		for _, v := range roots {
			if t := v.Type(); types.Identical(t, types.NewPointer(tx)) || types.Identical(t, types.NewPointer(types.NewPointer(tx))) {
				k := closerKey{fn, v}
				c.ids[k] = len(c.keys)
				c.keys = append(c.keys, k)
			}
		}
	}
	for _, k := range c.keys {
		c.bodies = append(c.bodies, c.items(k))
	}

	return c
}

func (c *leanCase) items(k closerKey) []any {
	out := []any{}
	for _, b := range k.fn.Blocks {
		for _, instr := range b.Instrs {
			switch instr := instr.(type) {
			case ssa.CallInstruction:
				out = append(out, c.callItem(instr, k.root))
			case *ssa.MakeClosure:
				if item, ok := c.closureItem(instr, k.root); ok {
					out = append(out, item)
				}
			}
		}
	}

	return out
}

// callItem is a call: whether it commits the root, and the keys it gives the
// root to, its arguments, then the variables of a literal it calls.
func (c *leanCase) callItem(instr ssa.CallInstruction, root ssa.Value) []any {
	common := instr.Common()
	callee := common.StaticCallee()
	direct := callee != nil && callee.Signature.Recv() != nil && callee.Name() == "Commit" && leanSame(common.Args[0], root)
	keys := []int{}
	if callee != nil {
		for i, arg := range common.Args {
			if leanSame(arg, root) {
				keys = append(keys, c.ids[closerKey{callee, callee.Params[i]}])
			}
		}
		if mc, ok := common.Value.(*ssa.MakeClosure); ok {
			fn := mc.Fn.(*ssa.Function)
			for i, bound := range mc.Bindings {
				if leanSame(bound, root) {
					keys = append(keys, c.ids[closerKey{fn, fn.FreeVars[i]}])
				}
			}
		}
	}
	switch {
	case direct:
		c.shapes["commit"] = true
	case len(keys) > 0:
		if _, ok := instr.(*ssa.Defer); ok {
			c.shapes["defer"] = true
		}
	}

	return []any{"call", direct, keys}
}

// closureItem is a literal made here, when something uses it: the keys of
// its variables bound to the root, and whether it is given to something
// other than a call of it.
func (c *leanCase) closureItem(mc *ssa.MakeClosure, root ssa.Value) ([]any, bool) {
	used, away := false, false
	for _, ref := range *mc.Referrers() {
		if _, ok := ref.(*ssa.DebugRef); ok {
			continue
		}
		used = true
		if call, ok := ref.(ssa.CallInstruction); !ok || call.Common().Value != mc {
			away = true
		}
	}
	if !used {
		return nil, false
	}
	fn := mc.Fn.(*ssa.Function)
	keys := []int{}
	for i, bound := range mc.Bindings {
		if leanSame(bound, root) {
			keys = append(keys, c.ids[closerKey{fn, fn.FreeVars[i]}])
		}
	}
	if len(keys) > 0 {
		if away {
			c.shapes["literal given away"] = true
		} else {
			c.shapes["literal called"] = true
		}
	}

	return []any{"closure", keys, away}, true
}

// leanSame reports whether v is the transaction root holds. A literal
// captures a parameter by its address: the builder stores the parameter in a
// variable, and the function and the literal load it. So v is the root when
// both read the same parameter or free variable, through loads and the
// variable a parameter is stored in.
func leanSame(v, root ssa.Value) bool {
	return leanVar(v) == leanVar(root)
}

// leanVar is the parameter or free variable v reads.
func leanVar(v ssa.Value) ssa.Value {
	for {
		switch x := v.(type) {
		case *ssa.UnOp:
			if x.Op != token.MUL {
				return v
			}
			v = x.X
		case *ssa.Alloc:
			for _, ref := range *x.Referrers() {
				if st, ok := ref.(*ssa.Store); ok && st.Addr == x {
					return leanVar(st.Val)
				}
			}
			return v
		default:
			return v
		}
	}
}

// leanStep is what the Lean model gives for one question.
type leanStep struct {
	Answer  bool  `json:"answer"`
	Order   []int `json:"order"`
	Settled int   `json:"settled"`
	Passes  int   `json:"passes"`
	Reads   int   `json:"reads"`
}

func TestRootEndsAgreesWithLean(t *testing.T) {
	rng := rand.New(rand.NewPCG(235, 6))
	var cases []*leanCase
	var questions [][]int
	var requests []map[string]any
	for range leanPackages {
		src := leanSource(rng)
		p, closer := buildCloser(t, src)
		c := leanRead(p, src)
		c.closer = closer
		qs := rng.Perm(len(c.keys))
		qs = qs[:1+rng.IntN(len(qs))]
		cases = append(cases, c)
		questions = append(questions, qs)
		requests = append(requests, map[string]any{"fn": "closer", "bodies": c.bodies, "questions": qs})
	}
	asked := time.Now()
	answers := leanmodel.Ask(t, requests)
	t.Logf("the Lean model took %v", time.Since(asked))
	shapes := make(map[string]int)
	maxPasses, compared := 0, 0
	for i, c := range cases {
		var ans struct {
			Wf    bool       `json:"wf"`
			Steps []leanStep `json:"steps"`
		}
		if err := json.Unmarshal(answers[i], &ans); err != nil {
			t.Fatal(err)
		}
		if !ans.Wf {
			t.Fatalf("package %d: the program fails Prog.wf, so the theorems say nothing of it\n%s\n%v", i, c.src, c.bodies)
		}
		closer, fresh := c.closer, c
		for j, q := range questions[i] {
			k := fresh.keys[q]
			got := closer.rootEnds(k.fn, k.root)
			order := make([]int, len(closer.order))
			for n, key := range closer.order {
				id, ok := fresh.ids[key]
				if !ok {
					t.Fatalf("package %d: rootEnds asked about a key the test did not number: %v of %v", i, key.root, key.fn)
				}
				order[n] = id
			}
			want := ans.Steps[j]
			if got != want.Answer || !slices.Equal(order, want.Order) || closer.settled != want.Settled {
				t.Errorf("package %d, question %d (key %d): Go gives %v, order %v, settled %d; the Lean model gives %v, order %v, settled %d\nquestions %v\nbodies %v\n%s",
					i, j, q, got, order, closer.settled, want.Answer, want.Order, want.Settled, questions[i], c.bodies, c.src)

				break
			}
			// Prog.asks_reads bounds the model's reads, so equal counts
			// carry the bound over to Go.
			if closer.reads != want.Reads {
				t.Errorf("package %d, question %d (key %d): Go has read functions %d times, and the Lean model %d times\nquestions %v\nbodies %v\n%s",
					i, j, q, closer.reads, want.Reads, questions[i], c.bodies, c.src)

				break
			}
			compared++
			maxPasses = max(maxPasses, want.Passes)
		}
		for s := range c.shapes {
			shapes[s]++
		}
		passes := 0
		added := 0
		trueAnswers := false
		for j, st := range ans.Steps {
			passes = max(passes, st.Passes)
			before := 0
			if j > 0 {
				before = len(ans.Steps[j-1].Order)
			}
			added = max(added, len(st.Order)-before)
			trueAnswers = trueAnswers || st.Answer
		}
		if passes >= 3 {
			shapes["three passes or more"]++
		}
		if added >= 4 {
			shapes["four keys added by one fixpoint"]++
		}
		if trueAnswers && len(ans.Steps) > 1 {
			shapes["a yes among several questions"]++
		}
	}
	t.Logf("compared %d answers in %d packages, at most %d passes, shapes %v", compared, len(cases), maxPasses, shapes)
	for _, s := range []string{"commit", "defer", "literal given away", "literal called", "three passes or more", "four keys added by one fixpoint", "a yes among several questions"} {
		if shapes[s] < leanMinPerShape {
			t.Errorf("only %d packages of shape %q, fewer than %d", shapes[s], s, leanMinPerShape)
		}
	}
}
