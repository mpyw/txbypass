//go:build leanmodel

// The whole-analyzer differential test. It generates packages of functions
// that begin a transaction on database/sql, runs the analyzer on them, and
// holds every report, and every use it does not report, to the Lean model.
//
// The model is composed in this test, from the per-component models of
// proof/Main.lean. While it writes a function, the generator lays it out as
// the model takes it: the blocks of the function for "region" and "stored",
// the blocks of a range-over-func body for "body", the values of h and g for
// "walk", and the helpers for "closer". The layout is read from the source the
// generator writes, not from the SSA, so the test does not share the
// analyzer's reading of it. A use of a handle is reported exactly when the
// rule of "walk" gives it the handle the begin was called on, and the
// transaction is open there: "region" says so, with the ends that "closer"
// and "body" find and the failed edges of the error checks that "stored"
// finds. A use in a range-over-func body needs both "body" and "region" to
// say so, at the use and where the body is made.
//
// Composing the model in Lean for whole programs would restate the
// analyzer's syntax walk in Lean. The per-component models are each proved
// exact against runs, so the composition here is the part only this test
// checks.
//
//declscope:namespace diff
package txbypass_test

import (
	"encoding/json"
	"fmt"
	"math/rand/v2"
	"os"
	"path/filepath"
	"strings"
	"testing"
	"time"

	"golang.org/x/tools/go/analysis"
	"golang.org/x/tools/go/analysis/checker"
	"golang.org/x/tools/go/packages"

	"github.com/mpyw/txbypass"
	"github.com/mpyw/txbypass/internal/leanmodel"
)

const (
	// diffPackages packages of diffPerPackage functions each are generated.
	diffPackages   = 12
	diffPerPackage = 150
	// diffMinPerShape is how many functions each shape needs, each with a
	// use compared. Observed: at least 151, for a break out of a
	// range-over-func body.
	diffMinPerShape = 100
	// diffMaxBlocks is how many blocks a function may have before it stops
	// branching.
	diffMaxBlocks = 40
)

// diffShapes are the shapes roadmap #235 asks for.
//
//declscope:shared // the oracle requires a floor of each
var diffShapes = []string{
	"nested loops",
	"conditional rebinds",
	"begin in a loop",
	"error check on a join",
	"named error read by a defer",
	"range body: return",
	"range body: break",
	"range body: goto",
	"ring of helpers",
}

//declscope:shared // the oracle runs the packages written with it
const diffHeader = `package %s

import "database/sql"

func cond() bool  { return false }
func fail() error { return nil }
`

// The values of "walk": the two parameters are its roots.
const (
	diffDB = iota
	diffOther
)

// diffBlock is a block as "region", "stored" and "body" take it.
type diffBlock struct {
	instrs []diffInstr
	mem    [][]any
	succs  []int
	preds  []int
	// check is the load of err that the block ends in a check of, and op
	// the comparison. "stored" says whether it is the begin's error.
	check *diffCheck
	// exit is the way out of a block of a body, as "body" names it.
	exit string
}

// diffInstr is an instruction of "region". A helper call ends when "closer"
// says its key does, and the call of a range's iterator when "body" says its
// body ends and goes on.
type diffInstr struct {
	kind string // begin, ends, exit, other, helper, range
	key  int
}

type diffCheck struct {
	query int
	op    string
}

type diffGraph struct {
	blocks []*diffBlock
}

func (g *diffGraph) add() int {
	g.blocks = append(g.blocks, &diffBlock{})

	return len(g.blocks) - 1
}

// diffSite is an expression that is the value of a handle: the receiver of
// a call, or the value of a rebind.
type diffSite struct {
	//declscope:shared // the oracle wraps the expression there
	line, col int
	// inBody is whether the site is in the range-over-func body, and at its
	// block and instruction there or in the function.
	inBody    bool
	block, at int
	node      int
	// deferred is whether the site is in a deferred call, which runs when
	// the function returns. Such a use is never reported.
	//
	//declscope:shared // the oracle does not run it
	deferred bool
}

// diffFunc is one generated function, laid out for the model.
type diffFunc struct {
	name string
	//declscope:shared // the oracle runs it
	src     string
	outer   diffGraph
	body    *diffGraph
	anchor  [2]int
	nodes   []*diffNode
	helpers [][][]any
	queries []int
	//declscope:shared // the oracle runs them
	sites []diffSite
	//declscope:shared // the oracle requires a floor of each
	shapes map[string]bool
}

type diffNode struct {
	root  bool
	edges []int
}

func (n *diffNode) MarshalJSON() ([]byte, error) {
	if n.root {
		return json.Marshal([]any{"root"})
	}

	return json.Marshal([]any{"phi", n.edges})
}

// diffLoop is a plain loop the generator is in: its header, the φ-nodes of
// h and g there, and where break goes.
type diffLoop struct {
	header, after int
	phis          [2]int
}

// diffGen writes one function and lays it out as it goes.
type diffGen struct {
	rng  *rand.Rand
	out  strings.Builder
	line int
	f    *diffFunc
	g    *diffGraph
	cur  int
	// env holds the values of h and g in the current block, and pending
	// those on each edge into a block not entered yet.
	env     [2]int
	pending map[*diffBlock][][2]int
	loops   []diffLoop
	depth   int // loops, a range's body included, around the statement
	nextVal int
	// What the function has, and where the generator is.
	named, beginLoop, hasTx, inBody, ranged, gotos bool
	helpers                                        int
	condRebinds                                    int
}

func (d *diffGen) write(depth int, s string) {
	d.out.WriteString(strings.Repeat("\t", depth+1))
	d.out.WriteString(s)
	d.out.WriteByte('\n')
	d.line++
}

func (d *diffGen) blk() *diffBlock { return d.g.blocks[d.cur] }

func (d *diffGen) instr(kind string, key int) {
	d.blk().instrs = append(d.blk().instrs, diffInstr{kind, key})
}

// edge adds the edge from the current block to b, with the values of h and
// g on it.
func (d *diffGen) edge(b int) {
	d.blk().succs = append(d.blk().succs, b)
	d.g.blocks[b].preds = append(d.g.blocks[b].preds, d.cur)
	d.pending[d.g.blocks[b]] = append(d.pending[d.g.blocks[b]], d.env)
}

// enter makes b the current block. A value that differs between the edges
// into it is a φ-node. A block no edge comes into is not entered: no path
// reaches it.
func (d *diffGen) enter(b int) {
	envs := d.pending[d.g.blocks[b]]
	if len(envs) == 0 {
		d.cur = -1

		return
	}
	d.cur = b
	for v := range d.env {
		d.env[v] = envs[0][v]
		for _, e := range envs[1:] {
			if e[v] != envs[0][v] {
				n := &diffNode{}
				for _, e := range envs {
					n.edges = append(n.edges, e[v])
				}
				d.f.nodes = append(d.f.nodes, n)
				d.env[v] = len(d.f.nodes) - 1

				break
			}
		}
	}
}

// site records the handle x, offset bytes after the indent of the line
// about to be written.
func (d *diffGen) site(x string, depth, offset int) {
	node := map[string]int{"db": diffDB, "other": diffOther}[x]
	switch x {
	case "h":
		node = d.env[0]
	case "g":
		node = d.env[1]
	}
	d.f.sites = append(d.f.sites, diffSite{line: d.line + 1, col: depth + 2 + offset, inBody: d.inBody, block: d.cur, at: len(d.blk().instrs), node: node})
	d.instr("other", 0)
}

func (d *diffGen) handle(body bool) string {
	if body {
		return []string{"db", "db", "other"}[d.rng.IntN(3)]
	}

	return []string{"db", "db", "other", "h", "h", "g"}[d.rng.IntN(6)]
}

// block writes a list of statements, then maybe a way out of it. It stops
// where no path goes on.
func (d *diffGen) block(depth int) {
	for range 1 + d.rng.IntN(4) {
		if d.cur < 0 {
			return
		}
		d.stmt(depth)
	}
	if d.cur < 0 {
		return
	}
	k := d.rng.IntN(14)
	switch {
	case k == 0:
		d.write(depth, "return")
		if d.inBody {
			d.instr("other", 0)
			d.blk().exit = "ret"
			d.f.shapes["range body: return"] = true
		}
		d.cur = -1
	case k == 1:
		d.write(depth, `panic("")`)
		d.instr("exit", 0)
		d.cur = -1
	case k == 2 && len(d.loops) > 0:
		d.write(depth, "break")
		d.edge(d.loops[len(d.loops)-1].after)
		d.cur = -1
	case k == 3 && len(d.loops) > 0:
		d.write(depth, "continue")
		d.edge(d.loops[len(d.loops)-1].header)
		d.cur = -1
	case k == 2 && d.inBody:
		d.write(depth, "break")
		d.instr("other", 0)
		d.blk().exit = "jump"
		d.f.shapes["range body: break"] = true
		d.cur = -1
	case k == 3 && d.inBody:
		d.write(depth, "continue")
		d.instr("other", 0)
		d.blk().exit = "next"
		d.cur = -1
	case k == 4 && d.inBody:
		d.write(depth, "goto done")
		d.instr("other", 0)
		d.blk().exit = "jump"
		d.gotos = true
		d.f.shapes["range body: goto"] = true
		d.cur = -1
	}
}

func (d *diffGen) stmt(depth int) {
	// The checks of Graph.wf take time cubic in the blocks, so a function
	// stops branching at diffMaxBlocks.
	deep := depth < 5 && len(d.g.blocks) < diffMaxBlocks
	k := d.rng.IntN(20)
	switch {
	case k < 4:
		x := d.handle(d.inBody)
		d.site(x, depth, 0)
		d.write(depth, x+`.Exec("")`)
		if d.depth >= 2 {
			d.f.shapes["nested loops"] = true
		}
	case k < 6 && !d.inBody:
		v := d.rng.IntN(2)
		name := []string{"h", "g"}[v]
		x := d.handle(false)
		for x == name {
			x = d.handle(false)
		}
		d.site(x, depth, len(name)+3)
		d.write(depth, name+" = "+x)
		val := map[string]int{"db": diffDB, "other": diffOther, "h": d.env[0], "g": d.env[1]}[x]
		d.env[v] = val
		if depth > d.base() {
			d.condRebinds++
		}
	case k < 8 && d.hasTx:
		d.write(depth, "_ = tx."+[]string{"Commit", "Rollback"}[d.rng.IntN(2)]+"()")
		d.instr("ends", 0)
	case k < 10 && d.hasTx && d.helpers > 0 && !d.inBody:
		h := d.rng.IntN(d.helpers)
		d.write(depth, fmt.Sprintf("%sh%d(tx)", d.f.name, h))
		d.instr("helper", h)
		d.f.shapes["ring of helpers"] = true
	case k < 10 && d.hasTx && !d.inBody:
		d.write(depth, "defer tx.Rollback()")
		d.instr("other", 0)
	case k < 10 && !d.inBody:
		x := d.handle(false)
		d.site(x, depth, len("defer "))
		d.f.sites[len(d.f.sites)-1].deferred = true
		d.write(depth, "defer "+x+`.Exec("")`)
	case k < 11 && d.hasTx && !d.inBody:
		d.write(depth, "err = fail()")
		d.nextVal++
		d.blk().mem = append(d.blk().mem, []any{"store", 0, d.nextVal})
	case k < 13 && d.hasTx && !d.inBody && deep:
		op := "!="
		if d.rng.IntN(3) == 0 {
			op = "=="
		}
		if len(d.blk().preds) > 1 {
			d.f.shapes["error check on a join"] = true
		}
		d.nextVal++
		d.blk().mem = append(d.blk().mem, []any{"load", 0, d.nextVal})
		d.blk().check = &diffCheck{query: d.nextVal, op: op}
		d.f.queries = append(d.f.queries, d.nextVal)
		d.write(depth, "if err "+op+" nil {")
		d.branch(depth)
	case k < 15 && deep:
		d.instr("other", 0)
		d.write(depth, "if cond() {")
		d.branch(depth)
	case k < 17 && deep:
		d.loop(depth, nil)
	case k < 18 && d.hasTx && !d.inBody && !d.ranged && depth < 4:
		d.rangeStmt(depth)
	default:
		d.write(depth, "_ = cond()")
		d.instr("other", 0)
	}
}

// base is the depth of the statements of the function's own list.
func (d *diffGen) base() int {
	if d.beginLoop {
		return 1
	}

	return 0
}

// branch writes the rest of an if whose condition ends the current block:
// the true edge first, then the false one.
func (d *diffGen) branch(depth int) {
	then := d.g.add()
	d.edge(then)
	hasElse := d.rng.IntN(2) == 0
	els, after := -1, -1
	if hasElse {
		els = d.g.add()
		d.edge(els)
	} else {
		after = d.g.add()
		d.edge(after)
	}
	// The block after the if is made by the first edge into it, so that
	// no block is left that no path reaches.
	join := func() {
		if d.cur < 0 {
			return
		}
		if after < 0 {
			after = d.g.add()
		}
		d.edge(after)
	}
	d.enter(then)
	d.block(depth + 1)
	join()
	if hasElse {
		d.write(depth, "} else {")
		d.enter(els)
		d.block(depth + 1)
		join()
	}
	d.write(depth, "}")
	if after < 0 {
		d.cur = -1

		return
	}
	d.enter(after)
}

// loop writes a for loop, whose body starts with first, if not nil. The
// header holds a φ-node for h and g, whose back edges are added once the
// body is written.
func (d *diffGen) loop(depth int, first func()) {
	header := d.g.add()
	d.edge(header)
	d.cur = header
	l := diffLoop{header: header, after: d.g.add()}
	for v := range d.env {
		d.f.nodes = append(d.f.nodes, &diffNode{edges: []int{d.env[v]}})
		l.phis[v] = len(d.f.nodes) - 1
		d.env[v] = l.phis[v]
	}
	d.pending[d.g.blocks[header]] = nil
	d.instr("other", 0)
	body := d.g.add()
	d.edge(body)
	d.edge(l.after)
	d.write(depth, "for cond() {")
	d.loops = append(d.loops, l)
	d.depth++
	d.enter(body)
	if first != nil {
		first()
	}
	d.block(depth + 1)
	if d.cur >= 0 {
		d.edge(header)
	}
	d.depth--
	d.loops = d.loops[:len(d.loops)-1]
	d.write(depth, "}")
	for _, e := range d.pending[d.g.blocks[header]] {
		for v := range e {
			d.f.nodes[l.phis[v]].edges = append(d.f.nodes[l.phis[v]].edges, e[v])
		}
	}
	d.enter(l.after)
}

// rangeStmt writes a range over seq. Its body is a graph of its own. In
// the function, the range makes the body, then calls the iterator; a
// return in the body returns from the function after the call.
func (d *diffGen) rangeStmt(depth int) {
	d.ranged = true
	d.f.anchor = [2]int{d.cur, len(d.blk().instrs)}
	d.instr("other", 0)
	d.instr("range", 0)
	d.write(depth, "for range seq {")
	g, cur, loops := d.g, d.cur, d.loops
	d.f.body = &diffGraph{}
	d.g, d.loops, d.inBody = d.f.body, nil, true
	d.cur = d.g.add()
	d.pending[d.g.blocks[0]] = [][2]int{d.env}
	d.depth++
	d.block(depth + 1)
	if d.cur >= 0 {
		d.instr("other", 0)
		d.blk().exit = "next"
	}
	d.depth--
	d.g, d.cur, d.loops, d.inBody = g, cur, loops, false
	d.write(depth, "}")
	for _, b := range d.f.body.blocks {
		if b.exit == "ret" {
			d.edge(d.g.add())

			break
		}
	}
	after := d.g.add()
	d.edge(after)
	d.enter(after)
	if d.gotos {
		d.out.WriteString(strings.Repeat("\t", depth) + "done:\n")
		d.line++
	}
	// A use right after the loop reads the state the body leaves.
	d.site("db", depth, 0)
	d.write(depth, `db.Exec("")`)
}

// diffWrite writes function i of a package, starting at line line. With
// capture, a deferred literal captures h and g, so that they live in memory
// and each use loads them. The oracle (oracle_lean_test.go) runs such
// functions: the walk model takes no variable in memory.
//
//declscope:shared // the oracle runs the functions it writes
func diffWrite(rng *rand.Rand, name string, line int, capture bool) *diffFunc {
	f := &diffFunc{name: name, shapes: make(map[string]bool)}
	d := &diffGen{rng: rng, f: f, line: line, pending: make(map[*diffBlock][][2]int)}
	d.g = &f.outer
	d.cur = d.g.add()
	d.pending[d.g.blocks[0]] = nil
	f.nodes = []*diffNode{{root: true}, {root: true}}
	d.env = [2]int{diffDB, diffOther}
	d.named = rng.IntN(4) == 0
	d.beginLoop = rng.IntN(5) == 0
	if rng.IntN(3) == 0 {
		d.helpers = 2 + rng.IntN(3)
	}
	result := ""
	if d.named {
		result = " (err error)"
		f.shapes["named error read by a defer"] = true
	}
	fmt.Fprintf(&d.out, "func %s(db, other *sql.DB, seq func(func(int) bool))%s {\n", name, result)
	d.line++
	if d.named {
		d.write(0, "var tx *sql.Tx")
		d.write(0, "defer func() {")
		d.write(1, "if err != nil {")
		d.write(2, "_ = tx.Rollback()")
		d.write(1, "}")
		d.write(0, "}()")
	}
	d.site("db", 0, len("h, g := "))
	d.site("other", 0, len("h, g := db, "))
	d.write(0, "h, g := db, other")
	d.site("h", 0, len("_, _ = "))
	d.site("g", 0, len("_, _ = h, "))
	d.write(0, "_, _ = h, g")
	if capture {
		d.write(0, "defer func() { _, _ = h, g }()")
	}
	begin := func(depth int) {
		if d.named {
			d.site("db", depth, len("tx, err = "))
			d.write(depth, "tx, err = db.Begin()")
		} else {
			d.site("db", depth, len("tx, err := "))
			d.write(depth, "tx, err := db.Begin()")
			d.write(depth, "_, _ = tx, err")
		}
		d.instr("begin", 0)
		d.blk().mem = append(d.blk().mem, []any{"store", 0, 0})
		d.hasTx = true
	}
	if d.beginLoop {
		f.shapes["begin in a loop"] = true
		d.loop(0, func() { begin(1) })
		d.hasTx = false
		if d.cur >= 0 {
			d.block(0)
		}
	} else {
		begin(0)
		d.block(0)
	}
	if d.named {
		d.write(0, "return")
	}
	d.out.WriteString("}\n")
	if d.condRebinds >= 2 {
		f.shapes["conditional rebinds"] = true
	}
	for h := range d.helpers {
		var items [][]any
		fmt.Fprintf(&d.out, "\nfunc %sh%d(tx *sql.Tx) {\n", name, h)
		for j := range 1 + rng.IntN(3) {
			call := []any{"call", true, []int{}}
			s := "_ = tx.Commit()"
			if j == 0 || rng.IntN(4) != 0 {
				next := (h + 1) % d.helpers
				if j > 0 {
					next = rng.IntN(d.helpers)
				}
				call = []any{"call", false, []int{next}}
				s = fmt.Sprintf("%sh%d(tx)", name, next)
			}
			items = append(items, call)
			if rng.IntN(2) == 0 {
				fmt.Fprintf(&d.out, "\tif cond() {\n\t\t%s\n\t}\n", s)
			} else {
				fmt.Fprintf(&d.out, "\t%s\n", s)
			}
		}
		d.out.WriteString("}\n")
		f.helpers = append(f.helpers, items)
	}
	f.src = d.out.String()

	return f
}

// diffRegion is the "region" request for f, once closer and body have
// answered.
func diffRegion(g *diffGraph, ends func(diffInstr) bool, stored map[int]bool) []map[string]any {
	var blocks []map[string]any
	for _, b := range g.blocks {
		instrs := []string{}
		for _, in := range b.instrs {
			switch in.kind {
			case "helper", "range":
				if ends(in) {
					instrs = append(instrs, "ends")
				} else {
					instrs = append(instrs, "other")
				}
			default:
				instrs = append(instrs, in.kind)
			}
		}
		var failed any
		if b.check != nil && stored[b.check.query] {
			failed = map[string]int{"!=": 0, "==": 1}[b.check.op]
		}
		blocks = append(blocks, map[string]any{"instrs": instrs, "succs": diffInts(b.succs), "preds": diffInts(b.preds), "failed": failed})
	}

	return blocks
}

func diffInts(s []int) []int {
	if s == nil {
		return []int{}
	}

	return s
}

func diffMem(g *diffGraph) []map[string]any {
	var blocks []map[string]any
	for _, b := range g.blocks {
		mem := b.mem
		if mem == nil {
			mem = [][]any{}
		}
		blocks = append(blocks, map[string]any{"instrs": mem, "succs": diffInts(b.succs), "preds": diffInts(b.preds)})
	}

	return blocks
}

// diffAnalyze runs the analyzer on the module in dir, and returns its
// reports as file:line:col.
//
//declscope:shared // the oracle runs the analyzer with it
func diffAnalyze(t *testing.T, dir string) map[string]bool {
	t.Helper()
	cfg := &packages.Config{
		Mode: packages.LoadAllSyntax,
		Dir:  dir,
		Env:  append(os.Environ(), "GO111MODULE=on", "GOPROXY=off", "GOWORK=off", "GOFLAGS=-mod=mod"),
	}
	pkgs, err := packages.Load(cfg, "./...")
	if err != nil {
		t.Fatal(err)
	}
	for _, p := range pkgs {
		for _, e := range p.Errors {
			t.Fatalf("%s: %v", p.PkgPath, e)
		}
	}
	a, err := txbypass.New(txbypass.Config{})
	if err != nil {
		t.Fatal(err)
	}
	res, err := checker.Analyze([]*analysis.Analyzer{a}, pkgs, nil)
	if err != nil {
		t.Fatal(err)
	}
	reports := make(map[string]bool)
	for _, act := range res.Roots {
		if act.Err != nil {
			t.Fatal(act.Err)
		}
		for _, d := range act.Diagnostics {
			p := act.Package.Fset.Position(d.Pos)
			reports[fmt.Sprintf("%s:%d:%d", filepath.Base(filepath.Dir(p.Filename)), p.Line, p.Column)] = true
		}
	}

	return reports
}

func TestAnalyzerAgreesWithLean(t *testing.T) {
	rng := rand.New(rand.NewPCG(235, 8))
	dir := t.TempDir()
	if err := os.WriteFile(filepath.Join(dir, "go.mod"), []byte("module gen\n\ngo 1.26\n"), 0o600); err != nil {
		t.Fatal(err)
	}
	type placed struct {
		pkg string
		f   *diffFunc
	}
	var funcs []placed
	for pi := range diffPackages {
		pkg := fmt.Sprintf("p%d", pi)
		var src strings.Builder
		fmt.Fprintf(&src, diffHeader, pkg)
		for fi := range diffPerPackage {
			src.WriteByte('\n')
			f := diffWrite(rng, fmt.Sprintf("F%d", fi), strings.Count(src.String(), "\n"), false)
			src.WriteString(f.src)
			funcs = append(funcs, placed{pkg, f})
		}
		if err := os.MkdirAll(filepath.Join(dir, pkg), 0o700); err != nil {
			t.Fatal(err)
		}
		if err := os.WriteFile(filepath.Join(dir, pkg, "p.go"), []byte(src.String()), 0o600); err != nil {
			t.Fatal(err)
		}
	}
	analyzed := time.Now()
	reports := diffAnalyze(t, dir)
	t.Logf("the analyzer took %v", time.Since(analyzed))

	// The first round: everything the region of a function waits on.
	var requests []map[string]any
	type asked struct{ closer, body, stored, walk int }
	idx := make([]asked, len(funcs))
	for i, p := range funcs {
		f := p.f
		idx[i] = asked{-1, -1, -1, -1}
		if len(f.helpers) > 0 {
			qs := rng.Perm(len(f.helpers))
			idx[i].closer = len(requests)
			requests = append(requests, map[string]any{"fn": "closer", "bodies": f.helpers, "questions": qs})
		}
		if f.body != nil {
			var exits []string
			for _, b := range f.body.blocks {
				exit := b.exit
				if exit == "" {
					exit = "none"
				}
				exits = append(exits, exit)
			}
			idx[i].body = len(requests)
			requests = append(requests, map[string]any{"fn": "body", "blocks": diffRegion(f.body, func(diffInstr) bool { return false }, nil), "exits": exits})
		}
		idx[i].stored = len(requests)
		requests = append(requests, map[string]any{"fn": "stored", "blocks": diffMem(&f.outer), "acc": []int{0}, "queries": diffInts(f.queries)})
		idx[i].walk = len(requests)
		requests = append(requests, map[string]any{"fn": "walk", "nodes": f.nodes})
	}
	modeled := time.Now()
	answers := leanmodel.Ask(t, requests)

	type bodyAnswer struct {
		Wf     bool       `json:"wf"`
		At     [][]string `json:"at"`
		GoesOn []bool     `json:"goesOn"`
	}
	bodies := make([]*bodyAnswer, len(funcs))
	ends := make([]func(diffInstr) bool, len(funcs))
	stored := make([]map[int]bool, len(funcs))
	handles := make([][]bool, len(funcs))
	var second []map[string]any
	for i, p := range funcs {
		f := p.f
		var keyEnds []bool
		if idx[i].closer >= 0 {
			var ans struct {
				Wf    bool `json:"wf"`
				Steps []struct {
					Answer bool `json:"answer"`
				} `json:"steps"`
			}
			diffDecode(t, answers[idx[i].closer], &ans)
			if !ans.Wf {
				t.Fatalf("%s.%s: the helpers fail Prog.wf\n%s", p.pkg, f.name, f.src)
			}
			keyEnds = make([]bool, len(f.helpers))
			for j, q := range requests[idx[i].closer]["questions"].([]int) {
				keyEnds[q] = ans.Steps[j].Answer
			}
		}
		yieldEnds := false
		if idx[i].body >= 0 {
			ans := &bodyAnswer{}
			diffDecode(t, answers[idx[i].body], ans)
			if !ans.Wf {
				t.Fatalf("%s.%s: the body fails Body.wf\n%s", p.pkg, f.name, f.src)
			}
			for b, blk := range f.body.blocks {
				for _, in := range blk.instrs {
					yieldEnds = yieldEnds || in.kind == "ends" && ans.GoesOn[b]
				}
			}
			bodies[i] = ans
		}
		ends[i] = func(in diffInstr) bool {
			if in.kind == "helper" {
				return keyEnds[in.key]
			}

			return yieldEnds
		}
		var st struct {
			Wf     bool   `json:"wf"`
			Stored []bool `json:"stored"`
		}
		diffDecode(t, answers[idx[i].stored], &st)
		if !st.Wf {
			t.Fatalf("%s.%s: the stores of err fail Graph.wf\n%s", p.pkg, f.name, f.src)
		}
		stored[i] = make(map[int]bool)
		for j, q := range f.queries {
			stored[i][q] = st.Stored[j]
		}
		var walk struct {
			Rule  []json.RawMessage `json:"rule"`
			Exact bool              `json:"exact"`
		}
		diffDecode(t, answers[idx[i].walk], &walk)
		if !walk.Exact {
			t.Fatalf("%s.%s: the values of h and g fail Graph.exact\n%s", p.pkg, f.name, f.src)
		}
		db := string(walk.Rule[diffDB])
		for _, r := range walk.Rule {
			handles[i] = append(handles[i], string(r) == db)
		}
		second = append(second, map[string]any{"fn": "region", "start": "closed", "blocks": diffRegion(&f.outer, ends[i], stored[i])})
	}
	regions := leanmodel.Ask(t, second)
	t.Logf("the Lean model took %v", time.Since(modeled))

	shapes := make(map[string]int)
	sites, reported, wrong := 0, 0, 0
	for i, p := range funcs {
		f := p.f
		var ans struct {
			Wf bool       `json:"wf"`
			At [][]string `json:"at"`
		}
		diffDecode(t, regions[i], &ans)
		if !ans.Wf {
			t.Fatalf("%s.%s: the function fails Graph.wf\n%s", p.pkg, f.name, f.src)
		}
		for _, s := range f.sites {
			want := handles[i][s.node] && !s.deferred
			if s.inBody {
				want = want && bodies[i].At[s.block][s.at] == "open" && ans.At[f.anchor[0]][f.anchor[1]] == "open"
			} else {
				want = want && ans.At[s.block][s.at] == "open"
			}
			key := fmt.Sprintf("%s:%d:%d", p.pkg, s.line, s.col)
			got := reports[key]
			delete(reports, key)
			sites++
			if got {
				reported++
			}
			if got != want {
				wrong++
				t.Errorf("%s.%s, line %d: the analyzer reports %v, the model %v\n%s", p.pkg, f.name, s.line, got, want, f.src)
			}
		}
		if len(f.sites) > 0 {
			for s := range f.shapes {
				shapes[s]++
			}
		}
	}
	for key := range reports {
		t.Errorf("a report at %s, where no handle is used", key)
	}
	t.Logf("compared %d uses in %d functions, %d reported, %d wrong, shapes %v", sites, len(funcs), reported, wrong, shapes)
	for _, s := range diffShapes {
		if shapes[s] < diffMinPerShape {
			t.Errorf("only %d functions of shape %q, fewer than %d", shapes[s], s, diffMinPerShape)
		}
	}
}

func diffDecode(t *testing.T, raw json.RawMessage, v any) {
	t.Helper()
	if err := json.Unmarshal(raw, v); err != nil {
		t.Fatal(err)
	}
}
