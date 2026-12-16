//go:build leanmodel

// The oracle. The differential tests hold the analyzer to the Lean model,
// and the model's theorems hold for its semantics of a program: a run is a
// path along the edges, and each condition may go either way. The oracle
// holds the analyzer to what the program does when it runs, so that a slip
// the model shares with the Go code is seen too.
//
// It generates functions, runs the analyzer on them, then builds them into
// a module of their own on stub handles (testdata/oracle/rt) and runs each
// one for every choice of cond(), fail() and the steps of an iterator, up to
// a budget of choices. At each use of a handle, the stub records whether
// the handle is the one the last begin was called on, while that
// transaction is open. A use is a true report when every run that reaches
// it does so. A value built on the handle, as &Repo{DB: db}, is a true
// report when some run runs a statement through it inside the transaction.
//
// It runs generated code only. Run it where a program may run: locally, in
// a sandbox with no network, and in CI as it is.
//
//declscope:namespace oracle
package txbypass_test

import (
	"bytes"
	"context"
	_ "embed"
	"encoding/json"
	"fmt"
	"maps"
	"math/rand/v2"
	"os"
	"os/exec"
	"path/filepath"
	"runtime"
	"slices"
	"sort"
	"strings"
	"sync"
	"testing"
	"time"
)

//go:embed testdata/oracle/rt/rt.go
var oracleRuntime string

// oracleBudgets are the budgets of choices, one after the other. The first
// runs every function, and each later one runs again only the functions with
// an answer that no run settles yet. A run costs about twice as much for
// each choice more.
var oracleBudgets = []int{12, 16, 20}

// oracleRunLimit bounds one run of the binary on a group of functions.
const oracleRunLimit = 3 * time.Minute

// oracleMinPerShape is how many functions each shape needs, each with a use
// some run reaches.
const oracleMinPerShape = 100

// oracleCeilings are the wrong answers the oracle counts, by their kind and
// the tag of their site: open bugs, and silences by design. Each count must
// be exact, so that a fix lowers it here. A false report counted nowhere
// fails the test.
var oracleCeilings = map[string]struct {
	why   string
	count int
}{
	// A load of q, a variable with one store in a loop, is read as that
	// store's value, though it may hold an earlier iteration's.
	"false q": {"#257", 37},
	// A repository kept in a struct field is reported, though every call
	// through the struct is given the transaction.
	"false field": {"#258", 12},
	// A check of err in a loop that another error reaches is no failed
	// edge, so a use only a failed begin reaches is reported.
	"false failed": {"#261", 19},
	// q is stored a φ-node that may read q back, so a value that loads it
	// is a root of its own.
	"missed q": {"#237", 1},
	// A variable a literal captures and that is written more than once is
	// a root of its own (design/rules.md, "Handles").
	"missed captured": {"by design: a variable in memory written twice", 150},
	// The analyzer reads the paths of the graph, and some no run takes: a
	// check of err that contradicts one before it, or a helper that never
	// returns, as one of a ring that calls itself whatever cond() says.
	"missed": {"by design: a path no run takes", 69},
}

// oracleSite is a use of a handle, at the line and column the analyzer
// reports it at, and the size of the expression that names it.
type oracleSite struct {
	line, col, size int
	// built is whether the site is a value built on the handle. deferred is
	// whether it is in a deferred call, which is never reported.
	built, deferred bool
	// tag names the ceiling its wrong answers count against.
	tag string
}

func (s oracleSite) key() string { return fmt.Sprintf("%d:%d", s.line, s.col) }

// oracleFunc is one generated function.
type oracleFunc struct {
	pkg, name string
	// src is the text of the function, from line line+1 of its package.
	src    string
	line   int
	sites  []oracleSite
	shapes map[string]bool
}

// oracleKind is a kind of package: its header, and how a driver calls a
// function of it.
type oracleKind struct {
	header string
	call   string
}

var oracleKinds = map[string]oracleKind{
	"sql": {diffHeader, "%s(db0, db1, rt.Seq)"},
	"node": {`package %s

import "database/sql"

func cond() bool { return false }

type Node struct {
	next, a *Node
	db      *sql.DB
}

func (n *Node) Me() *Node { return n }
`, "%s(tree)"},
	"repo": {`package %s

import "database/sql"

func cond() bool { return false }

type Repo struct{ DB *sql.DB }

func (r *Repo) Exists()                 { r.DB.Exec("") }
func (r *Repo) CreateWithTx(tx *sql.Tx) { tx.Exec("") }

type Service struct{ r *Repo }

func (s Service) Run(tx *sql.Tx) { s.r.CreateWithTx(tx) }
func (s Service) Check()         { s.r.Exists() }
`, "%s(db0, db1)"},
}

// oracleShapes are the shapes the oracle adds to those of the differential
// test: fields on handles, values built on the handle, and variables a
// literal captures.
var oracleShapes = []string{
	"captured h and g",
	"fields",
	"begin in a loop on a field",
	"captured q",
	"closure",
	"repository",
	"repository in a field",
}

// oracleGen writes one function of a kind the differential test leaves out.
type oracleGen struct {
	rng  *rand.Rand
	out  strings.Builder
	line int
	f    *oracleFunc
	// q is whether the function has q, and stored whether a store to q is
	// written yet.
	q, stored bool
}

func (o *oracleGen) write(depth int, s string) {
	o.out.WriteString(strings.Repeat("\t", depth+1))
	o.out.WriteString(s)
	o.out.WriteByte('\n')
	o.line++
}

// site records the expression x, offset bytes after the indent of the line
// about to be written.
func (o *oracleGen) site(x string, depth, offset int, built bool) {
	o.f.sites = append(o.f.sites, oracleSite{line: o.line + 1, col: depth + 2 + offset, size: len(x), built: built})
}

// node is a *Node built from one of vars: a field or two of it, or a
// method that returns its receiver.
func (o *oracleGen) node(vars []string) string {
	v := vars[o.rng.IntN(len(vars))]
	return v + []string{"", "", ".next", ".next", ".a", ".Me()", ".Me().next", ".next.Me()"}[o.rng.IntN(8)]
}

func (o *oracleGen) vars() []string {
	if o.q && o.stored {
		return []string{"n", "m", "c", "q"}
	}
	return []string{"n", "m", "c"}
}

// use writes a statement on the handle of a node.
func (o *oracleGen) use(depth int) {
	x := o.node(o.vars()) + ".db"
	if o.rng.IntN(5) == 0 {
		o.site(x, depth, len("func() { "), false)
		o.write(depth, "func() { "+x+`.Exec("") }()`)
		o.f.shapes["closure"] = true
		return
	}
	o.site(x, depth, 0, false)
	o.write(depth, x+`.Exec("")`)
}

// nodes writes a list of statements on nodes.
func (o *oracleGen) nodes(depth int, budget *int) {
	for range 1 + o.rng.IntN(3) {
		if *budget <= 0 {
			return
		}
		*budget--
		k := o.rng.IntN(20)
		switch {
		case k < 7:
			v := []string{"n", "m"}[o.rng.IntN(2)]
			o.write(depth, v+" = "+o.node(o.vars()))
		case k < 10 && depth < 4:
			o.write(depth, "if cond() {")
			o.nodes(depth+1, budget)
			o.write(depth, "} else {")
			o.nodes(depth+1, budget)
			o.write(depth, "}")
		case k < 13 && depth < 4:
			o.write(depth, "for cond() {")
			o.nodes(depth+1, budget)
			o.write(depth, "}")
		case k < 14 && o.q && depth > 0:
			// The shape of #237: q is stored a φ-node that may read q.
			o.write(depth, "{")
			o.write(depth+1, "var x *Node")
			o.write(depth+1, "if cond() {")
			o.write(depth+2, "x = "+o.node(append(o.vars(), "q")))
			o.write(depth+1, "} else {")
			o.write(depth+2, "x = "+o.node(o.vars()))
			o.write(depth+1, "}")
			o.write(depth+1, "q = x")
			o.write(depth, "}")
			o.stored = true
		case k < 15 && o.q && depth > 0:
			// The shape of #257: q is stored one value in a loop.
			o.write(depth, "if cond() {")
			o.write(depth+1, "q = "+o.node(o.vars()))
			o.write(depth, "}")
			o.stored = true
		default:
			o.use(depth)
		}
	}
}

// oracleNodes writes a function on a graph of nodes, each with a handle:
// fields of the handle, a begin in a loop on a field, and q, a variable a
// deferred literal captures.
func oracleNodes(rng *rand.Rand, name string, line int) *oracleFunc {
	f := &oracleFunc{name: name, shapes: map[string]bool{"fields": true}}
	o := &oracleGen{rng: rng, f: f, line: line, q: rng.IntN(2) == 0}
	fmt.Fprintf(&o.out, "func %s(c *Node) {\n", name)
	o.line++
	o.write(0, "n := "+o.node([]string{"c"}))
	o.write(0, "m := "+[]string{"c", "c.next", "c.a"}[rng.IntN(3)])
	if o.q {
		f.shapes["captured q"] = true
		o.write(0, "var q *Node")
		o.write(0, "defer func() { _ = q }()")
	}
	budget := 3 + rng.IntN(6)
	begin := func(depth int, x string) {
		o.site(x+".db", depth, len("tx, _ := "), false)
		o.write(depth, "tx, _ := "+x+".db.Begin()")
	}
	if rng.IntN(2) == 0 {
		begin(0, o.node([]string{"c"}))
		o.nodes(0, &budget)
		o.use(0)
		o.write(0, "_ = tx.Commit()")
	} else {
		f.shapes["begin in a loop on a field"] = true
		o.write(0, "for cond() {")
		o.write(1, "for cond() {")
		x := o.node([]string{"n", "m"})
		begin(2, x)
		if o.q && rng.IntN(2) == 0 {
			// The shape of #257: q holds the handle of this iteration, or
			// of an earlier one.
			o.write(2, "if cond() {")
			o.write(3, "q = "+x)
			o.write(2, "}")
			o.stored = true
			o.site("q.db", 2, 0, false)
			o.write(2, `q.db.Exec("")`)
		}
		o.nodes(2, &budget)
		o.use(2)
		o.write(2, "_ = tx.Commit()")
		o.write(1, "}")
		o.write(1, "n = n.next")
		o.write(0, "}")
	}
	o.write(0, "_, _ = n, m")
	o.out.WriteString("}\n")
	f.src = o.out.String()
	// A use through q counts against the bugs of q. Any other in a
	// function where a literal captures n and m, which are written more
	// than once, is by design.
	for i, s := range f.sites {
		l := strings.Split(f.src, "\n")[s.line-line-1]
		switch {
		case strings.HasPrefix(l[s.col-1:], "q"):
			f.sites[i].tag = "q"
		case f.shapes["closure"]:
			f.sites[i].tag = "captured"
		case o.q:
			f.sites[i].tag = "q"
		}
	}
	return f
}

// oracleRepos writes a function that builds repositories on handles, all
// between a begin and its commit, and keeps some in a struct field.
func oracleRepos(rng *rand.Rand, name string, line int) *oracleFunc {
	f := &oracleFunc{name: name, shapes: map[string]bool{"repository": true}}
	o := &oracleGen{rng: rng, f: f, line: line}
	fmt.Fprintf(&o.out, "func %s(db, other *sql.DB) {\n", name)
	o.line++
	o.site("db", 0, len("tx, _ := "), false)
	o.write(0, "tx, _ := db.Begin()")
	type repo struct {
		name string
		site int
	}
	var repos, services []repo
	handle := func() string { return []string{"db", "db", "other"}[rng.IntN(3)] }
	call := func(depth int, s string) {
		if rng.IntN(2) == 0 {
			o.write(depth, "if cond() {")
			o.write(depth+1, s)
			o.write(depth, "}")
		} else {
			o.write(depth, s)
		}
	}
	for range 2 + rng.IntN(5) {
		k := rng.IntN(10)
		switch {
		case k < 3 || len(repos) == 0:
			r := repo{fmt.Sprintf("r%d", len(repos)), len(f.sites)}
			x := handle()
			o.site(x, 0, len(r.name+" := &Repo{DB: "), true)
			o.write(0, r.name+" := &Repo{DB: "+x+"}")
			repos = append(repos, r)
			call(0, r.name+"."+[]string{"CreateWithTx(tx)", "CreateWithTx(tx)", "Exists()"}[rng.IntN(3)])
		case k < 5:
			r := repos[rng.IntN(len(repos))]
			call(0, r.name+"."+[]string{"CreateWithTx(tx)", "Exists()"}[rng.IntN(2)])
		case k < 6:
			// A use of the field is a use of the value, which the analyzer
			// reports where the value is built.
			r := repos[rng.IntN(len(repos))]
			o.write(0, r.name+`.DB.Exec("")`)
		case k < 8:
			r := repos[rng.IntN(len(repos))]
			s := repo{fmt.Sprintf("s%d", len(services)), r.site}
			f.sites[r.site].tag = "field"
			f.shapes["repository in a field"] = true
			o.write(0, s.name+" := Service{r: "+r.name+"}")
			services = append(services, s)
			call(0, s.name+"."+[]string{"Run(tx)", "Run(tx)", "Check()"}[rng.IntN(3)])
		case k < 9 && len(services) > 0:
			s := services[rng.IntN(len(services))]
			call(0, s.name+"."+[]string{"Run(tx)", "Check()"}[rng.IntN(2)])
		default:
			x := handle()
			o.site(x, 0, 0, false)
			o.write(0, x+`.Exec("")`)
		}
	}
	o.write(0, "_ = tx.Commit()")
	o.out.WriteString("}\n")
	f.src = o.out.String()
	return f
}

// oracleRewrite turns the text of a generated package into the one the
// oracle runs. Every line keeps its number. database/sql becomes the stub,
// cond() and fail() choices, a check of err tells the stub the begin's
// error is seen, and each site passes its handle through use or built. A
// function counts a step.
func oracleRewrite(text string, sites []oracleSite) (string, error) {
	lines := strings.Split(text, "\n")
	byLine := map[int][]oracleSite{}
	for _, s := range sites {
		if !s.deferred {
			byLine[s.line] = append(byLine[s.line], s)
		}
	}
	for i, l := range lines {
		switch l {
		case `import "database/sql"`:
			lines[i] = `import sql "oracle/rt"`
		case "func cond() bool  { return false }", "func cond() bool { return false }":
			lines[i] = "func cond() bool { return sql.C() }"
		case "func fail() error { return nil }":
			lines[i] = "func fail() error { return sql.Fail() }"
		}
		if strings.HasPrefix(l, "func ") && strings.HasSuffix(l, "{") {
			lines[i] = l + " tick()"
		}
		// A condition whose value is dropped changes nothing, so it is no
		// choice.
		if strings.TrimLeft(l, "\t") == "_ = cond()" {
			lines[i] = strings.Replace(l, "cond()", "false", 1)
		}
		if t := strings.TrimLeft(l, "\t"); t == "if err != nil {" || t == "if err == nil {" {
			lines[i] = l[:len(l)-len(t)] + "if " + map[string]string{"!": "", "=": "!"}[t[7:8]] + "sql.Failed(err) {"
		}
		ss := byLine[i+1]
		sort.Slice(ss, func(a, b int) bool { return ss[a].col > ss[b].col })
		for _, s := range ss {
			l := lines[i]
			at, end := s.col-1, s.col-1+s.size
			if end > len(l) {
				return "", fmt.Errorf("line %d has no expression at column %d: %q", i+1, s.col, l)
			}
			wrap := "use"
			if s.built {
				wrap = "built"
			}
			lines[i] = fmt.Sprintf("%s%s(%q, %s)%s", l[:at], wrap, s.key(), l[at:end], l[end:])
		}
	}
	return strings.Join(lines, "\n"), nil
}

// oracleStubs is the file of each generated package that ties it to the
// runtime, and lists a driver for each function.
func oracleStubs(kind string, funcs []*oracleFunc) string {
	var b strings.Builder
	b.WriteString(`package gen

import "oracle/rt"

func tick()                               { rt.Tick() }
func use(site string, db *rt.DB) *rt.DB   { return rt.Use(site, db) }
func built(site string, db *rt.DB) *rt.DB { return rt.Built(site, db) }

var db0, db1 = rt.NewDB(), rt.NewDB()

var _, _ = db0, db1

`)
	if kind == "node" {
		// Every node has a handle of its own, so two fields give the same
		// handle on every run only when they are one path.
		b.WriteString(`var tree = mkTree(9)

func mkTree(d int) *Node {
	if d == 0 {
		return nil
	}
	return &Node{next: mkTree(d - 1), a: mkTree(d - 1), db: rt.NewDB()}
}

`)
	}
	b.WriteString("var Funcs = map[string]func(){\n")
	for _, f := range funcs {
		fmt.Fprintf(&b, "\t%q: func() { %s },\n", f.name, fmt.Sprintf(oracleKinds[kind].call, f.name))
	}
	b.WriteString("}\n")
	return strings.ReplaceAll(b.String(), "package gen", "package "+funcs[0].pkg)
}

// oraclePackage is one generated package.
type oraclePackage struct {
	name, kind, text string
	funcs            []*oracleFunc
}

// oracleBuild writes each package into a module with the runtime, and
// builds it. It returns the binary.
func oracleBuild(t *testing.T, pkgs []oraclePackage) string {
	t.Helper()
	dir := t.TempDir()
	write := func(name, body string) {
		path := filepath.Join(dir, filepath.FromSlash(name))
		if err := os.MkdirAll(filepath.Dir(path), 0o755); err != nil {
			t.Fatal(err)
		}
		if err := os.WriteFile(path, []byte(body), 0o600); err != nil {
			t.Fatal(err)
		}
	}
	write("go.mod", "module oracle\n\ngo 1.26\n")
	write("rt/rt.go", oracleRuntime)
	var main strings.Builder
	main.WriteString("package main\n\nimport (\n\t\"oracle/rt\"\n")
	for _, p := range pkgs {
		var sites []oracleSite
		for _, f := range p.funcs {
			sites = append(sites, f.sites...)
		}
		text, err := oracleRewrite(p.text, sites)
		if err != nil {
			t.Fatalf("%s: %v", p.name, err)
		}
		write(p.name+"/gen.go", text)
		write(p.name+"/oracle.go", oracleStubs(p.kind, p.funcs))
		fmt.Fprintf(&main, "\t%q\n", "oracle/"+p.name)
	}
	main.WriteString(")\n\nfunc main() {\n\tfuncs := map[string]func(){}\n")
	for _, p := range pkgs {
		fmt.Fprintf(&main, "\tfor name, f := range %s.Funcs {\n\t\tfuncs[%q+name] = f\n\t}\n", p.name, p.name+".")
	}
	main.WriteString("\trt.Main(funcs)\n}\n")
	write("main.go", main.String())

	bin := filepath.Join(dir, "oracle.bin")
	build := exec.Command("go", "build", "-o", bin, ".")
	build.Dir = dir
	build.Env = append(os.Environ(), "GOFLAGS=", "GOWORK=off", "GOTOOLCHAIN=local", "GOPROXY=off", "CGO_ENABLED=0")
	if out, err := build.CombinedOutput(); err != nil {
		t.Fatalf("building the generated programs: %v\n%s", err, out)
	}
	return bin
}

// oracleReport is what the runs of one function did (rt.Report).
type oracleReport struct {
	Fn    string            `json:"fn"`
	Runs  int               `json:"runs"`
	Cut   int               `json:"cut"`
	Uses  map[string][3]int `json:"uses"`
	Built map[string]int    `json:"built"`
}

// oracleRun runs the functions of keys on the binary with a budget of
// choices, in groups, one process to a CPU, and returns their reports by
// key.
func oracleRun(t *testing.T, bin string, budget int, keys []string) map[string]oracleReport {
	t.Helper()
	shards := min(runtime.NumCPU(), len(keys))
	outs := make([][]byte, shards)
	errs := make([]error, shards)
	var wg sync.WaitGroup
	for s := range shards {
		var group []string
		for i := s; i < len(keys); i += shards {
			group = append(group, keys[i])
		}
		wg.Go(func() {
			var stderr bytes.Buffer
			ctx, cancel := context.WithTimeout(context.Background(), oracleRunLimit)
			defer cancel()
			cmd := exec.CommandContext(ctx, bin, append([]string{fmt.Sprint(budget)}, group...)...)
			cmd.Stderr = &stderr
			cmd.WaitDelay = 10 * time.Second
			outs[s], errs[s] = cmd.Output()
			if ctx.Err() != nil {
				errs[s] = fmt.Errorf("the generated programs %v did not end within %v", group, oracleRunLimit)
			} else if errs[s] != nil {
				errs[s] = fmt.Errorf("%w\n%s", errs[s], stderr.String())
			}
		})
	}
	wg.Wait()
	reports := make(map[string]oracleReport)
	for s := range shards {
		if errs[s] != nil {
			t.Fatalf("running the generated programs: %v", errs[s])
		}
		for line := range bytes.Lines(outs[s]) {
			var r oracleReport
			if err := json.Unmarshal(line, &r); err != nil {
				t.Fatalf("a report that is not JSON: %q: %v", line, err)
			}
			reports[r.Fn] = r
		}
	}
	if len(reports) != len(keys) {
		t.Fatalf("the oracle reported on %d of %d functions", len(reports), len(keys))
	}
	return reports
}

// oracleWrong reports whether the runs show the analyzer's answer at a site
// wrong. A use reported is wrong when a run reaches it outside the
// transaction or on another handle, and one not reported when every run
// that reaches it, one at least, is inside on the outer handle. A value
// built on the handle is wrong when reported exactly when no run runs a
// statement through it inside the transaction.
func oracleWrong(s oracleSite, reported bool, r oracleReport) bool {
	if s.built {
		return reported != (r.Built[s.key()] > 0)
	}
	u, reached := r.Uses[s.key()]
	if reported {
		return u[1]+u[2] > 0
	}
	return reached && u[1]+u[2] == 0
}

// oracleLine is the text of the line of s.
func oracleLine(f *oracleFunc, s oracleSite) string {
	lines := strings.Split(f.src, "\n")
	return strings.TrimSpace(lines[s.line-f.line-1])
}

func TestAnalyzerAgreesWithRuns(t *testing.T) {
	rng := rand.New(rand.NewPCG(235, 9))
	dir := t.TempDir()
	if err := os.WriteFile(filepath.Join(dir, "go.mod"), []byte("module gen\n\ngo 1.26\n"), 0o600); err != nil {
		t.Fatal(err)
	}
	type plan struct {
		kind  string
		count int
	}
	plans := []plan{{"sql", 12}, {"node", 3}, {"repo", 2}}
	var pkgs []oraclePackage
	for _, pl := range plans {
		for range pl.count {
			p := oraclePackage{name: fmt.Sprintf("p%d", len(pkgs)), kind: pl.kind}
			var src strings.Builder
			fmt.Fprintf(&src, oracleKinds[pl.kind].header, p.name)
			for fi := range 150 {
				src.WriteByte('\n')
				name, line := fmt.Sprintf("F%d", fi), strings.Count(src.String(), "\n")
				var f *oracleFunc
				switch pl.kind {
				case "sql":
					capture := rng.IntN(3) == 0
					d := diffWrite(rng, name, line, capture)
					f = &oracleFunc{name: name, src: d.src, shapes: d.shapes}
					tag := ""
					if capture {
						f.shapes["captured h and g"] = true
						tag = "captured"
					}
					lines := strings.Split(d.src, "\n")
					for _, s := range d.sites {
						l := lines[s.line-line-1]
						size := len(l[s.col-1:]) - len(strings.TrimLeft(l[s.col-1:], "abcdefghijklmnopqrstuvwxyz"))
						f.sites = append(f.sites, oracleSite{line: s.line, col: s.col, size: size, deferred: s.deferred, tag: tag})
					}
				case "node":
					f = oracleNodes(rng, name, line)
				case "repo":
					f = oracleRepos(rng, name, line)
				}
				f.pkg, f.line = p.name, line
				src.WriteString(f.src)
				p.funcs = append(p.funcs, f)
			}
			p.text = src.String()
			if err := os.MkdirAll(filepath.Join(dir, p.name), 0o700); err != nil {
				t.Fatal(err)
			}
			if err := os.WriteFile(filepath.Join(dir, p.name, "p.go"), []byte(p.text), 0o600); err != nil {
				t.Fatal(err)
			}
			pkgs = append(pkgs, p)
		}
	}
	started := time.Now()
	reports := diffAnalyze(t, dir)
	t.Logf("the analyzer took %v", time.Since(started))

	started = time.Now()
	bin := oracleBuild(t, pkgs)
	t.Logf("building the programs took %v", time.Since(started))

	funcs := map[string]*oracleFunc{}
	for _, p := range pkgs {
		for _, f := range p.funcs {
			funcs[p.name+"."+f.name] = f
		}
	}
	reported := func(f *oracleFunc, s oracleSite) bool { return reports[fmt.Sprintf("%s:%d:%d", f.pkg, s.line, s.col)] }
	// A function runs again with a larger budget while an answer looks
	// wrong: a deeper run may show it right.
	open := func(key string, r oracleReport) bool {
		f := funcs[key]
		return slices.ContainsFunc(f.sites, func(s oracleSite) bool { return !s.deferred && oracleWrong(s, reported(f, s), r) })
	}
	started = time.Now()
	keys := slices.Sorted(maps.Keys(funcs))
	runs := oracleRun(t, bin, oracleBudgets[0], keys)
	for _, budget := range oracleBudgets[1:] {
		var again []string
		for _, k := range keys {
			if open(k, runs[k]) {
				again = append(again, k)
			}
		}
		if len(again) == 0 {
			break
		}
		t.Logf("running %d functions again with a budget of %d", len(again), budget)
		maps.Copy(runs, oracleRun(t, bin, budget, again))
	}
	t.Logf("the runs took %v", time.Since(started))

	counts := map[string]int{}
	shapes := map[string]int{}
	total, reachedSites, nreported, nruns, ncut := 0, 0, 0, 0, 0
	for _, k := range keys {
		f, r := funcs[k], runs[k]
		nruns += r.Runs
		ncut += r.Cut
		reaches := false
		for _, s := range f.sites {
			got := reported(f, s)
			delete(reports, fmt.Sprintf("%s:%d:%d", f.pkg, s.line, s.col))
			if s.deferred {
				if got {
					t.Errorf("%s, line %d: a use in a deferred call is reported\n%s", k, s.line, f.src)
				}
				continue
			}
			total++
			if got {
				nreported++
			}
			if _, ok := r.Uses[s.key()]; ok || r.Built[s.key()] > 0 {
				reachedSites++
				reaches = true
			}
			if !oracleWrong(s, got, r) {
				continue
			}
			kind := "missed"
			if got {
				kind = "false"
			}
			name := kind + " " + s.tag
			if u := r.Uses[s.key()]; got && !s.built && u[2] == 0 {
				name = "false failed"
			}
			if _, ok := oracleCeilings[name]; !ok {
				name = kind
			}
			counts[name]++
			msg := fmt.Sprintf("%s, line %d (%s): %q, reached %v", k, s.line, name, oracleLine(f, s), r.Uses[s.key()])
			if kind == "false" {
				msg += ": reported, but a run reaches it outside the transaction or on another handle"
			} else {
				msg += ": not reported, but every run that reaches it uses the outer handle inside the transaction"
			}
			if _, ok := oracleCeilings[name]; !ok {
				t.Errorf("%s\n%s", msg, f.src)
			} else if testing.Verbose() {
				t.Logf("%s\n%s", msg, f.src)
			}
		}
		if reaches {
			for s := range f.shapes {
				shapes[s]++
			}
		}
	}
	for key := range reports {
		t.Errorf("a report at %s, where no handle is used", key)
	}
	t.Logf("%d functions, %d runs and %d cut; %d uses, %d reached, %d reported; wrong: %v; shapes %v", len(keys), nruns, ncut, total, reachedSites, nreported, counts, shapes)
	for name, c := range oracleCeilings {
		if counts[name] != c.count {
			t.Errorf("%d answers %q (%s), not %d: set the ceiling to the count", counts[name], name, c.why, c.count)
		}
	}
	for _, s := range append(slices.Clone(diffShapes), oracleShapes...) {
		if shapes[s] < oracleMinPerShape {
			t.Errorf("only %d functions of shape %q reach a use, fewer than %d", shapes[s], s, oracleMinPerShape)
		}
	}
}
