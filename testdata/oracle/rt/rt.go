// Package rt is what the oracle's generated programs run on
// (oracle_lean_test.go). It is not part of txbypass: the oracle copies this
// file into a module of its own, next to the generated functions, and builds
// and runs that. The generated functions import it in place of
// database/sql, so DB and Tx stand for *sql.DB and *sql.Tx.
//
// A generated function calls cond() and fail(), whose values nothing
// decides, and ranges over an iterator that may stop at any step. Here each
// is a choice. Explore runs a function once for every sequence of choices
// that fits a budget, and records, at each use of a handle, whether the
// handle is the one the last begin was called on while its transaction is
// open.
package rt

import (
	"encoding/json"
	"errors"
	"fmt"
	"os"
	"runtime"
	"slices"
)

// DB is a handle. Each has an id of its own. A DB that Built returns is a
// view of another: the same id, and the site that built it.
type DB struct {
	id   int
	site string
}

// Tx is a transaction: the id of the handle it was begun on, whether it is
// open, and the error its begin returned.
type Tx struct {
	outer int
	open  bool
	err   error
	// failed is whether the code saw the begin fail.
	failed bool
}

var ids int

// NewDB makes a handle with an id of its own.
func NewDB() *DB {
	ids++
	return &DB{id: ids}
}

// Exec runs a statement on the handle. Run through a view that Built made,
// it records whether the transaction was open on the handle.
func (db *DB) Exec(string, ...any) (any, error) {
	if db.site != "" && cur.inside(db) {
		cur.built[db.site] = true
	}
	return nil, nil
}

// Begin begins a transaction on the handle. It is the transaction from now
// on, until another begin. It may fail, but the analyzer takes a begin to
// succeed until the code checks its error, so the transaction is open until
// Failed sees the error.
func (db *DB) Begin() (*Tx, error) {
	cur.tx = &Tx{outer: db.id, open: true}
	if cur.choose() {
		cur.tx.err = errors.New("begin")
	}
	return cur.tx, cur.tx.err
}

// Failed is err != nil. When err is the error of the transaction's begin,
// the code now knows the begin failed, and the transaction is not open.
func Failed(err error) bool {
	if err != nil && cur.tx != nil && err == cur.tx.err {
		cur.tx.open, cur.tx.failed = false, true
	}
	return err != nil
}

// Exec runs a statement in the transaction.
func (tx *Tx) Exec(string, ...any) (any, error) { return nil, nil }

// Commit ends the transaction.
func (tx *Tx) Commit() error {
	if tx != nil {
		tx.open = false
	}
	return nil
}

// Rollback ends the transaction.
func (tx *Tx) Rollback() error { return tx.Commit() }

// Use records a use of db at the site, as the analyzer names it: inside
// the transaction on the handle it was begun on, outside it once its begin
// is seen to fail, or otherwise outside it or on another handle.
func Use(site string, db *DB) *DB {
	u := cur.uses[site]
	switch {
	case cur.inside(db):
		u[0] = true
	case db != nil && cur.tx != nil && db.id == cur.tx.outer && cur.tx.failed:
		u[1] = true
	default:
		u[2] = true
	}
	cur.uses[site] = u
	return db
}

// Built is db as the value built at the site holds it: a statement run
// through it records the site.
func Built(site string, db *DB) *DB { return &DB{id: db.id, site: site} }

// MaxSteps bounds the calls of one run, as Explore's limit bounds its
// choices. A ring of helpers may call itself whatever cond() says, so a run
// past either is cut.
const MaxSteps = 256

type run struct {
	script, taken []int
	limit, steps  int
	tx            *Tx
	// uses holds, for each site the run reached, whether it was reached
	// inside the transaction and whether outside. built holds the sites
	// whose value ran a statement inside it.
	uses  map[string][3]bool
	built map[string]bool
}

func (r *run) inside(db *DB) bool {
	return db != nil && r.tx != nil && r.tx.open && db.id == r.tx.outer
}

var cur *run

type cut struct{}

func (r *run) choose() bool {
	if len(r.taken) >= r.limit {
		panic(cut{})
	}
	c := 0
	if i := len(r.taken); i < len(r.script) {
		c = r.script[i]
	}
	r.taken = append(r.taken, c)
	return c == 1
}

// C is a condition the run takes either way.
func C() bool { return cur.choose() }

var errFail = errors.New("fail")

// Fail returns an error or nil.
func Fail() error {
	if cur.choose() {
		return errFail
	}
	return nil
}

// Seq is an iterator that yields until a choice stops it, or the body does.
func Seq(yield func(int) bool) {
	for cur.choose() {
		if !yield(0) {
			return
		}
	}
}

// Tick counts a call of a generated function.
func Tick() {
	cur.steps++
	if cur.steps > MaxSteps {
		panic(cut{})
	}
}

// runOne runs f on the script of r, and reports whether the run was cut.
// A run that panics, as panic("") or a nil field selection, ends there.
func runOne(r *run, f func()) (wasCut bool) {
	cur = r
	defer func() {
		cur = nil
		switch v := recover().(type) {
		case nil, runtime.Error:
		case cut:
			wasCut = true
		case string:
			if v != "" {
				panic(v)
			}
		default:
			panic(v)
		}
	}()
	f()
	return false
}

// Report is what Explore found of one function.
type Report struct {
	Fn string `json:"fn"`
	// Runs is how many runs ended, and Cut how many ran out of choices or
	// steps. What a cut run did before the cut is read too: a run that
	// makes the same choices and then more did the same.
	Runs int `json:"runs"`
	Cut  int `json:"cut"`
	// Uses gives, for each site some run reached, how many runs reached it
	// in each way Use tells apart.
	Uses map[string][3]int `json:"uses"`
	// Built gives, for each site built on, how many runs ran a statement
	// inside the transaction through the value built there.
	Built map[string]int `json:"built"`
}

// Explore runs f once for every sequence of at most limit choices, depth
// first.
func Explore(fn string, f func(), limit int) Report {
	rep := Report{Fn: fn, Uses: map[string][3]int{}, Built: map[string]int{}}
	stack := [][]int{nil}
	for len(stack) > 0 {
		script := stack[len(stack)-1]
		stack = stack[:len(stack)-1]
		r := &run{script: script, limit: limit, uses: map[string][3]bool{}, built: map[string]bool{}}
		if runOne(r, f) {
			rep.Cut++
		} else {
			rep.Runs++
		}
		// Every choice past the script may go the other way.
		for i := len(script); i < len(r.taken); i++ {
			stack = append(stack, append(slices.Clone(r.taken[:i]), 1))
		}
		for site, u := range r.uses {
			n := rep.Uses[site]
			for k := range u {
				if u[k] {
					n[k]++
				}
			}
			rep.Uses[site] = n
		}
		for site := range r.built {
			rep.Built[site]++
		}
	}
	return rep
}

// Main runs, for each name on the command line after the budget, the
// function of that name, and prints its report as a line of JSON.
func Main(funcs map[string]func()) {
	limit := 0
	if _, err := fmt.Sscan(os.Args[1], &limit); err != nil {
		panic(err)
	}
	enc := json.NewEncoder(os.Stdout)
	for _, name := range os.Args[2:] {
		f, ok := funcs[name]
		if !ok {
			panic("no function " + name)
		}
		if err := enc.Encode(Explore(name, f, limit)); err != nil {
			panic(err)
		}
	}
}
