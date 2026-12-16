package sqltx

import (
	"context"
	"database/sql"
	"errors"
	"log"
	"testing"
	"time"

	"helperlib"

	"github.com/stretchr/testify/require"
)

// ===== Values the transaction moves through =====

// A copy of the transaction is the transaction.
func Alias(db *sql.DB) {
	tx, _ := db.Begin()
	t := tx
	t.Commit()
	db.Exec("after commit via a copy")
}

// A pointer to the transaction's variable reaches the transaction.
func Pointer(db *sql.DB) {
	tx, _ := db.Begin()
	p := &tx
	(*p).Commit()
	db.Exec("after commit via a pointer")
}

// A function literal called where it is written runs there.
func Closure(db *sql.DB) {
	tx, _ := db.Begin()
	func() { tx.Commit() }()
	db.Exec("after commit in a closure")
}

// A function literal held in a variable runs where it is called.
func ClosureLater(db *sql.DB) {
	tx, _ := db.Begin()
	commit := func() error { return tx.Commit() }
	db.Exec("before the call") // want `^db bypasses the transaction opened with Begin; use tx instead \[outer-handle\]$`
	commit()
	db.Exec("after the call")
}

// A helper of this package that ends the transaction.
func Helper(db *sql.DB) {
	tx, err := db.Begin()
	_ = finish(tx, err)
	db.Exec("after a helper")
}

func finish(tx *sql.Tx, err error) error { // want finish:"closes\\[0\\]"
	if err != nil {
		return tx.Rollback()
	}
	return tx.Commit()
}

// A helper of another package, through the fact it exports.
func ForeignHelper(db *sql.DB) {
	tx, err := db.Begin()
	_ = helperlib.Finish(tx, err)
	db.Exec("after a helper of another package")
	tx2, _ := db.Begin()
	helperlib.Close(tx2)
	db.Exec("after a helper that calls a helper")
	tx3, _ := db.Begin()
	helperlib.Later(tx3)
	db.Exec("after a helper that defers the rollback")
}

// A helper that keeps the transaction open does not end it.
func KeepingHelper(db *sql.DB) {
	tx, _ := db.Begin()
	tx = helperlib.Keep(tx)
	db.Exec("still inside") // want `^db bypasses the transaction opened with Begin; use tx instead \[outer-handle\]$`
	tx.Commit()
}

// A method of this package that ends the transaction it is given.
type unit struct{}

func (unit) done(tx *sql.Tx) { tx.Rollback() } // want done:"closes\\[1\\]"

func Method(db *sql.DB) {
	tx, _ := db.Begin()
	unit{}.done(tx)
	db.Exec("after a method")
}

// A helper that calls itself, and ends the transaction on one path.
func recurse(tx *sql.Tx, n int) { // want recurse:"closes\\[0\\]"
	if n == 0 {
		tx.Commit()
		return
	}
	recurse(tx, n-1)
}

func Recursive(db *sql.DB) {
	tx, _ := db.Begin()
	recurse(tx, 3)
	db.Exec("after a recursive helper")
}

// ===== Where the transaction goes, it may end =====

// Stored into a field, or sent away, the transaction may be ended by code
// this analysis does not read.
type holder struct{ tx *sql.Tx }

func Stored(db *sql.DB, h *holder) {
	tx, _ := db.Begin()
	h.tx = tx
	db.Exec("after the transaction escaped")
}

func Sent(db *sql.DB, ch chan *sql.Tx) {
	tx, _ := db.Begin()
	ch <- tx
	db.Exec("after the transaction escaped")
}

// A function literal that ends the transaction, given away to be run later.
func Given(db *sql.DB, run func(func() error)) {
	tx, _ := db.Begin()
	run(func() error { return tx.Commit() })
	db.Exec("after the closure was given away")
}

// A function value whose body is unknown is taken to keep it open. Unknown
// runs it inside the transaction, so it is a helper of its own.
func Unknown(db *sql.DB, f func(*sql.Tx)) { // want Unknown:`^invokes\[p0, p1\(0\)\]$`
	tx, _ := db.Begin()
	f(tx)
	db.Exec("after an unknown function") // want `^db bypasses the transaction opened with Begin; use tx instead \[outer-handle\]$`
	tx.Commit()
}

// ===== Paths that end =====

// A path that ends in log.Fatal does not come back.
func Fatal(db *sql.DB) {
	tx, err := db.Begin()
	if err != nil {
		log.Fatal(err)
	}
	if _, err := tx.Exec("UPDATE accounts SET balance = 0"); err != nil {
		tx.Rollback()
		log.Fatal(err)
	}
	db.Exec("still inside") // want `^db bypasses the transaction opened with Begin; use tx instead \[outer-handle\]$`
	tx.Commit()
}

// A path that panics does not come back either.
func Panics(db *sql.DB) {
	tx, _ := db.Begin()
	if _, err := tx.Exec("UPDATE accounts SET balance = 0"); err != nil {
		tx.Rollback()
		panic(err)
	}
	db.Exec("still inside") // want `^db bypasses the transaction opened with Begin; use tx instead \[outer-handle\]$`
	tx.Commit()
}

// ===== The begin's error =====

// The error is a named result that a deferred literal reads, so it lives
// in memory. Its check right after the begin is still the begin's.
func NamedErr(db *sql.DB) (err error) {
	var tx *sql.Tx
	tx, err = db.Begin()
	defer func() {
		if err != nil && tx != nil {
			tx.Rollback()
		}
	}()
	if err != nil {
		db.Exec("INSERT INTO failures VALUES (1)")
		return err
	}
	db.Exec("inside") // want `^db bypasses the transaction opened with Begin; use tx instead \[outer-handle\]$`
	return tx.Commit()
}

// The begin's own error, checked later, is still its own.
func LaterOwnCheck(db *sql.DB) error {
	tx, err := db.Begin()
	n := 1
	if err != nil {
		db.Exec("INSERT INTO failures VALUES (1)")
		return err
	}
	db.Exec("inside", n) // want `^db bypasses the transaction opened with Begin; use tx instead \[outer-handle\]$`
	return tx.Commit()
}

// ===== Copies of the handle =====

// A copy of the handle is the handle.
func CopiedHandle(ctx context.Context, db *sql.DB) error {
	d := db
	tx, err := db.BeginTx(ctx, nil)
	if err != nil {
		return err
	}
	d.ExecContext(ctx, "INSERT INTO ledger VALUES (1)") // want `^d bypasses the transaction opened with BeginTx; use tx instead \[outer-handle\]$`
	return tx.Commit()
}

// ===== More ways a transaction ends =====

// A generic helper is read through its origin.
func endAny[T any](tx *sql.Tx, _ T) { tx.Commit() } // want endAny:"closes\\[0\\]"

func Generic(db *sql.DB) {
	tx, _ := db.Begin()
	endAny(tx, 1)
	db.Exec("after a generic helper")
}

// A method value of the transaction ends it when it is called.
func BoundCommit(db *sql.DB) {
	tx, _ := db.Begin()
	commit := tx.Commit
	db.Exec("before the call") // want `^db bypasses the transaction opened with Begin; use tx instead \[outer-handle\]$`
	commit()
	db.Exec("after the call")
}

// A literal that ends the transaction, kept in a field to run later.
type deferred struct{ fn func() error }

func Kept(db *sql.DB, d *deferred) {
	tx, _ := db.Begin()
	d.fn = func() error { return tx.Commit() }
	db.Exec("after the literal was kept")
}

// The variable's address, given away.
type pointing struct{ tx **sql.Tx }

func Address(db *sql.DB, p *pointing) {
	tx, _ := db.Begin()
	p.tx = &tx
	db.Exec("after the address was given away")
}

// A transaction kept in a variable that a literal captures and that is
// assigned again still ends where it is committed.
func ReassignedCaptured(db *sql.DB) error {
	tx, err := db.Begin()
	if err != nil {
		return err
	}
	defer func() { tx = nil }()
	tx.Commit()
	_, err = db.Exec("after the commit")
	return err
}

// A map insert gives the transaction away, as a field store does.
type sessions struct{ txs map[string]*sql.Tx }

func (s *sessions) Open(db *sql.DB, id string) error {
	tx, err := db.Begin()
	if err != nil {
		return err
	}
	s.txs[id] = tx
	_, err = db.Exec("after the transaction went away")
	return err
}

// A literal that ends the transaction but is never made ends nothing: it
// never runs.
func NeverMade(db *sql.DB) error {
	tx, err := db.Begin()
	if err != nil {
		return err
	}
	_ = func() { tx.Commit() }
	db.Exec("still inside") // want `^db bypasses the transaction opened with Begin; use tx instead \[outer-handle\]$`
	return tx.Commit()
}

// A deferred call inside a literal runs when the literal returns, while
// the transaction is open.
func DeferInLiteral(db *sql.DB) error {
	tx, err := db.Begin()
	if err != nil {
		return err
	}
	defer tx.Rollback()
	func() {
		defer db.Exec("inside the literal") // want `^db bypasses the transaction opened with Begin; use tx instead \[outer-handle\]$`
		tx.Exec("x")
	}()
	return tx.Commit()
}

// A captured handle assigned again inside the region holds another handle
// after it, so nothing about it is read in the region.
func ReassignedInRegion(db, other *sql.DB) error {
	tx, err := db.Begin()
	if err != nil {
		return err
	}
	db = other
	db.Exec("on the other handle")
	defer func() { _ = db }()
	return tx.Commit()
}

// Helpers that call each other end the transaction through either one,
// whichever is read first.
func cycleA(tx *sql.Tx, n int) error { // want cycleA:"closes\\[0\\]"
	if n > 0 {
		return cycleB(tx, n-1)
	}
	return nil
}

func cycleB(tx *sql.Tx, n int) error { // want cycleB:"closes\\[0\\]"
	if n > 0 {
		return cycleA(tx, n-1)
	}
	return tx.Commit()
}

func UseCycle(db *sql.DB) error {
	tx, err := db.Begin()
	if err != nil {
		return err
	}
	if err := cycleA(tx, 3); err != nil {
		return err
	}
	_, err = db.Exec("after the helpers")
	return err
}

// The same pair, with the helper that commits written first, so that it is
// read first.
func cycleCommits(tx *sql.Tx, n int) error { // want cycleCommits:"closes\\[0\\]"
	if n > 0 {
		return cyclePasses(tx, n-1)
	}
	return tx.Commit()
}

func cyclePasses(tx *sql.Tx, n int) error { // want cyclePasses:"closes\\[0\\]"
	if n > 0 {
		return cycleCommits(tx, n-1)
	}
	return nil
}

func UseCyclePasses(db *sql.DB) error {
	tx, err := db.Begin()
	if err != nil {
		return err
	}
	if err := cyclePasses(tx, 3); err != nil {
		return err
	}
	_, err = db.Exec("after the helpers")
	return err
}

// The begin's error is a named result read by a deferred literal, and a
// branch sits between the begin and its check. The check is still the
// begin's.
func NamedErrBranch(ctx context.Context, db *sql.DB, debug bool) (err error) {
	tx, err := db.BeginTx(ctx, nil)
	if debug {
		log.Println("begin")
	}
	if err != nil {
		db.ExecContext(ctx, "INSERT INTO failures VALUES (1)")
		return err
	}
	defer func() {
		if err != nil {
			tx.Rollback()
			return
		}
		err = tx.Commit()
	}()
	db.ExecContext(ctx, "inside") // want `^db bypasses the transaction opened with BeginTx; use tx instead \[outer-handle\]$`
	_, err = tx.ExecContext(ctx, "UPDATE accounts SET n = n + 1")
	return err
}

// When another error is stored on one path, the check is not the begin's.
func NamedErrOther(ctx context.Context, db *sql.DB, check func() error, strict bool) (err error) {
	tx, err := db.BeginTx(ctx, nil)
	if strict {
		err = check()
	}
	defer func() { _ = err }()
	if err != nil {
		db.ExecContext(ctx, "maybe inside") // want `^db bypasses the transaction opened with BeginTx; use tx instead \[outer-handle\]$`
		return err
	}
	return tx.Commit()
}

// The check of a named error inside a loop is still the begin's, when the
// loop stores no other error.
func NamedErrLoop(db *sql.DB, n int) (err error) {
	tx, err := db.Begin()
	defer func() { _ = err }()
	for range n {
		if err != nil {
			db.Exec("INSERT INTO failures VALUES (1)")
			return err
		}
	}
	return tx.Commit()
}

// A check of err in a loop sees the begin's error on the first iteration.
// Another error stored after it reaches the check around the loop only on
// paths where the begin failed already, so no path reaches the use with the
// transaction open (#261).
func LoopFailedOnly(db *sql.DB, more func() bool, next func() error) {
	tx, err := db.Begin()
	for more() {
		if err != nil {
			db.Exec("only where the begin failed")
			err = next()
		}
	}
	_ = tx.Commit()
}

// The same, with the error a named result that a deferred literal reads.
func LoopFailedOnlyNamed(db *sql.DB, more func() bool, next func() error) (err error) {
	tx, err := db.Begin()
	defer func() { _ = err }()
	for more() {
		if err != nil {
			db.Exec("only where the begin failed")
			err = next()
		}
	}
	return tx.Commit()
}

// Once the begin's error is seen nil, a later check in the loop sees only
// the other error, and the transaction is open where it is set.
func LoopOtherAfterCheck(db *sql.DB, more func() bool, next func() error) {
	tx, err := db.Begin()
	if err != nil {
		return
	}
	for more() {
		if err != nil {
			db.Exec("inside") // want `^db bypasses the transaction opened with Begin; use tx instead \[outer-handle\]$`
		}
		err = next()
	}
	_ = tx.Commit()
}

// The same, with the error a named result that a deferred literal reads.
func LoopOtherAfterCheckNamed(db *sql.DB, more func() bool, next func() error) (err error) {
	tx, err := db.Begin()
	defer func() { _ = err }()
	if err != nil {
		return err
	}
	for more() {
		if err != nil {
			db.Exec("inside") // want `^db bypasses the transaction opened with Begin; use tx instead \[outer-handle\]$`
		}
		err = next()
	}
	return tx.Commit()
}

// A check that sees the begin fail on one path leaves the paths where it
// sees another error. Here the transaction is open on all of them.
func FailedOnOnePath(db *sql.DB, strict bool, check func() error) {
	tx, err := db.Begin()
	if strict {
		err = check()
	}
	if err != nil {
		db.Exec("where check failed") // want `^db bypasses the transaction opened with Begin; use tx instead \[outer-handle\]$`
	}
	_ = tx.Commit()
}

// A path where the begin failed takes no part, so a failure that is only
// logged leaves the code after it inside.
func FailureLogged(db *sql.DB) {
	tx, err := db.Begin()
	if err != nil {
		log.Println(err)
	}
	db.Exec("after") // want `^db bypasses the transaction opened with Begin; use tx instead \[outer-handle\]$`
	_ = tx.Commit()
}

// A path that committed and then sees the begin's error set takes no part,
// so the path left is open.
func CommittedThenFailed(db *sql.DB, done bool, check func() error) {
	tx, err := db.Begin()
	if done {
		_ = tx.Commit()
	} else {
		err = check()
	}
	if err != nil {
		db.Exec("where check failed") // want `^db bypasses the transaction opened with Begin; use tx instead \[outer-handle\]$`
	}
	_ = tx.Rollback()
}

// database/sql gives a nil transaction only with an error, so the paths
// where tx is nil take no part, as those where err is set.
func FailedOrNilTx(db *sql.DB) {
	tx, err := db.Begin()
	if err != nil || tx == nil {
		db.Exec("only where the begin failed")
		return
	}
	db.Exec("after") // want `^db bypasses the transaction opened with Begin; use tx instead \[outer-handle\]$`
	_ = tx.Commit()
}

// The same, with tx checked first.
func NilTxOrFailed(db *sql.DB) {
	tx, err := db.Begin()
	if tx == nil || err != nil {
		db.Exec("only where the begin failed")
		return
	}
	db.Exec("after") // want `^db bypasses the transaction opened with Begin; use tx instead \[outer-handle\]$`
	_ = tx.Commit()
}

// The use under "tx != nil" stays inside.
func NotNilTx(db *sql.DB) {
	tx, _ := db.Begin()
	if tx != nil {
		db.Exec("inside") // want `^db bypasses the transaction opened with Begin; use tx instead \[outer-handle\]$`
	}
	_ = tx.Commit()
}

// A check may name nil first.
func NilFirst(db *sql.DB) {
	tx, err := db.Begin()
	if nil != err {
		db.Exec("only where the begin failed")
		return
	}
	_ = tx.Commit()
}

// A variable in memory stored on one path only, compared with nil while the
// transaction is open, is not the begin's error.
func StoredOnOnePath(db *sql.DB, retry bool) (err error) {
	var last error
	defer func() { _ = last }()
	tx, e := db.Begin()
	if e != nil {
		return e
	}
	if retry {
		last = errors.New("retry")
	}
	if last != nil {
		db.Exec("y") // want `^db bypasses the transaction opened with Begin; use tx instead \[outer-handle\]$`
	}
	return tx.Commit()
}

// A map insert keyed by the transaction gives it away too.
type registry struct{ active map[*sql.Tx]string }

func (r *registry) Open(db *sql.DB, id string) error {
	tx, err := db.Begin()
	if err != nil {
		return err
	}
	r.active[tx] = id
	_, err = db.Exec("after the transaction went away")
	return err
}

// So does a send inside a select.
func SelectSend(ctx context.Context, db *sql.DB, out chan<- *sql.Tx) error {
	tx, err := db.Begin()
	if err != nil {
		return err
	}
	select {
	case out <- tx:
	case <-ctx.Done():
		tx.Rollback()
		return ctx.Err()
	}
	_, err = db.Exec("after the send")
	return err
}

// A receive in a select gives nothing away.
func SelectReceive(ctx context.Context, db *sql.DB, in <-chan int) error {
	tx, err := db.Begin()
	if err != nil {
		return err
	}
	select {
	case <-in:
	case <-ctx.Done():
	}
	db.Exec("still inside") // want `^db bypasses the transaction opened with Begin; use tx instead \[outer-handle\]$`
	return tx.Commit()
}

// Not reported, and no crash: a value filled through a pointer method, then
// normalized by a call on itself, in a helper that takes a transaction.
func insertEvent(tx *sql.Tx, raw []byte) error {
	var ts time.Time
	if err := ts.UnmarshalText(raw); err != nil {
		return err
	}
	ts = ts.UTC()
	_, err := tx.Exec("INSERT INTO events (at) VALUES ($1)", ts)
	return err
}

func retry(f func() error) error { return f() }

// commitVia commits through a literal it gives to retry.
func commitVia(tx *sql.Tx) error { // want commitVia:"closes\\[0\\]"
	return retry(func() error { return tx.Commit() })
}

// Not reported: commitVia may have committed the transaction.
func CommitThroughRetry(db *sql.DB) error {
	tx, err := db.Begin()
	if err != nil {
		return err
	}
	if err := commitVia(tx); err != nil {
		return err
	}
	db.Exec("SELECT 1")
	return nil
}

// Not reported: require.Error returns only when the begin failed, so no
// transaction began where the test goes on.
func RequireBeginFails(t require.TestingT, db *sql.DB) {
	tx, err := db.Begin()
	require.Error(t, err)
	_ = tx
	db.Exec("SELECT 1")
}

// Not reported: the same through bound assertions.
func RequireBeginFailsBound(t require.TestingT, db *sql.DB) {
	req := require.New(t)
	tx, err := db.Begin()
	req.Error(err)
	_ = tx
	db.Exec("SELECT 1")
}

// NoError returns when the begin succeeded, so the transaction is open.
func RequireBeginSucceeds(t require.TestingT, db *sql.DB) {
	tx, err := db.Begin()
	require.NoError(t, err)
	db.Exec("SELECT 1") // want `^db bypasses the transaction opened with Begin; use tx instead \[outer-handle\]$`
	tx.Commit()
}

// Another error asserted is not the begin's.
func RequireOtherFails(t require.TestingT, db *sql.DB, other error) {
	tx, err := db.Begin()
	if err != nil {
		return
	}
	require.ErrorIs(t, other, err)
	db.Exec("SELECT 1") // want `^db bypasses the transaction opened with Begin; use tx instead \[outer-handle\]$`
	tx.Commit()
}

// t.Cleanup runs the rollback after the test returns, as a defer does, so
// the transaction is open after it.
func CleanupRollback(t *testing.T, db *sql.DB) {
	tx, err := db.Begin()
	if err != nil {
		t.Fatal(err)
	}
	t.Cleanup(func() { tx.Rollback() })
	db.Exec("SELECT 1") // want `^db bypasses the transaction opened with Begin; use tx instead \[outer-handle\]$`
}

// Not reported: a cleanup that uses the handle runs after the test.
func CleanupUsesHandle(t *testing.T, db *sql.DB) {
	tx, err := db.Begin()
	if err != nil {
		t.Fatal(err)
	}
	t.Cleanup(func() { db.Exec("DELETE FROM ledger") })
	tx.Commit()
}

func rollbackLater(t testing.TB, tx *sql.Tx) {
	t.Cleanup(func() { tx.Rollback() })
}

// The helper registers the rollback for after the test, so the transaction
// is open after it.
func CleanupInHelper(t *testing.T, db *sql.DB) {
	tx, err := db.Begin()
	if err != nil {
		t.Fatal(err)
	}
	rollbackLater(t, tx)
	db.Exec("SELECT 1") // want `^db bypasses the transaction opened with Begin; use tx instead \[outer-handle\]$`
}

func seedRow(db *sql.DB, id int) func() {
	db.Exec("INSERT INTO ledger VALUES ($1)", id)
	return func() { db.Exec("DELETE FROM ledger WHERE id = $1", id) }
}

// The call that makes the cleanup runs now, inside the transaction. Only
// the function it returns runs after the test. The same holds for a
// deferred call.
func CleanupOfACall(t *testing.T, db *sql.DB) {
	tx, err := db.Begin()
	if err != nil {
		t.Fatal(err)
	}
	defer tx.Rollback()
	t.Cleanup(seedRow(db, 1)) // want `^db bypasses the transaction opened with Begin; use tx instead \[outer-handle\]$`
	defer seedRow(db, 2)()    // want `^db bypasses the transaction opened with Begin; use tx instead \[outer-handle\]$`
	tx.Exec("UPDATE ledger SET x = 1")
}

// Not reported: a cleanup registered in a literal that runs in the region
// runs after the test too.
func CleanupInLiteral(t *testing.T, db *sql.DB) {
	tx, err := db.Begin()
	if err != nil {
		t.Fatal(err)
	}
	defer tx.Rollback()
	seed := func(id int) {
		tx.Exec("INSERT", id)
		t.Cleanup(func() { db.Exec("DELETE", id) })
	}
	seed(1)
	tx.Commit()
}

// Not reported: a batch loader commits every thousand rows and begins
// again. The commit on tx, which is either begin's, may end the first.
func BatchLoader(db *sql.DB, rows []string) error {
	tx, err := db.Begin()
	if err != nil {
		return err
	}
	for i, r := range rows {
		if _, err := tx.Exec("INSERT", r); err != nil {
			tx.Rollback()
			return err
		}
		if i%1000 == 999 {
			if err := tx.Commit(); err != nil {
				return err
			}
			tx, err = db.Begin()
			if err != nil {
				return err
			}
		}
	}
	return tx.Commit()
}

// dropOnCleanup uses db only after the test.
func dropOnCleanup(tb testing.TB, db *sql.DB, table string) {
	tb.Cleanup(func() {
		db.Exec("DROP TABLE " + table)
	})
}

// dropNow uses db at once.
func dropNow(tb testing.TB, db *sql.DB, table string) {
	db.Exec("DROP TABLE " + table)
}

// dropSoon uses db in a literal it runs at once.
func dropSoon(db *sql.DB, table string) {
	drop := func() { db.Exec("DROP TABLE " + table) }
	drop()
}

// dropDeferred uses db in a deferred literal, which runs when it returns.
func dropDeferred(db *sql.DB, table string) {
	defer func() { db.Exec("DROP TABLE " + table) }()
}

// cleanupSuite is a test suite whose helpers are methods.
type cleanupSuite struct{ t *testing.T }

func (s *cleanupSuite) dropOnCleanup(db *sql.DB, table string) {
	s.t.Cleanup(func() { db.Exec("DROP TABLE " + table) })
}

// dropModelOnCleanup is a generic helper.
func dropModelOnCleanup[T any](tb testing.TB, db *sql.DB) {
	tb.Cleanup(func() { db.Exec("DROP TABLE t") })
}

// Not reported: the helper only registers a cleanup with the pool, which
// runs after the test. A helper that uses the pool at once is reported.
func CleanupHelper(t *testing.T, db *sql.DB) {
	tx, err := db.Begin()
	if err != nil {
		t.Fatal(err)
	}
	tx.Exec("CREATE TABLE t (id int)")
	dropOnCleanup(t, db, "t")
	(&cleanupSuite{t: t}).dropOnCleanup(db, "s")
	dropModelOnCleanup[int](t, db)
	dropNow(t, db, "u")   // want `^db bypasses the transaction opened with Begin; use tx instead \[outer-handle\]$`
	dropSoon(db, "v")     // want `^db bypasses the transaction opened with Begin; use tx instead \[outer-handle\]$`
	dropDeferred(db, "w") // want `^db bypasses the transaction opened with Begin; use tx instead \[outer-handle\]$`
	tx.Commit()
}

type txKey struct{}

func countRows(tx *sql.Tx) int { return 0 }

// A context that carries the transaction, or a value a helper made from
// it, does not bind a statement on the pool to it.
func ContextCarriesTx(ctx context.Context, db *sql.DB) error {
	tx, err := db.BeginTx(ctx, nil)
	if err != nil {
		return err
	}
	ctx = context.WithValue(ctx, txKey{}, tx)
	db.ExecContext(ctx, "DELETE FROM t")            // want `^db bypasses the transaction opened with BeginTx; use tx instead \[outer-handle\]$`
	db.ExecContext(ctx, "SELECT $1", countRows(tx)) // want `^db bypasses the transaction opened with BeginTx; use tx instead \[outer-handle\]$`
	return tx.Commit()
}

// A literal of a type parameter whose core type is a struct, in a region.
func SaveGeneric[T ~struct{ ID int }](db *sql.DB, id int) (T, error) {
	tx, err := db.Begin()
	if err != nil {
		var zero T
		return zero, err
	}
	defer tx.Rollback()
	v := T{id}
	db.Exec("SELECT 1") // want `^db bypasses the transaction opened with Begin; use tx instead \[outer-handle\]$`
	return v, tx.Commit()
}
