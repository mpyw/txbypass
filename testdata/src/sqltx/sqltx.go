// Package sqltx covers outer-handle with database/sql's Begin and BeginTx,
// whose transaction is open until it is committed or rolled back.
package sqltx

import (
	"context"
	"database/sql"
	"errors"
	"strconv"
)

func use(...any) {}

// ===== Reported =====

// The handle is used between the begin and the commit.
func Transfer(ctx context.Context, db *sql.DB) error {
	tx, err := db.BeginTx(ctx, nil)
	if err != nil {
		return err
	}
	defer tx.Rollback()
	if _, err := tx.ExecContext(ctx, "UPDATE accounts SET balance = balance - 1"); err != nil {
		return err
	}
	if _, err := db.ExecContext(ctx, "INSERT INTO ledger VALUES (1)"); err != nil { // want `^db bypasses the transaction opened with BeginTx; use tx instead \[outer-handle\]$`
		return err
	}
	return tx.Commit()
}

// Begin, with no context.
func Plain(db *sql.DB) error {
	tx, err := db.Begin()
	if err != nil {
		return err
	}
	db.Exec("INSERT INTO ledger VALUES (1)") // want `^db bypasses the transaction opened with Begin; use tx instead \[outer-handle\]$`
	return tx.Commit()
}

// A connection begins one too.
func OnConn(ctx context.Context, conn *sql.Conn) error {
	tx, err := conn.BeginTx(ctx, nil)
	if err != nil {
		return err
	}
	// Not reported: the connection is the one the transaction runs on.
	conn.ExecContext(ctx, "INSERT INTO ledger VALUES (1)")
	return tx.Commit()
}

// A later error check is not the begin's: the transaction is open in it,
// until it is rolled back.
func LaterCheck(db *sql.DB) error {
	tx, err := db.Begin()
	if err != nil {
		return err
	}
	if _, err = tx.Exec("UPDATE accounts SET balance = 0"); err != nil {
		db.Exec("INSERT INTO failures VALUES (1)") // want `^db bypasses the transaction opened with Begin; use tx instead \[outer-handle\]$`
		tx.Rollback()
		db.Exec("INSERT INTO failures VALUES (2)")
		return err
	}
	return tx.Commit()
}

// A variable declaration begins one too.
func Declared(db *sql.DB) error {
	var tx, err = db.Begin()
	if err != nil {
		return err
	}
	db.Exec("INSERT INTO ledger VALUES (1)") // want `^db bypasses the transaction opened with Begin; use tx instead \[outer-handle\]$`
	return tx.Commit()
}

// The begin in an if's init, with its check.
func InIf(db *sql.DB) error {
	if tx, err := db.Begin(); err == nil {
		db.Exec("INSERT INTO ledger VALUES (1)") // want `^db bypasses the transaction opened with Begin; use tx instead \[outer-handle\]$`
		return tx.Commit()
	} else {
		db.Exec("INSERT INTO failures VALUES (1)")
		return err
	}
}

// A goroutine started while the transaction is open runs while it is open.
func Goroutine(db *sql.DB) error {
	tx, _ := db.Begin()
	go func() {
		db.Exec("INSERT INTO ledger VALUES (1)") // want `^db bypasses the transaction opened with Begin; use tx instead \[outer-handle\]$`
	}()
	return tx.Commit()
}

// A helper that takes the handle, as a query builder's Exec(db) does.
func Passed(db *sql.DB) error {
	tx, _ := db.Begin()
	use(db) // want `^db bypasses the transaction opened with Begin; use tx instead \[outer-handle\]$`
	return tx.Commit()
}

// A begin in a function literal belongs to the literal.
func Literal(db *sql.DB) {
	func() {
		tx, _ := db.Begin()
		db.Exec("INSERT INTO ledger VALUES (1)") // want `^db bypasses the transaction opened with Begin; use tx instead \[outer-handle\]$`
		tx.Commit()
	}()
}

// The transaction stays open through a loop that does not end it.
func Loop(db *sql.DB, ids []int) error {
	tx, _ := db.Begin()
	for _, id := range ids {
		db.Exec("DELETE FROM users WHERE id = ?", id) // want `^db bypasses the transaction opened with Begin; use tx instead \[outer-handle\]$`
	}
	return tx.Commit()
}

// ===== Not reported =====

// The branch on the begin's own error has no transaction.
func Failed(db *sql.DB) error {
	tx, err := db.Begin()
	if err != nil {
		db.Exec("INSERT INTO failures VALUES (1)")
		return err
	}
	return tx.Commit()
}

// After the commit, or a rollback, the handle is the only one left.
func After(db *sql.DB) error {
	tx, _ := db.Begin()
	tx.Exec("UPDATE accounts SET balance = 0")
	if err := tx.Commit(); err != nil {
		return err
	}
	_, err := db.Exec("INSERT INTO ledger VALUES (1)")
	return err
}

// A deferred call runs when the function returns, after the commit.
func Deferred(db *sql.DB) error {
	tx, _ := db.Begin()
	defer db.Exec("INSERT INTO audit VALUES (1)")
	return tx.Commit()
}

// A branch that might have committed leaves the code after it outside.
func Maybe(db *sql.DB, done bool) error {
	tx, _ := db.Begin()
	if done {
		tx.Commit()
	}
	db.Exec("INSERT INTO ledger VALUES (1)")
	return nil
}

// A loop that ends each transaction it begins.
func PerRow(db *sql.DB, ids []int) {
	for _, id := range ids {
		db.Exec("SELECT 1")
		tx, _ := db.Begin()
		tx.Exec("DELETE FROM users WHERE id = ?", id)
		tx.Commit()
	}
}

// A new assignment to the variable leaves the transaction it held open. It
// is never committed, so a statement on the handle still bypasses it.
func Reassigned(db *sql.DB, other *sql.Tx) {
	tx, _ := db.Begin()
	tx = other
	db.Exec("SELECT 1") // want `^db bypasses the transaction opened with Begin; use tx instead \[outer-handle\]$`
	use(tx)
}

// A function literal that commits does not run where it is written.
func LiteralCommit(db *sql.DB) error {
	tx, _ := db.Begin()
	commit := func() error { return tx.Commit() }
	tx.Exec("UPDATE accounts SET balance = 0")
	return commit()
}

// Before the begin, nothing is open.
func Before(db *sql.DB) error {
	db.Exec("SELECT 1")
	tx, err := db.Begin()
	if err != nil {
		return err
	}
	return tx.Commit()
}

// Code no path reaches is not read.
func Unreachable(db *sql.DB) error {
	tx, _ := db.Begin()
	return tx.Commit()
	db.Exec("SELECT 1")
	return nil
}

// A check right after the begin that is not of its error leaves the
// transaction open in both branches.
func OtherCheck(db *sql.DB, done bool) error {
	tx, err := db.Begin()
	if done {
		db.Exec("SELECT 1") // want `^db bypasses the transaction opened with Begin; use tx instead \[outer-handle\]$`
	}
	if err != nil {
		return err
	}
	return tx.Commit()
}

// A blank transaction is not kept, so there is nothing to bypass.
func Blank(db *sql.DB) {
	_, _ = db.Begin()
	db.Exec("SELECT 1")
}

// A begin assigned to a field is not followed.
type Unit struct{ tx *sql.Tx }

func (u *Unit) Start(db *sql.DB) {
	u.tx, _ = db.Begin()
	db.Exec("SELECT 1")
}

// A call that is not a begin, assigned the same way.
func NotBegin(db *sql.DB) error {
	conn, err := db.Conn(context.Background())
	db.Exec("SELECT 1")
	use(conn)
	return errors.Join(err)
}

// A function's results are not a begin.
func NotMethod(db *sql.DB) error {
	n, err := strconv.Atoi("1")
	db.Exec("SELECT 1")
	use(n)
	return err
}

// A variable declared without a value begins nothing.
func Zero(db *sql.DB) {
	var tx *sql.Tx
	db.Exec("SELECT 1")
	use(tx)
}

// Not reported: the pool's own settings and statistics. Exec is reported.
func PoolMetadata(db *sql.DB) error {
	tx, err := db.Begin()
	if err != nil {
		return err
	}
	_ = db.Stats()
	db.SetMaxOpenConns(10)
	db.Exec("SELECT 1") // want `^db bypasses the transaction opened with Begin; use tx instead \[outer-handle\]$`
	return tx.Commit()
}

// PoolStore keeps the pool beside the transaction it is bound to.
type PoolStore struct {
	db *sql.DB
	tx *sql.Tx
}

func newPoolStore(db *sql.DB, tx *sql.Tx) *PoolStore { return &PoolStore{db: db, tx: tx} }

// Not reported: a constructor that takes the transaction too keeps the
// pool beside it, as the composite literal does.
func (s *PoolStore) BeginCtor() (*PoolStore, error) {
	tx, err := s.db.Begin()
	if err != nil {
		return nil, err
	}
	return newPoolStore(s.db, tx), nil
}

func (s *PoolStore) BeginLit() (*PoolStore, error) {
	tx, err := s.db.Begin()
	if err != nil {
		return nil, err
	}
	return &PoolStore{db: s.db, tx: tx}, nil
}

func auditPool(db *sql.DB) {}

// A call that takes the pool alone is still a use.
func (s *PoolStore) BeginAudit() error {
	tx, err := s.db.Begin()
	if err != nil {
		return err
	}
	auditPool(s.db) // want `^s\.db bypasses the transaction opened with Begin; use tx instead \[outer-handle\]$`
	return tx.Commit()
}

// Manager is a repository built with a literal.
type Manager struct{ DB *sql.DB }

func (m *Manager) CreateWithTx(tx *sql.Tx, name string) error {
	_, err := tx.Exec("INSERT", name)
	return err
}

func (m *Manager) Count() int { return 0 }

// Not reported: the repository built on the pool is given the transaction
// before it runs, as one a constructor builds is.
func LiteralRepository(db *sql.DB) error {
	tx, err := db.Begin()
	if err != nil {
		return err
	}
	defer tx.Rollback()
	m := &Manager{DB: db}
	if err := m.CreateWithTx(tx, "a"); err != nil {
		return err
	}
	if err := (&Manager{DB: db}).CreateWithTx(tx, "b"); err != nil {
		return err
	}
	return tx.Commit()
}

// A repository on the pool that is never given the transaction is a use.
func LiteralRepositoryAlone(db *sql.DB) error {
	tx, err := db.Begin()
	if err != nil {
		return err
	}
	defer tx.Rollback()
	m := &Manager{DB: db} // want `^db bypasses the transaction opened with Begin; use tx instead \[outer-handle\]$`
	_ = m.Count()
	return tx.Commit()
}

// A repository on the pool that is given the transaction once, and used on
// its own once more, is a use.
func LiteralRepositoryMixed(db *sql.DB) error {
	tx, err := db.Begin()
	if err != nil {
		return err
	}
	defer tx.Rollback()
	m := &Manager{DB: db} // want `^db bypasses the transaction opened with Begin; use tx instead \[outer-handle\]$`
	if err := m.CreateWithTx(tx, "a"); err != nil {
		return err
	}
	_ = m.Count()
	return tx.Commit()
}

// No crash: the repository copied back and forth between two variables
// that a literal captures.
func LiteralRepositoryCopied(db *sql.DB) error {
	tx, err := db.Begin()
	if err != nil {
		return err
	}
	defer tx.Rollback()
	m := &Manager{DB: db}
	orig := m
	m = orig
	defer func() { _, _ = m, orig }()
	if err := m.CreateWithTx(tx, "a"); err != nil {
		return err
	}
	return tx.Commit()
}

// The pool read through the literal's field, or the literal kept in memory
// and used without the transaction, is a use.
func LiteralRepositoryReadField(db *sql.DB) error {
	tx, err := db.Begin()
	if err != nil {
		return err
	}
	defer tx.Rollback()
	m := &Manager{DB: db} // want `^db bypasses the transaction opened with Begin; use tx instead \[outer-handle\]$`
	if err := m.CreateWithTx(tx, "a"); err != nil {
		return err
	}
	_ = m.DB.Ping()
	k := &Manager{DB: db} // want `^db bypasses the transaction opened with Begin; use tx instead \[outer-handle\]$`
	defer func() { _ = k.Count() }()
	if err := k.CreateWithTx(tx, "b"); err != nil {
		return err
	}
	return tx.Commit()
}

var kept *Manager

// No crash: a repository kept in a package-level variable can be read
// anywhere, so it is a use, given the transaction or not (#250).
func LiteralRepositoryGlobal(db *sql.DB) error {
	tx, err := db.Begin()
	if err != nil {
		return err
	}
	defer tx.Rollback()
	m := &Manager{DB: db} // want `^db bypasses the transaction opened with Begin; use tx instead \[outer-handle\]$`
	kept = m
	if err := m.CreateWithTx(tx, "a"); err != nil {
		return err
	}
	return tx.Commit()
}

type managerHolder struct{ m *Manager }

// A repository kept in a field and used through another address of the
// field is a use (#251).
func LiteralRepositoryField(db *sql.DB) error {
	tx, err := db.Begin()
	if err != nil {
		return err
	}
	defer tx.Rollback()
	var h managerHolder
	m := &Manager{DB: db} // want `^db bypasses the transaction opened with Begin; use tx instead \[outer-handle\]$`
	h.m = m
	_ = h.m.Count()
	if err := m.CreateWithTx(tx, "a"); err != nil {
		return err
	}
	return tx.Commit()
}

// A repository used through a pointer to its variable, kept in memory, is a
// use (#251).
func LiteralRepositoryPointer(db *sql.DB) error {
	tx, err := db.Begin()
	if err != nil {
		return err
	}
	defer tx.Rollback()
	m := &Manager{DB: db} // want `^db bypasses the transaction opened with Begin; use tx instead \[outer-handle\]$`
	p := &m
	func() { _ = p }()
	_ = (*p).Count()
	if err := m.CreateWithTx(tx, "a"); err != nil {
		return err
	}
	return tx.Commit()
}

// A repository a literal writes to the variable it captures, and the
// function uses after, is a use (#251).
func LiteralRepositoryCaptured(db *sql.DB) error {
	tx, err := db.Begin()
	if err != nil {
		return err
	}
	defer tx.Rollback()
	var m *Manager
	func() {
		m = &Manager{DB: db} // want `^db bypasses the transaction opened with Begin; use tx instead \[outer-handle\]$`
		_ = m.CreateWithTx(tx, "a")
	}()
	_ = m.Count()
	return tx.Commit()
}

// Not reported: the literal writes the repository to the variable it
// captures, and the function only gives it the transaction.
func LiteralRepositoryCapturedBound(db *sql.DB) error {
	tx, err := db.Begin()
	if err != nil {
		return err
	}
	defer tx.Rollback()
	var m *Manager
	func() {
		m = &Manager{DB: db}
	}()
	if err := m.CreateWithTx(tx, "a"); err != nil {
		return err
	}
	return tx.Commit()
}
