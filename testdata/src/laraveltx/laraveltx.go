// Package laraveltx covers outer-context and outer-handle with Laravel for Go.
package laraveltx

import (
	"context"

	"go.laravel.com/db"
	"go.laravel.com/web"
)

const audit = "insert into audits (note) values ('paid')"

func save(ctx context.Context) error { return nil }

func Transaction(ctx context.Context) error {
	return db.Transaction(ctx, func(tx context.Context) error {
		if _, err := db.Exec(ctx, audit); err != nil { // want `^ctx bypasses the transaction opened with db\.Transaction; use tx instead \[outer-context\]$`
			return err
		}
		_, err := db.Select[int](ctx, "select 1") // want `^ctx bypasses the transaction opened with db\.Transaction; use tx instead \[outer-context\]$`
		if err != nil {
			return err
		}
		return save(tx)
	})
}

func Shadowed(ctx context.Context) error {
	return db.Transaction(ctx, func(ctx context.Context) error {
		_, err := db.Exec(ctx, audit)
		return err
	})
}

func Value(ctx context.Context) (int, error) {
	return db.TransactionValue(ctx, func(tx context.Context) (int, error) {
		return 1, save(ctx) // want `^ctx bypasses the transaction opened with db\.TransactionValue; use tx instead \[outer-context\]$`
	})
}

// The type argument may be written.
func ValueOf(ctx context.Context) (int, error) {
	return db.TransactionValue[int](ctx, func(tx context.Context) (int, error) {
		return 1, save(ctx) // want `^ctx bypasses the transaction opened with db\.TransactionValue; use tx instead \[outer-context\]$`
	})
}

func WithAttempts(ctx context.Context) error {
	return db.TransactionWithAttempts(ctx, 3, func(tx context.Context) error {
		return save(ctx) // want `^ctx bypasses the transaction opened with db\.TransactionWithAttempts; use tx instead \[outer-context\]$`
	})
}

func ValueWithAttempts(ctx context.Context) (int, error) {
	return db.TransactionValueWithAttempts(ctx, 3, func(tx context.Context) (int, error) {
		return 1, save(ctx) // want `^ctx bypasses the transaction opened with db\.TransactionValueWithAttempts; use tx instead \[outer-context\]$`
	})
}

// A handler gives its request, which is a context. The request's own methods
// run no statement.
func Handler(r *web.Request) error {
	return db.Transaction(r, func(ctx context.Context) error {
		_, err := db.Exec(ctx, audit, r.Input("note"), r.PathValue("id"), r.URL.Path)
		if err != nil {
			return err
		}
		_ = web.Capture(r, ctx)
		if err := save(r.Context()); err != nil { // want `^r bypasses the transaction opened with db\.Transaction; use ctx instead \[outer-context\]$`
			return err
		}
		return save(r) // want `^r bypasses the transaction opened with db\.Transaction; use ctx instead \[outer-context\]$`
	})
}

// Not reported: db.Outside says that its queries run outside the transaction.
func Outside(ctx context.Context) error {
	return db.Transaction(ctx, func(tx context.Context) error {
		if _, err := db.Exec(db.Outside(ctx), audit); err != nil {
			return err
		}
		kept := db.Outside(ctx)
		if err := save(kept); err != nil {
			return err
		}
		return save(db.Outside(tx))
	})
}

// The other functions that make a context of one keep it outside.
func Derived(ctx context.Context) error {
	return db.Transaction(ctx, func(tx context.Context) error {
		if err := save(db.Concurrent(ctx)); err != nil { // want `^ctx bypasses the transaction opened with db\.Transaction; use tx instead \[outer-context\]$`
			return err
		}
		if err := save(db.Connection(ctx, "reporting")); err != nil { // want `^ctx bypasses the transaction opened with db\.Transaction; use tx instead \[outer-context\]$`
			return err
		}
		return db.AfterCommit(ctx, save) // want `^ctx bypasses the transaction opened with db\.Transaction; use tx instead \[outer-context\]$`
	})
}

// A nested transaction holds the connection until it ends. A query with the
// context of the outer callback fails with db.ErrSavepointOpen.
func Nested(ctx context.Context) error {
	return db.Transaction(ctx, func(outer context.Context) error {
		return db.Transaction(outer, func(inner context.Context) error {
			if err := save(outer); err != nil { // want `^outer bypasses the transaction opened with db\.Transaction; use inner instead \[outer-context\]$`
				return err
			}
			return save(ctx) // want `^ctx bypasses the transaction opened with db\.Transaction; use outer instead \[outer-context\]$`
		})
	})
}

// A nested transaction opened with the outermost context is another one, on
// the pool.
func NestedOutside(ctx context.Context) error {
	return db.Transaction(ctx, func(tx context.Context) error {
		return db.Transaction(ctx, save) // want `^ctx bypasses the transaction opened with db\.Transaction; use tx instead \[outer-context\]$`
	})
}

// inTx opens the transaction, and carries it in the callback's context.
//
//txbypass:invokes
func inTx(ctx context.Context, fn func(ctx context.Context) error) error { // want inTx:"invokes\\[p0, p1\\(0\\), context\\]"
	return db.Transaction(ctx, fn)
}

func Helper(ctx context.Context) error {
	return inTx(ctx, func(tx context.Context) error {
		return save(ctx) // want `^ctx bypasses the transaction opened with laraveltx\.inTx; use tx instead \[outer-context\]$`
	})
}

func Begin(ctx context.Context, conn *db.DB) error {
	tx, err := conn.Begin(ctx)
	if err != nil {
		return err
	}
	defer tx.Rollback(ctx)
	if _, err := conn.Exec(ctx, audit); err != nil { // want `^conn bypasses the transaction opened with Begin; use tx instead \[outer-handle\]$`
		return err
	}
	if err := save(conn.Context(ctx)); err != nil { // want `^conn bypasses the transaction opened with Begin; use tx instead \[outer-handle\]$`
		return err
	}
	if err := save(tx.Context(ctx)); err != nil {
		return err
	}
	if err := tx.Commit(ctx); err != nil {
		return err
	}
	_, err = conn.Exec(ctx, audit)
	return err
}

// db.From gives the connection of a context.
func From(ctx context.Context) error {
	conn := db.From(ctx)
	tx, err := conn.Begin(ctx)
	if err != nil {
		return err
	}
	if _, err := conn.Exec(ctx, audit); err != nil { // want `^conn bypasses the transaction opened with Begin; use tx instead \[outer-handle\]$`
		return err
	}
	return tx.Commit(ctx)
}

// Not reported: a savepoint runs on the transaction's connection, and the
// transaction may be rolled back while one is open.
func Savepoint(ctx context.Context, conn *db.DB) error {
	tx, err := conn.Begin(ctx)
	if err != nil {
		return err
	}
	savepoint, err := tx.Begin(ctx)
	if err != nil {
		return err
	}
	if _, err := savepoint.Exec(ctx, audit); err != nil {
		return tx.Rollback(ctx)
	}
	if err := savepoint.Rollback(ctx); err != nil {
		return err
	}
	return tx.Commit(ctx)
}
