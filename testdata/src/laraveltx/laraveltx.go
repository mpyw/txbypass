// Package laraveltx covers outer-context and outer-handle with Laravel Go.
package laraveltx

import (
	"context"

	"go.laravel.com"
	"go.laravel.com/db"
	"go.laravel.com/view"
	"go.laravel.com/web"
)

const audit = "insert into audits (note) values ('paid')"

func save(ctx context.Context) error { return nil }

// address takes the request as itself.
func address(r *web.Request) string { return r.IP() }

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
		_, err := db.Exec(ctx, audit, r.IP(), r.PathValue("id"), r.URL.Path, address(r))
		if err != nil {
			return err
		}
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

// Not reported: a context made from the outer one, given to db.Outside.
func OutsideMade(r *web.Request) error {
	return db.Transaction(r, func(ctx context.Context) error {
		if err := save(db.Outside(r.Context())); err != nil {
			return err
		}
		if err := save(db.Outside((context.WithoutCancel(r)))); err != nil {
			return err
		}
		return save(context.WithoutCancel(r)) // want `^r bypasses the transaction opened with db\.Transaction; use ctx instead \[outer-context\]$`
	})
}

// A call whose result is no context runs with the outer one, whatever becomes
// of the result.
func OutsideArgument(ctx context.Context, pick func(error) context.Context) error {
	return db.Transaction(ctx, func(tx context.Context) error {
		return save(db.Outside(pick(save(ctx)))) // want `^ctx bypasses the transaction opened with db\.Transaction; use tx instead \[outer-context\]$`
	})
}

// Not reported: work that runs once the transaction has committed. The
// callback's context belongs to the transaction, which has ended then.
func AfterCommit(r *web.Request) error {
	return db.Transaction(r, func(ctx context.Context) error {
		laravel.Background(ctx, func(context.Context) error { return save(r) })
		r.Background(func(context.Context) error { return save(r) })
		return db.AfterCommit(ctx, func(context.Context) error { return save(r) })
	})
}

// Not reported: the same, named first in a local that nothing else uses.
func AfterCommitNamed(r *web.Request) error {
	return db.Transaction(r, func(ctx context.Context) error {
		send := func(context.Context) error { return save(r) }
		return db.AfterCommit(ctx, send)
	})
}

// A local that the callback also calls runs inside it.
func AfterCommitCalled(r *web.Request) error {
	return db.Transaction(r, func(ctx context.Context) error {
		send := func(context.Context) error { return save(r) } // want `^r bypasses the transaction opened with db\.Transaction; use ctx instead \[outer-context\]$`
		if err := send(ctx); err != nil {
			return err
		}
		return db.AfterCommit(ctx, send)
	})
}

// Not reported: the same after a begin.
func AfterCommitBegin(ctx context.Context, conn *db.DB) error {
	tx, err := conn.Begin(ctx)
	if err != nil {
		return err
	}
	err = db.AfterCommit(tx.Context(ctx), func(ctx context.Context) error {
		_, err := conn.Exec(ctx, audit)
		return err
	})
	if err != nil {
		return err
	}
	return tx.Commit(ctx)
}

// A call among the arguments runs where it stands.
func AfterCommitMade(r *web.Request, make func(ctx context.Context) func(context.Context) error) error {
	return db.Transaction(r, func(ctx context.Context) error {
		return db.AfterCommit(ctx, make(r)) // want `^r bypasses the transaction opened with db\.Transaction; use ctx instead \[outer-context\]$`
	})
}

// The arguments may be one call with several results.
func AfterCommitTuple(r *web.Request, args func() (context.Context, func(context.Context) error)) error {
	return db.Transaction(r, func(ctx context.Context) error {
		return db.AfterCommit(args())
	})
}

// Not reported: a view needs the request itself for csrfField, which fails
// with the callback's context.
func TakesRequest(r *web.Request) error {
	return db.Transaction(r, func(ctx context.Context) error {
		page, err := view.Render(r, "invoice", nil)
		if err != nil {
			return err
		}
		_, err = db.Exec(ctx, audit, page)
		return err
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
			return save(ctx) // want `^ctx bypasses the transaction opened with db\.Transaction; use inner instead \[outer-context\]$`
		})
	})
}

func NestedValue(ctx context.Context) error {
	return db.Transaction(ctx, func(outer context.Context) error {
		_, err := db.TransactionValue(outer, func(inner context.Context) (int, error) {
			return 1, save(outer) // want `^outer bypasses the transaction opened with db\.TransactionValue; use inner instead \[outer-context\]$`
		})
		return err
	})
}

func NestedWithAttempts(ctx context.Context) error {
	return db.Transaction(ctx, func(outer context.Context) error {
		return db.TransactionWithAttempts(outer, 3, func(context.Context) error {
			if err := save(ctx); err != nil { // want `^ctx bypasses the transaction opened with db\.Transaction; name the callback's context parameter and use it instead \[outer-context\]$`
				return err
			}
			return save(outer) // want `^outer bypasses the transaction opened with db\.TransactionWithAttempts; name the callback's context parameter and use it instead \[outer-context\]$`
		})
	})
}

func NestedValueWithAttempts(ctx context.Context) error {
	return db.Transaction(ctx, func(outer context.Context) error {
		_, err := db.TransactionValueWithAttempts(outer, 3, func(inner context.Context) (int, error) {
			return 1, save(outer) // want `^outer bypasses the transaction opened with db\.TransactionValueWithAttempts; use inner instead \[outer-context\]$`
		})
		return err
	})
}

// A nested transaction on another database is no part of the transaction, so
// its context is no fix. Neither is the one of a transaction opened outside.
func NestedElsewhere(r *web.Request) error {
	return db.Transaction(r, func(ctx context.Context) error {
		err := db.Transaction(db.Connection(ctx, "reporting"), func(reporting context.Context) error {
			return save(r) // want `^r bypasses the transaction opened with db\.Transaction; use ctx instead \[outer-context\]$`
		})
		if err != nil {
			return err
		}
		return db.Transaction(db.Outside(ctx), func(outside context.Context) error {
			return db.Transaction(outside, func(context.Context) error {
				return save(r) // want `^r bypasses the transaction opened with db\.Transaction; use ctx instead \[outer-context\]$`
			})
		})
	})
}

func NestedThrice(ctx context.Context) error {
	return db.Transaction(ctx, func(first context.Context) error {
		return db.Transaction(first, func(second context.Context) error {
			return db.Transaction((second), func(third context.Context) error {
				if err := save(first); err != nil { // want `^first bypasses the transaction opened with db\.Transaction; use third instead \[outer-context\]$`
					return err
				}
				return save(ctx) // want `^ctx bypasses the transaction opened with db\.Transaction; use third instead \[outer-context\]$`
			})
		})
	})
}

func NestedHelper(ctx context.Context) error {
	return inTx(ctx, func(outer context.Context) error {
		return inTx(outer, func(inner context.Context) error {
			return save(ctx) // want `^ctx bypasses the transaction opened with laraveltx\.inTx; use inner instead \[outer-context\]$`
		})
	})
}

// A literal that no transaction runs is read as part of the callback around it.
func NestedLiteral(ctx context.Context, each func(func() error) error) error {
	return db.Transaction(ctx, func(tx context.Context) error {
		run := func() error { return save(ctx) } // want `^ctx bypasses the transaction opened with db\.Transaction; use tx instead \[outer-context\]$`
		if err := run(); err != nil {
			return err
		}
		return each(func() error { return save(ctx) }) // want `^ctx bypasses the transaction opened with db\.Transaction; use tx instead \[outer-context\]$`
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
// outermost transaction may be rolled back while one is open.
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
