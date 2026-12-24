package laraveltx

import (
	"context"
	"net/http"

	"go.laravel.com/db"
	"go.laravel.com/web"
)

type key struct{}

// forget takes the request as itself.
func forget(r *web.Request) {}

// Not reported: the request carries the callback's context (issue #278).
func Request(r *web.Request) error {
	return db.Transaction(r, func(ctx context.Context) error {
		r := r.WithContext(ctx)
		if err := save(r.Context()); err != nil {
			return err
		}
		if err := save(r.Request.Context()); err != nil {
			return err
		}
		return save(r)
	})
}

// Not reported: the same, with no variable.
func RequestInline(r *web.Request) error {
	return db.Transaction(r, func(ctx context.Context) error {
		return save(r.WithContext(ctx))
	})
}

// The outer request stays outside, beside one that carries the transaction.
func RequestNamed(r *web.Request) error {
	return db.Transaction(r, func(ctx context.Context) error {
		tr := r.WithContext(ctx)
		defer forget(tr)
		if err := save(r); err != nil { // want `^r bypasses the transaction opened with db\.Transaction; use ctx instead \[outer-context\]$`
			return err
		}
		return save(tr)
	})
}

// A request made with the outer context is outside.
func RequestOutside(r *web.Request) error {
	return db.Transaction(r, func(ctx context.Context) error {
		if err := save(r.WithContext(r)); err != nil { // want `^r bypasses the transaction opened with db\.Transaction; use ctx instead \[outer-context\]$`
			return err
		}
		if err := save(r.WithContext(r.Context())); err != nil { // want `^r bypasses the transaction opened with db\.Transaction; use ctx instead \[outer-context\]$`
			return err
		}
		_ = r.WithContext(r).Value(key{}) // want `^r bypasses the transaction opened with db\.Transaction; use ctx instead \[outer-context\]$`
		own := r.WithContext(r)           // want `^r bypasses the transaction opened with db\.Transaction; use ctx instead \[outer-context\]$`
		return save(own)                  // want `^own bypasses the transaction opened with db\.Transaction; use ctx instead \[outer-context\]$`
	})
}

// The context given is what is outside, not the request.
func RequestOfOuter(ctx context.Context, r *web.Request) error {
	return db.Transaction(ctx, func(tx context.Context) error {
		return save(r.WithContext(ctx)) // want `^ctx bypasses the transaction opened with db\.Transaction; use tx instead \[outer-context\]$`
	})
}

// Not reported: nothing here says that the other context is outside.
func RequestOfOther(other context.Context, r *web.Request) error {
	return db.Transaction(r, func(ctx context.Context) error {
		return save(r.WithContext(other))
	})
}

// A request made before the transaction carries the context the transaction
// was opened with.
func RequestBefore(ctx context.Context, r *web.Request) error {
	made := r.WithContext(ctx)
	return db.Transaction(made, func(tx context.Context) error {
		if err := save(made); err != nil { // want `^made bypasses the transaction opened with db\.Transaction; use tx instead \[outer-context\]$`
			return err
		}
		return save(ctx) // want `^ctx bypasses the transaction opened with db\.Transaction; use tx instead \[outer-context\]$`
	})
}

// Not reported: save(r). The transaction was opened with another context,
// made from r.
func RequestBeforeDerived(r *web.Request) error {
	made := r.WithContext(context.WithValue(r, key{}, 1))
	return db.Transaction(made, func(tx context.Context) error {
		if err := save(made); err != nil { // want `^made bypasses the transaction opened with db\.Transaction; use tx instead \[outer-context\]$`
			return err
		}
		return save(r)
	})
}

// A nested transaction opened with a request that carries the outer one is
// part of it.
func RequestNested(r *web.Request) error {
	return db.Transaction(r, func(ctx context.Context) error {
		tr := r.WithContext(ctx)
		return db.Transaction(tr, func(inner context.Context) error {
			if err := save(r); err != nil { // want `^r bypasses the transaction opened with db\.Transaction; use inner instead \[outer-context\]$`
				return err
			}
			if err := save(ctx); err != nil { // want `^ctx bypasses the transaction opened with db\.Transaction; use inner instead \[outer-context\]$`
				return err
			}
			if err := save(tr); err != nil { // want `^tr bypasses the transaction opened with db\.Transaction; use inner instead \[outer-context\]$`
				return err
			}
			return save(tr.WithContext(inner))
		})
	})
}

// WithHTTP gives the context of the request it is given.
func RequestHTTP(r *web.Request, req *http.Request) error {
	return db.Transaction(r, func(ctx context.Context) error {
		if err := save(r.WithHTTP(r.Request.WithContext(ctx))); err != nil {
			return err
		}
		if err := save(r.WithHTTP(req.WithContext(r))); err != nil { // want `^r bypasses the transaction opened with db\.Transaction; use ctx instead \[outer-context\]$`
			return err
		}
		if err := save(r.WithHTTP(req)); err != nil {
			return err
		}
		// Not reported, though it is outside: r.Request is a field of r, not
		// a context.
		return save(r.WithHTTP(r.Request))
	})
}

// Not reported: the *http.Request carries the callback's context too.
func RequestStandard(r *web.Request) error {
	return db.Transaction(r, func(ctx context.Context) error {
		if err := save(r.Request.WithContext(ctx).Context()); err != nil {
			return err
		}
		return save(r.Clone(ctx).Context())
	})
}

// Not reported: db.Outside is given a request made of the outer context.
func RequestMeantOutside(r *web.Request) error {
	return db.Transaction(r, func(ctx context.Context) error {
		return save(db.Outside(r.WithContext(r)))
	})
}

// unit is a context that holds a connection.
type unit struct {
	context.Context
	conn *db.DB
}

func (u *unit) WithContext(ctx context.Context) *unit { return &unit{ctx, u.conn} }

// As a handle, u.WithContext(ctx) is u: it holds the same connection.
func ContextOfHandle(ctx context.Context, u *unit) error {
	tx, err := u.conn.Begin(ctx)
	if err != nil {
		return err
	}
	if _, err := u.WithContext(ctx).conn.Exec(ctx, audit); err != nil { // want `^u\.conn bypasses the transaction opened with Begin; use tx instead \[outer-handle\]$`
		return err
	}
	return tx.Commit(ctx)
}
