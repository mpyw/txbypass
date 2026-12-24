package laraveltx

import (
	"context"
	"io"

	"go.laravel.com"
	"go.laravel.com/db"
	"go.laravel.com/inertia"
	"go.laravel.com/web"
)

// Not reported: work that runs when the request finishes, or after its
// response. The transaction has ended by then, so ctx fails there (issue #281).
func Later(r *web.Request) error {
	return db.Transaction(r, func(ctx context.Context) error {
		laravel.OnFinish(ctx, func(context.Context) error { return save(r) })
		laravel.OnFinishFor(ctx, "flush", func(context.Context) error { return save(r) })
		r.AfterResponse(func() { _ = save(r) })
		return save(ctx)
	})
}

// Not reported: a method expression takes the request as its first argument.
func LaterMethodExpr(r *web.Request) error {
	return db.Transaction(r, func(ctx context.Context) error {
		(*web.Request).AfterResponse(r, func() { _ = save(r) })
		return save(ctx)
	})
}

// The arguments beside the function are read where they stand.
func LaterArguments(r *web.Request) error {
	return db.Transaction(r, func(ctx context.Context) error {
		laravel.OnFinish(r, func(context.Context) error { return nil }) // want `^r bypasses the transaction opened with db\.Transaction; use ctx instead \[outer-context\]$`
		return save(ctx)
	})
}

// Not reported: the same after a begin.
func LaterBegin(ctx context.Context, conn *db.DB, r *web.Request) error {
	tx, err := conn.Begin(ctx)
	if err != nil {
		return err
	}
	r.AfterResponse(func() { _, _ = conn.Exec(context.WithoutCancel(r), audit) })
	(*web.Request).AfterResponse(r, func() { _, _ = conn.Exec(context.WithoutCancel(r), audit) })
	return tx.Commit(ctx)
}

// Not reported: the body of a response is made after the handler has returned.
func Response(r *web.Request) (res []*web.Response, err error) {
	err = db.Transaction(r, func(ctx context.Context) error {
		res = append(res,
			web.Stream(func(io.Writer) error { return save(r) }),
			web.StreamDownload("a.csv", func(io.Writer) error { return save(r) }),
			web.StreamEvents(func(func(web.Event) error) error { return save(r) }),
			web.StreamJSON(func(yield func(int, error) bool) { yield(1, save(r)) }),
			web.Events(func(yield func(web.Event) bool) { _ = save(r) }),
			new(web.Response).Then(func(*web.Request, *web.Response) error { return save(r) }),
		)
		return save(ctx)
	})
	return res, err
}

// Not reported: the props of a page are made when it renders.
func Props(r *web.Request) (props []*inertia.Prop, err error) {
	count := func(context.Context) (int, error) { return 1, nil }
	err = db.Transaction(r, func(ctx context.Context) error {
		props = append(props,
			inertia.Lazy(func(context.Context) (int, error) { return 1, save(r) }),
			inertia.Optional(func(context.Context) (int, error) { return 1, save(r) }),
			inertia.Defer(func(context.Context) (int, error) { return 1, save(r) }, "slow"),
			inertia.Lazy(count),
		)
		return save(ctx)
	})
	return props, err
}
