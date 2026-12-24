package trmtx

import (
	"context"
	"fmt"
	"net/http"
	"time"

	"gorm.io/gorm"

	"github.com/avito-tech/go-transaction-manager/trm/v2/manager"
)

// logger is made with a context, and is none.
type logger struct{ ctx context.Context }

func (l *logger) WithContext(ctx context.Context) *logger { return &logger{ctx} }
func (l *logger) WithRequest(req *http.Request) *logger   { return &logger{req.Context()} }
func (l *logger) Info(msg string)                         {}
func (l *logger) Value(key any) any                       { return nil }
func (l *logger) Context() context.Context                { return l.ctx }

// leveled is the interface of such a logger.
type leveled interface {
	WithContext(ctx context.Context) leveled
	Info(msg string)
}

// printer is a function made with a context.
type printer func(msg string)

func (p printer) WithContext(ctx context.Context) printer { return p }

// Not reported: each value carries the outer context, and is none.
func Carriers(ctx context.Context, m *manager.Manager, base *http.Request, g *gorm.DB, root *logger, named leveled, print printer) error {
	req := base.WithContext(ctx)
	q := g.WithContext(ctx)
	l := root.WithContext(ctx)
	i := named.WithContext(ctx)
	p := print.WithContext(ctx)
	return m.Do(ctx, func(tx context.Context) error {
		if req != nil && q == nil && l == nil && i == nil {
			return nil
		}
		fmt.Println(req, l, l.WithRequest(req), i)
		l.Info("x")
		_ = l.Value("x")
		i.Info("x")
		p("x")
		return save(tx)
	})
}

// The context a carrier gives back is the outer one.
func CarrierGivesBack(ctx context.Context, m *manager.Manager, base *http.Request, root *logger) error {
	req := base.WithContext(ctx)
	l := root.WithContext(ctx)
	return m.Do(ctx, func(tx context.Context) error {
		if err := save(l.Context()); err != nil { // want `^l bypasses the transaction opened with Do; use tx instead \[outer-context\]$`
			return err
		}
		return save(req.Context()) // want `^req bypasses the transaction opened with Do; use tx instead \[outer-context\]$`
	})
}

// A carrier made inside with the outer context is given it there.
func CarrierInside(ctx context.Context, m *manager.Manager, l *logger) error {
	return m.Do(ctx, func(tx context.Context) error {
		info := l.WithContext(ctx).Info // want `^ctx bypasses the transaction opened with Do; use tx instead \[outer-context\]$`
		info("x")
		return save(tx)
	})
}

// canceled is a context of a function type.
type canceled func() error

func (c canceled) Deadline() (deadline time.Time, ok bool) { return }
func (c canceled) Done() <-chan struct{}                   { return nil }
func (c canceled) Err() error                              { return c() }
func (c canceled) Value(key any) any                       { return nil }

// Not reported: a method kept as a value is called, or a context that is a
// function. Neither gives the context to anything.
func Called(ctx context.Context, m *manager.Manager, l *logger) error {
	done := ctx.Err
	info := l.WithContext(ctx).Info
	return m.Do(ctx, func(tx context.Context) error {
		info("x")
		return done()
	})
}

func CalledContext(c canceled, m *manager.Manager) error {
	return m.Do(c, func(tx context.Context) error {
		if err := save(c); err != nil { // want `^c bypasses the transaction opened with Do; use tx instead \[outer-context\]$`
			return err
		}
		return c()
	})
}

// An assertion gives the context itself.
func Asserted(ctx context.Context, m *manager.Manager) error {
	return m.Do(ctx, func(tx context.Context) error {
		_ = save(ctx.(context.Context)) // want `ctx.* bypasses the transaction opened with Do; use tx instead \[outer-context\]$`
		return save(tx)
	})
}

// Not reported: the method a context has, given as a value.
func MethodValue(ctx context.Context, m *manager.Manager, run func(func() error) error) error {
	return m.Do(ctx, func(tx context.Context) error {
		return run(ctx.Err)
	})
}

// child is a context that keeps another one in a field.
type child struct {
	context.Context
	Parent context.Context
}

// Not reported: save(c.Parent). It is another context, not c.
func FieldContext(c *child, m *manager.Manager) error {
	return m.Do(c, func(tx context.Context) error {
		if err := save(c); err != nil { // want `^c bypasses the transaction opened with Do; use tx instead \[outer-context\]$`
			return err
		}
		return save(c.Parent)
	})
}
