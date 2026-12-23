// Package db is a stub of go.laravel.com/db for the analysistest fixtures.
//
// The signatures are those of go.laravel.com v0.5.0. Only what the fixtures use is
// kept, and the bodies do nothing. MIT License.
package db

import (
	"context"
	"database/sql"
)

// DB is a connection pool, or a transaction begun on one.
type DB struct{}

func (d *DB) Begin(ctx context.Context) (*DB, error)      { return nil, nil }
func (d *DB) Commit(ctx context.Context) error            { return nil }
func (d *DB) Rollback(ctx context.Context) error          { return nil }
func (d *DB) Context(ctx context.Context) context.Context { return ctx }
func (d *DB) Exec(ctx context.Context, query string, args ...any) (sql.Result, error) {
	return nil, nil
}

func From(ctx context.Context) *DB                                              { return nil }
func Connection(ctx context.Context, name string) context.Context               { return ctx }
func Outside(ctx context.Context) context.Context                               { return ctx }
func Concurrent(ctx context.Context) context.Context                            { return ctx }
func AfterCommit(ctx context.Context, fn func(ctx context.Context) error) error { return nil }
func Exec(ctx context.Context, query string, args ...any) (sql.Result, error)   { return nil, nil }
func Select[T any](ctx context.Context, query string, args ...any) ([]T, error) { return nil, nil }

func Transaction(ctx context.Context, fn func(ctx context.Context) error) error { return nil }

func TransactionValue[T any](ctx context.Context, fn func(ctx context.Context) (T, error)) (T, error) {
	var zero T
	return zero, nil
}

func TransactionWithAttempts(ctx context.Context, attempts int, fn func(ctx context.Context) error) error {
	return nil
}

func TransactionValueWithAttempts[T any](ctx context.Context, attempts int, fn func(ctx context.Context) (T, error)) (T, error) {
	var zero T
	return zero, nil
}
