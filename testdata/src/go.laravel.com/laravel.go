// Package laravel is a stub of go.laravel.com for the analysistest fixtures.
//
// The signatures are those of go.laravel.com v0.5.0. Only what the fixtures use is
// kept, and the bodies do nothing. MIT License.
package laravel

import "context"

func Background(ctx context.Context, work func(ctx context.Context) error) {}

func Report(ctx context.Context, err error, attrs ...any) {}
