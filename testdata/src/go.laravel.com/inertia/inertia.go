// Package inertia is a stub of go.laravel.com/inertia for the analysistest fixtures.
//
// The signatures are those of go.laravel.com v0.5.0. Only what the fixtures use is
// kept, and the bodies do nothing. MIT License.
package inertia

import "context"

// Prop is a prop of a page.
type Prop struct{}

func Lazy[T any](fn func(ctx context.Context) (T, error)) *Prop                   { return nil }
func Optional[T any](fn func(ctx context.Context) (T, error)) *Prop               { return nil }
func Defer[T any](fn func(ctx context.Context) (T, error), group ...string) *Prop { return nil }
