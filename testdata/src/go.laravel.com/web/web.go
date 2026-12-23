// Package web is a stub of go.laravel.com/web for the analysistest fixtures.
//
// The signatures are those of go.laravel.com v0.5.0. Only what the fixtures use is
// kept, and the bodies do nothing. MIT License.
package web

import (
	"context"
	"net/http"
	"time"
)

// Request is a request, and a context.Context.
type Request struct {
	*http.Request
}

func (r *Request) Deadline() (deadline time.Time, ok bool) { return }
func (r *Request) Done() <-chan struct{}                   { return nil }
func (r *Request) Err() error                              { return nil }
func (r *Request) Value(key any) any                       { return nil }

func (r *Request) Input(name string) string { return "" }

// Capture runs fn with a copy of the request.
func Capture(r *Request, ctx context.Context) *Request { return r }
