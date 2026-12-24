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

func (r *Request) WithContext(ctx context.Context) *Request {
	return &Request{Request: r.Request.WithContext(ctx)}
}

func (r *Request) WithHTTP(request *http.Request) *Request { return &Request{Request: request} }

func (r *Request) IP() string { return "" }

func (r *Request) Background(work func(ctx context.Context) error) {}
