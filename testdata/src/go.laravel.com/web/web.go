// Package web is a stub of go.laravel.com/web for the analysistest fixtures.
//
// The signatures are those of go.laravel.com v0.5.0. Only what the fixtures use is
// kept, and the bodies do nothing. MIT License.
package web

import (
	"context"
	"io"
	"iter"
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

func (r *Request) AfterResponse(clean func()) {}

// Response is a response.
type Response struct{}

func (res *Response) Then(finish func(r *Request, res *Response) error) *Response { return res }

// Event is a server-sent event.
type Event struct{}

func Stream(produce func(w io.Writer) error) *Response                      { return nil }
func StreamDownload(name string, produce func(w io.Writer) error) *Response { return nil }
func StreamEvents(produce func(send func(Event) error) error) *Response     { return nil }
func StreamJSON[T any](items iter.Seq2[T, error]) *Response                 { return nil }
func Events(events iter.Seq[Event]) *Response                               { return nil }
