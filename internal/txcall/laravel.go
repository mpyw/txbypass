package txcall

import "go/types"

// LaravelOutside reports whether fn is Laravel Go's db.Outside. The context
// it gives runs its queries outside the transaction on purpose.
func LaravelOutside(fn *types.Func) bool {
	return fn.FullName() == "go.laravel.com/db.Outside"
}

// laravelLater holds the functions of Laravel Go that run one of their
// arguments outside the transaction they are called in, with the argument's
// index. A method's receiver is no argument.
var laravelLater = map[string]int{
	// Once the transaction has committed. A context that carries none, as that
	// of a request, starts the function at once.
	"go.laravel.com/db.AfterCommit":            1,
	"go.laravel.com.Background":                1,
	"(*go.laravel.com/web.Request).Background": 0,
	// When the request, the command or the job finishes, or after the response.
	"go.laravel.com.OnFinish":                     1,
	"go.laravel.com.OnFinishFor":                  2,
	"(*go.laravel.com/web.Request).AfterResponse": 0,
	// When the response is made or sent, after the handler has returned.
	"(*go.laravel.com/web.Response).Then": 0,
	"go.laravel.com/web.Stream":           0,
	"go.laravel.com/web.StreamDownload":   1,
	"go.laravel.com/web.StreamEvents":     0,
	"go.laravel.com/web.StreamJSON":       0,
	"go.laravel.com/web.Events":           0,
	"go.laravel.com/inertia.Lazy":         0,
	"go.laravel.com/inertia.Optional":     0,
	"go.laravel.com/inertia.Defer":        0,
}

// LaravelLater is the index of the argument of fn that Laravel Go runs
// outside the transaction fn is called in. A method's receiver is no argument.
func LaravelLater(fn *types.Func) (int, bool) {
	i, ok := laravelLater[fn.FullName()]
	return i, ok
}

// LaravelTakesRequest reports whether fn is a function of Laravel Go that
// needs the *web.Request itself as its context. The callback's context is not
// the request, so a view rendered with it fails on csrfField.
func LaravelTakesRequest(fn *types.Func) bool {
	return fn.FullName() == "go.laravel.com/view.Render"
}
