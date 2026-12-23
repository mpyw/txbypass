package txcall

import "go/types"

// LaravelOutside reports whether fn is Laravel Go's db.Outside. The context
// it gives runs its queries outside the transaction on purpose.
func LaravelOutside(fn *types.Func) bool {
	return fn.FullName() == "go.laravel.com/db.Outside"
}

// LaravelAfterCommit is the index of the argument of fn that Laravel Go runs
// once the transaction has committed, outside it. A method's receiver is no
// argument. Outside a transaction, the function runs at once.
func LaravelAfterCommit(fn *types.Func) (int, bool) {
	switch fn.FullName() {
	case "go.laravel.com/db.AfterCommit", "go.laravel.com.Background":
		return 1, true
	case "(*go.laravel.com/web.Request).Background":
		return 0, true
	}
	return 0, false
}

// LaravelTakesRequest reports whether fn is a function of Laravel Go that
// looks for the *web.Request itself in its context parameter, and runs no
// query. The callback's context is not the request, so using it there
// changes what the function does: a view then fails on csrfField.
func LaravelTakesRequest(fn *types.Func) bool {
	name := fn.FullName()
	return name == "go.laravel.com/view.Render" || name == "go.laravel.com.Report"
}
