package txcall

import "go/types"

// IsContext reports whether t is context.Context.
func IsContext(t types.Type) bool {
	n, ok := types.Unalias(t).(*types.Named)
	return ok && n.Obj().Pkg() != nil && n.Obj().Pkg().Path() == "context" && n.Obj().Name() == "Context"
}

// HasContext reports whether t is context.Context, or has a method Context
// that gives one, as *http.Request does.
func HasContext(t types.Type) bool {
	if IsContext(t) {
		return true
	}
	obj, _, _ := types.LookupFieldOrMethod(t, false, nil, "Context")
	fn, ok := obj.(*types.Func)
	if !ok {
		return false
	}
	sig := fn.Signature()
	return sig.Params().Len() == 0 && sig.Results().Len() == 1 && IsContext(sig.Results().At(0).Type())
}
