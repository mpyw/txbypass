package internal

import (
	"go/ast"
	"go/importer"
	"go/parser"
	"go/token"
	"go/types"
	"testing"

	"golang.org/x/tools/go/ssa"
	"golang.org/x/tools/go/ssa/ssautil"
)

// TestScopeVariableOfNeverMadeLiteral asks for the variable that a store to
// the free variable of a literal that is never made writes. After panic(0)
// the block is dead, go/ssa drops it, and no MakeClosure binds the free
// variable. So no variable has every name read, and a value stored to it is
// not bound.
func TestScopeVariableOfNeverMadeLiteral(t *testing.T) {
	const src = `package p

func f(x *int) {
	panic(0)
	_ = func() { x = nil }
}
`
	fset := token.NewFileSet()
	file, err := parser.ParseFile(fset, "p.go", src, 0)
	if err != nil {
		t.Fatal(err)
	}
	pkg, _, err := ssautil.BuildPackage(&types.Config{Importer: importer.Default()}, fset,
		types.NewPackage("p", "p"), []*ast.File{file}, ssa.GlobalDebug)
	if err != nil {
		t.Fatal(err)
	}
	fv := pkg.Func("f").AnonFuncs[0].FreeVars[0]
	if v, ok := scopeVariable(fv); ok {
		t.Errorf("scopeVariable() = %v, want none", v)
	}
}
