/-!
# The instructions that `scopeOnlyBound` reads

`scopeValueBound` (`internal/scope.go`) asks whether a value built on the
handle, as `m := &Manager{DB: db}` or `m := NewManager(db)`, is bound to the
transaction: whether every use of it, or of a variable it is kept in, is a
call given the transaction, and one is. It walks the value's referrers with
`scopeOnlyBound`, and each variable the value is stored to with
`scopeVarBound`: the variable's loads, and the free variable of each literal
that captures it. A field of a struct variable the value is stored to is
walked with `scopeFieldBound` (#258): each address of the field, read as a
variable is, and each use of the whole struct.

The walk does not read blocks or their order. A literal that captures a
variable may run at any point, any number of times. So this model is a flat
list of instructions, from the function and from every literal in it, and a
run (`Run.lean`) is any sequence of them.

A value is a number. An instruction names the values it reads (its
operands, `Instr.ops`) and the value it defines.

## What is a hypothesis

go/ssa builds the instructions. This project does not prove that builder
(roadmap #235, out of scope). `Graph.wf` is the decidable check of what the
model takes from it:

* a value is defined by one instruction at most: SSA.
* a free variable is defined by none. Each is bound by one literal, to one
  captured address, and a literal binds an address once.
* the value asked about and the package-level variables are defined by
  none, and are no free variable. The value asked about is a literal or a
  call's result, not a package-level variable.

go/ssa gives a package-level variable (`*ssa.Global`) no referrers.
`Graph.globals` lists them, and `Graph.refs` gives each none. The walk never
reads the referrers of one: it follows a store only into a variable of the
function (`Graph.var`), so `global = m` is a use (#250).
-/

namespace Txbypass.Bound

/-- An instruction, as `scopeOnlyBound` and `scopeVarBound` tell them apart.

* `debug x` is a `*ssa.DebugRef` of `x`.
* `call fn args` is a call (`ssa.CallInstruction`): `fn` is the function or
  the receiver of an interface method (`Common().Value`), `args` are
  `Common().Args`, the receiver first for a static method.
* `field x f i` defines `f`, the address of field `i` of `x`
  (`*ssa.FieldAddr`).
* `store a x` stores `x` to address `a` (`*ssa.Store`).
* `load a x` loads address `a` and defines `x` (`*ssa.UnOp` with
  `token.MUL`).
* `alloc a` defines `a`, a new variable (`*ssa.Alloc`).
* `close bs` makes a literal (`*ssa.MakeClosure`). Each pair is a captured
  address and the free variable it binds, in order.
* `copy a x` loads a whole struct from address `a` and defines `x` (an
  `*ssa.UnOp` with `token.MUL` of a struct type), as `svc` in `svc.Run(tx)`
  with a value receiver.
* `ext x f i` defines `f`, field `i` of the struct value `x`
  (`*ssa.Field`).
* `other d ops` is any other instruction, as a phi or a conversion. It
  defines `d` from one of `ops`. -/
inductive Instr where
  | debug (x : Nat)
  | call (fn : Nat) (args : List Nat)
  | field (x f i : Nat)
  | store (a x : Nat)
  | load (a x : Nat)
  | alloc (a : Nat)
  | close (bs : List (Nat × Nat))
  | copy (a x : Nat)
  | ext (x f i : Nat)
  | other (d : Nat) (ops : List Nat)
  deriving DecidableEq, Repr, Inhabited

/-- The values an instruction reads. Go lists the instruction among the
referrers of each. -/
def Instr.ops : Instr → List Nat
  | .debug x => [x]
  | .call fn args => fn :: args
  | .field x _ _ => [x]
  | .store a x => [a, x]
  | .load a _ => [a]
  | .alloc _ => []
  | .close bs => bs.map (·.1)
  | .copy a _ => [a]
  | .ext x _ _ => [x]
  | .other _ ops => ops

/-- The values an instruction defines. A free variable is bound, not
defined. -/
def Instr.defs : Instr → List Nat
  | .field _ f _ => [f]
  | .load _ x => [x]
  | .alloc a => [a]
  | .copy _ x => [x]
  | .ext _ f _ => [f]
  | .other d _ => [d]
  | _ => []

/-- A function and its literals: the instructions, the values that are the
transaction (those whose handle is within `txScope.txs`), and the
package-level variables. -/
structure Graph where
  instrs : List Instr
  txs : List Nat
  globals : List Nat
  deriving DecidableEq, Repr

/-- `v.Referrers()`: the instructions that read `x`, none for a package-level
variable. -/
def Graph.refs (g : Graph) (x : Nat) : List Instr :=
  if x ∈ g.globals then [] else g.instrs.filter fun i => decide (x ∈ i.ops)

/-- Every value any instruction reads. -/
def Graph.nodes (g : Graph) : List Nat := g.instrs.flatMap Instr.ops

/-- A call given the transaction, with `x` its receiver, as `q` in
`q.WithTx(tx)`: `args[0] == v` and a later argument is the transaction. -/
def Graph.givenTx (g : Graph) (x : Nat) (args : List Nat) : Bool :=
  args.head? == some x && args.tail.any fun y => decide (y ∈ g.txs)

/-- Every referrer of `f` is a store to it: the field is only written, as
`&Manager{DB: db}` writes it. -/
def Graph.storesOnly (g : Graph) (f : Nat) : Bool :=
  (g.refs f).all fun r => match r with
    | .store a _ => a == f
    | _ => false

/-- The free variable that a literal binds to `a`, as
`FreeVars[slices.Index(Bindings, a)]`. -/
def freeOf (bs : List (Nat × Nat)) (a : Nat) : Option Nat := (bs.find? (·.1 == a)).map (·.2)

/-- The address a free variable is bound to, by the first literal that binds
it. -/
def Graph.binder (g : Graph) (fv : Nat) : Option Nat :=
  g.instrs.findSome? fun i => match i with
    | .close bs => (bs.find? (·.2 == fv)).map (·.1)
    | _ => none

/-- Every value some literal binds a free variable to. -/
def Graph.freeVars (g : Graph) : List Nat :=
  g.instrs.flatMap fun i => match i with
    | .close bs => bs.map (·.2)
    | _ => []

/-- `scopeVariable`: the variable of the function (`alloc`) that a store to
`a` writes, through the literals that bind `a` as a free variable, with
`n` steps at most. None for any other address: a field or a package-level
variable (#250, #251). -/
def Graph.root (g : Graph) : Nat → Nat → Option Nat
  | 0, _ => none
  | n + 1, a => if Instr.alloc a ∈ g.instrs then some a else (g.binder a).bind (g.root n)

/-- `Graph.root` with a step for each instruction, more than any nesting of
literals. -/
def Graph.var (g : Graph) (a : Nat) : Option Nat := g.root (g.instrs.length + 1) a

/-- `scopeField`: the struct variable of the function and the field that a
store to `a` writes, when `a` is a field address of a variable (`alloc`),
as `h.m` in `h.m = m` or `Service{m: m}` (#258). None for a field of any
other value, which can be read anywhere. -/
def Graph.fieldAt (g : Graph) (a : Nat) : Option (Nat × Nat) :=
  g.instrs.findSome? fun i => match i with
    | .field s f j => if f = a ∧ Instr.alloc s ∈ g.instrs then some (s, j) else none
    | _ => none

/-- Every value an instruction defines. -/
def Graph.defined (g : Graph) : List Nat := g.instrs.flatMap Instr.defs

/-- The shape of the SSA that the theorems take from go/ssa, for the value
`v` asked about. See the header. -/
def Graph.wf (g : Graph) (v : Nat) : Bool :=
  g.defined.Nodup &&
  g.instrs.all (fun i => match i with
    | .close bs => (bs.map (·.1)).Nodup && bs.all fun p => g.binder p.2 == some p.1
    | _ => true) &&
  (g.freeVars ++ [v] ++ g.globals).all (fun x => !decide (x ∈ g.defined)) &&
  ([v] ++ g.globals).all (fun x => !decide (x ∈ g.freeVars)) &&
  !decide (v ∈ g.globals)

end Txbypass.Bound
