import Txbypass.Bound.Model

/-!
# The port of `scopeOnlyBound` and `scopeVarBound`

`Graph.onlyBound` is `scopeOnlyBound` and `Graph.varBound` is `scopeVarBound`
(`internal/scope.go`). Each answers two flags: `bound`, a use is a call given
the transaction, and `only`, every use is one or builds the value. Go keeps
the variables it has read in a map that the calls share, and changes it in
place. The port passes it along as `seen` and returns it. Go returns as soon
as a referrer fails, so a fold step that holds `only = false` passes it on
untouched.

Go's recursion has no bound. The port has fuel, and `Graph.bound_ends`
proves that `Graph.fuel` is enough on every graph, so the two make the same
calls.
-/

namespace Txbypass.Bound

/-- The rule at `main`, or one that leaves a guard out. `Counter.lean` has a
graph where each of the others is wrong. -/
inductive Variant where
  /-- The rule at `main`. -/
  | real
  /-- No variable is kept as read, as before #210: a pointer copied back and
  forth between two variables never ends (#208). -/
  | noSeen
  /-- Any call given the transaction binds the value, whatever its other uses
  are, as #203 had it (#209). -/
  | anyCall
  /-- Any field address of the value builds it, read or not. -/
  | fieldAny
  /-- A variable met again fails, in place of adding nothing. -/
  | metFails
  /-- A store of the value is followed whatever its address is, as #210 had
  it: a field or a package-level variable is read only through the address
  stored to (#250, #251). -/
  | storeAny
  deriving DecidableEq, Repr

/-- What a referrer that is no bound use gives: `only = false`, or, for the
rule of #203, nothing. -/
def Variant.fail (var : Variant) (b : Bool) (seen : List Nat) : Option (Bool × Bool × List Nat) :=
  if var = .anyCall then some (b, true, seen) else some (false, false, seen)

/-- Adds a call's flags to the ones so far, and stops when it fails. -/
def join (b : Bool) : Option (Bool × Bool × List Nat) → Option (Bool × Bool × List Nat)
  | none => none
  | some (b', o', seen') => if o' then some (b || b', true, seen') else some (false, false, seen')

mutual

/-- `scopeOnlyBound`, for value `x`. -/
def Graph.onlyBound (g : Graph) (var : Variant) : Nat → List Nat → Nat → Option (Bool × Bool × List Nat)
  | 0, _, _ => none
  | f + 1, seen, x => (g.refs x).foldl (fun acc r => match acc with
      | some (b, true, seen) => match r with
        | .debug _ => some (b, true, seen)
        | .call _ args => if g.givenTx x args then some (true, true, seen) else var.fail b seen
        | .field _ f' _ =>
          if var = .fieldAny || g.storesOnly f' then some (b, true, seen) else var.fail b seen
        | .store a y =>
          if y = x ∧ (var = .storeAny ∨ g.isVar a) then join b (g.varBound var f seen a) else var.fail b seen
        | _ => var.fail b seen
      | acc => acc) (some (false, true, seen))

/-- `scopeVarBound`, for address `a`. -/
def Graph.varBound (g : Graph) (var : Variant) : Nat → List Nat → Nat → Option (Bool × Bool × List Nat)
  | 0, _, _ => none
  | f + 1, seen, a =>
    if var ≠ .noSeen ∧ a ∈ seen then some (false, decide (var ≠ .metFails), seen) else
    (g.refs a).foldl (fun acc r => match acc with
      | some (b, true, seen) => match r with
        | .load _ y => join b (g.onlyBound var f seen y)
        | .close bs => match freeOf bs a with
          | some fv => join b (g.varBound var f seen fv)
          | none => some (b, true, seen)
        | .store _ _ => some (b, true, seen)
        | .debug _ => some (b, true, seen)
        | _ => var.fail b seen
      | acc => acc) (some (false, true, if var = .noSeen then seen else a :: seen))

end

/-- Enough fuel for any question: `Graph.bound_ends`. -/
def Graph.fuel (g : Graph) : Nat := 2 * g.nodes.length + 2

/-- The walk from `v` with no variable read: both flags, and the variables it
read. -/
def Graph.walk (g : Graph) (var : Variant) (v : Nat) : Option (Bool × Bool × List Nat) :=
  g.onlyBound var g.fuel [] v

/-- `scopeValueBound`: `bound && only`, or `bound` alone for the rule of
#203. -/
def Graph.valueBound (g : Graph) (var : Variant) (v : Nat) : Option Bool :=
  (g.walk var v).map fun r => if var = .anyCall then r.1 else r.1 && r.2.1

/-- A variable whose every name the walk reads: a variable of the function
(`alloc`), or a free variable bound to a variable in `S`, and never stored
as a value. A field, a package-level variable, a pointer read back from
memory, or a free variable whose captured variable the walk never entered
can be read through an instruction the walk does not see (#250, #251). -/
def Graph.plainIn (g : Graph) (S : List Nat) (p : Nat) : Bool :=
  (decide (Instr.alloc p ∈ g.instrs) || match g.binder p with
    | some b => decide (b ∈ S)
    | none => false) &&
  g.instrs.all fun i => match i with
    | .store _ y => y != p
    | _ => true

/-- Every variable the walk from `v` reads is `plainIn` the set it read.
`Graph.bound_sound` takes it as a hypothesis; Go does not check it. -/
def Graph.plain (g : Graph) (v : Nat) : Bool :=
  match g.walk .real v with
  | some (_, _, S) => S.all (g.plainIn S)
  | none => false

end Txbypass.Bound
