import Txbypass.Bound.Model

/-!
# The port of `scopeOnlyBound` and the walks it calls

`Graph.onlyBound` is `scopeOnlyBound`, `Graph.varBound` is `scopeVarBound`,
and `Graph.fldBound`, `Graph.nameBound` and `Graph.copyBound` are
`scopeFieldBound`, `scopeFieldAddrBound` and `scopeCopyBound`
(`internal/scope.go`, #258). Each answers two flags: `bound`, a use is a
call given the transaction, and `only`, every use is one or builds the
value. Go keeps the places it has read, variables and fields of struct
variables, in a map that the calls share, and changes it in place. The port passes it along as `seen` and returns it. Go returns as soon
as a referrer fails, so a fold step that holds `only = false` passes it on
untouched.

Go's recursion has no bound. The port has fuel, and `Graph.bound_ends`
proves that `Graph.fuel` is enough on every graph, so the two make the same
calls.
-/

namespace Txbypass.Bound

/-- A place the walk reads, as Go's `scopePlace`: a variable, or field `i`
of the struct variable `s` (#258). -/
inductive Place where
  | var (a : Nat)
  | fld (s i : Nat)
  deriving DecidableEq, Repr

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
  /-- The rule of #210: a store of the value is followed into the address
  stored to, whatever it is, and a store of the variable's address is no
  use. A field, a package-level variable, a pointer to the variable and the
  variable a literal captures are read through one name (#250, #251). -/
  | asOf210
  /-- A struct the value is kept in passes as the receiver of any call, given
  the transaction or not. -/
  | structAny
  /-- A store into a field of any value is followed as one into a field of a
  struct variable, as a field of a pointer the function was given. -/
  | fieldOfAny
  deriving DecidableEq, Repr

/-- The walk's answer: `bound`, `only`, and the places read. -/
abbrev Answer := Option (Bool × Bool × List Place)

/-- What a referrer that is no bound use gives: `only = false`, or, for the
rule of #203, nothing. -/
def Variant.fail (var : Variant) (b : Bool) (seen : List Place) : Answer :=
  if var = .anyCall then some (b, true, seen) else some (false, false, seen)

/-- Adds a call's flags to the ones so far, and stops when it fails. -/
def join (b : Bool) : Answer → Answer
  | none => none
  | some (b', o', seen') => if o' then some (b || b', true, seen') else some (false, false, seen')

/-- `Graph.fieldAt` with no check of what the field is of. -/
def Graph.fieldOfAny (g : Graph) (a : Nat) : Option (Nat × Nat) :=
  g.instrs.findSome? fun i => match i with
    | .field s f j => if f = a then some (s, j) else none
    | _ => none

/-- The field a store to `a` is followed into, for the rule `var`. -/
def Graph.fieldFor (g : Graph) (var : Variant) (a : Nat) : Option (Nat × Nat) :=
  if var = .fieldOfAny then g.fieldOfAny a else g.fieldAt a

mutual

/-- `scopeOnlyBound`, for value `x`. -/
def Graph.onlyBound (g : Graph) (var : Variant) : Nat → List Place → Nat → Answer
  | 0, _, _ => none
  | f + 1, seen, x => (g.refs x).foldl (fun acc r => match acc with
      | some (b, true, seen) => match r with
        | .debug _ => some (b, true, seen)
        | .call _ args => if g.givenTx x args then some (true, true, seen) else var.fail b seen
        | .field _ f' _ =>
          if var = .fieldAny || g.storesOnly f' then some (b, true, seen) else var.fail b seen
        | .store a y => if y = x then
            match if var = .asOf210 then some a else g.var a with
            | some r => join b (g.varBound var f seen r)
            | none => match g.fieldFor var a with
              | some (s, i) => join b (g.fldBound var f seen s i)
              | none => var.fail b seen
          else var.fail b seen
        | _ => var.fail b seen
      | acc => acc) (some (false, true, seen))
  termination_by structural f _ _ => f

/-- `scopeVarBound`, for address `a`. -/
def Graph.varBound (g : Graph) (var : Variant) : Nat → List Place → Nat → Answer
  | 0, _, _ => none
  | f + 1, seen, a =>
    if var ≠ .noSeen ∧ Place.var a ∈ seen then some (false, decide (var ≠ .metFails), seen) else
    (g.refs a).foldl (fun acc r => match acc with
      | some (b, true, seen) => match r with
        | .load _ y => join b (g.onlyBound var f seen y)
        | .close bs => match freeOf bs a with
          | some fv => join b (g.varBound var f seen fv)
          | none => some (b, true, seen)
        | .store _ y => if var = .asOf210 ∨ y ≠ a then some (b, true, seen) else var.fail b seen
        | .debug _ => some (b, true, seen)
        | _ => var.fail b seen
      | acc => acc) (some (false, true, if var = .noSeen then seen else .var a :: seen))
  termination_by structural f _ _ => f

/-- `scopeFieldBound`, for field `i` of the struct variable `s`. -/
def Graph.fldBound (g : Graph) (var : Variant) : Nat → List Place → Nat → Nat → Answer
  | 0, _, _, _ => none
  | f + 1, seen, s, i =>
    if Place.fld s i ∈ seen then some (false, true, seen) else
    (g.refs s).foldl (fun acc r => match acc with
      | some (b, true, seen) => match r with
        | .field _ a j => if j = i then join b (g.nameBound var f seen a) else some (b, true, seen)
        | .copy _ y => join b (g.copyBound var f seen y i)
        | .call _ args => if g.givenTx s args then some (true, true, seen)
          else if var = .structAny then some (b, true, seen) else var.fail b seen
        | .store a y => if a = s ∧ y ≠ s then some (b, true, seen) else var.fail b seen
        | .debug _ => some (b, true, seen)
        | _ => var.fail b seen
      | acc => acc) (some (false, true, .fld s i :: seen))
  termination_by structural f _ _ _ => f

/-- `scopeFieldAddrBound`, for address `a` of a field the value is kept in. -/
def Graph.nameBound (g : Graph) (var : Variant) : Nat → List Place → Nat → Answer
  | 0, _, _ => none
  | f + 1, seen, a => (g.refs a).foldl (fun acc r => match acc with
      | some (b, true, seen) => match r with
        | .load _ y => join b (g.onlyBound var f seen y)
        | .store _ y => if y ≠ a then some (b, true, seen) else var.fail b seen
        | .debug _ => some (b, true, seen)
        | _ => var.fail b seen
      | acc => acc) (some (false, true, seen))
  termination_by structural f _ _ => f

/-- `scopeCopyBound`, for a copy `x` of a struct whose field `i` the value is
kept in. -/
def Graph.copyBound (g : Graph) (var : Variant) : Nat → List Place → Nat → Nat → Answer
  | 0, _, _, _ => none
  | f + 1, seen, x, i => (g.refs x).foldl (fun acc r => match acc with
      | some (b, true, seen) => match r with
        | .ext _ f' j => if j = i then join b (g.onlyBound var f seen f') else some (b, true, seen)
        | .call _ args => if g.givenTx x args then some (true, true, seen) else var.fail b seen
        | .store a y => if y = x ∧ Instr.alloc a ∈ g.instrs then join b (g.fldBound var f seen a i)
          else var.fail b seen
        | .debug _ => some (b, true, seen)
        | _ => var.fail b seen
      | acc => acc) (some (false, true, seen))
  termination_by structural f _ _ _ => f

end

/-- The field indices the instructions name: every field a walk can enter. -/
def Graph.idx (g : Graph) : List Nat :=
  g.instrs.flatMap fun i => match i with
    | .field _ _ j => [j]
    | _ => []

/-- Every place a walk can read: each value as a variable, and each field
index of each value. -/
def Graph.places (g : Graph) : List Place :=
  g.nodes.map .var ++ g.nodes.flatMap fun s => g.idx.map (.fld s)

/-- Enough fuel for any question: `Graph.bound_ends`. -/
def Graph.fuel (g : Graph) : Nat := 3 * g.places.length + 3

/-- The walk from `v` with no place read: both flags, and the places it
read. -/
def Graph.walk (g : Graph) (var : Variant) (v : Nat) : Answer :=
  g.onlyBound var g.fuel [] v

/-- `scopeValueBound`: `bound && only`, or `bound` alone for the rule of
#203. -/
def Graph.valueBound (g : Graph) (var : Variant) (v : Nat) : Option Bool :=
  (g.walk var v).map fun r => if var = .anyCall then r.1 else r.1 && r.2.1

end Txbypass.Bound
