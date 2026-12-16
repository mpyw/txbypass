import Txbypass.Handle.Model

/-!
# Loads across loop iterations (#257)

The input to the check is the set of instructions on paths from the store
to the load without another allocation (stale.on). A run can visit them in
any order, with repetitions. This overapproximates the CFG. A run starts
at a store, so it leaves out a nil read before the first store. The block
search and the choice of a closure's creation site are outside this model.
-/

namespace Txbypass.Handle

inductive Change where
  | define (v : Nat)
  | write (v : Nat)
  deriving DecidableEq, Repr

structure Load where
  site : Nat
  dominates : Bool
  between : List Change
  deriving DecidableEq, Repr

/-- A definition changes the instance of an SSA root. A store can change
the contents of a variable, including a store through a field. -/
def Change.run (v : Nat) (generation : Nat) : List Change → Nat
  | [] => generation
  | .define x :: rest | .write x :: rest =>
    Change.run v (if x = v then generation + 1 else generation) rest

def Load.fixed (s : Load) (v : Nat) : Bool :=
  !s.between.contains (.define v) && !s.between.contains (.write v)

def Load.Stable (s : Load) (v : Nat) : Prop :=
  ∀ (trace : List Change), (∀ e ∈ trace, e ∈ s.between) →
    ∀ n, Change.run v n trace = n

/-- Pending loads are keyed by the value still on the way. -/
abbrev Backs := Nat → List Load

def Load.read (s : Load) (way : List Nat) (p : Path) (b : Backs) : Path × Backs :=
  if s.dominates then (p, b)
  else if p.base ∈ way then
    (p, fun x => if x = p.base then s :: b x else b x)
  else if s.fixed p.base then (p, b)
  else (⟨s.site, []⟩, b)

def settle (v : Nat) (p : Path) (b : Backs) : Path × Backs :=
  (if (b v).all (fun s => s.fixed p.base) then p else ⟨v, []⟩,
   fun x => if x = v then [] else b x)

end Txbypass.Handle
