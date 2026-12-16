import Txbypass.Memory.Model

/-!
# What a run says, apart from the rule

A run starts at a block with no predecessor, with every variable unset, and
takes edges. It stores and loads. `Mach` is what it knows at a point: for
each address, whether the value last stored there is one the test accepts,
and for each load, whether the value it read last is.

A value stored is accepted when the test accepts it. A load's value is
accepted when the variable held an accepted value when it ran. Any other
value is not. An unset variable holds no accepted value.

`Graph.Holds x` is the claim of `Stored`: `x` is accepted, or `x` is a load
and every run that reaches it finds its variable holding an accepted value.

This file does not read `Stored.lean`.
-/

namespace Txbypass.Memory

/-- What a run knows at a point. -/
structure Mach where
  mem : Nat → Bool
  reg : Nat → Bool

def Mach.init : Mach := ⟨fun _ => false, fun _ => false⟩

def upd (f : Nat → Bool) (k : Nat) (v : Bool) : Nat → Bool := fun j => if j = k then v else f j


/-- Whether value `y` is accepted, at a point where the run knows `m`. -/
def Graph.tag (g : Graph) (m : Mach) (y : Nat) : Bool := decide (y ∈ g.acc) || (g.isLoad y && m.reg y)

def Graph.exec1 (g : Graph) (m : Mach) : Instr → Mach
  | .store a y => { m with mem := upd m.mem a (g.tag m y) }
  | .load a y => { m with reg := upd m.reg y (m.mem a) }
  | .other => m

/-- What a run knows after the instructions `t`. -/
def Graph.exec (g : Graph) (t : List Instr) : Mach := t.foldl g.exec1 Mach.init


/-- Some run reaches the start of block `b`, and `t` is what it ran. An edge
runs as `other`, so that every step of a run lengthens it. -/
inductive Walk (g : Graph) : Nat → List Instr → Prop where
  | entry {b : Nat} : b < g.n → (g.blk b).preds = [] → Walk g b []
  | next {p q : Nat} {t : List Instr} :
      Walk g p t → q ∈ (g.blk p).succs → Walk g q (t ++ (g.blk p).instrs ++ [.other])


/-- Some run reaches instruction `i` of block `b`, before it runs, having run
`t`. -/
def Graph.Reaches (g : Graph) (b i : Nat) (t : List Instr) : Prop :=
  i ≤ (g.blk b).instrs.length ∧ ∃ t₀, Walk g b t₀ ∧ t = t₀ ++ (g.blk b).instrs.take i

/-- The claim of `Stored`. -/
def Graph.Holds (g : Graph) (x : Nat) : Prop :=
  x ∈ g.acc ∨
  ∃ b i a, g.loadOf x = some (b, i, a) ∧ ∀ t, g.Reaches b i t → (g.exec t).mem a = true


end Txbypass.Memory
