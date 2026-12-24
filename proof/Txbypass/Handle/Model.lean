/-!
# The value graph that `handle.Of` reads

`handle.Of` (`internal/handle/handle.go`) tells which handle an SSA value is:
a root value, and the fields selected from it. This file is the data it
reads, as a graph of values. See "Handles" in design/rules.md.

## What is a hypothesis

go/ssa builds the values and the φ-nodes. This project does not prove that
builder (roadmap #235, out of scope). The model states what it takes from the
builder, and `Graph.wf` below is the decidable check that every graph passes
before a theorem applies:

* a value that copies or selects a field of another is defined after it
  (`Graph.before`), as go/ssa numbers values in dominance order. A φ-node's
  edges, and a variable's store, may name a value defined later: that is what
  a loop is.
* a value names values that exist (`Graph.inRange`).
* The soundness theorem holds on every graph.
* `Graph.exact`, the class the completeness theorem is about, leaves out a
  field selected inside a loop (`Graph.fieldFree`). Across such a field `Of`
  does not take an edge for one that comes back, so it may be silent where
  every run agrees (issue #236). It also asks that every value has a run
  (`Graph.live`).
-/

namespace Txbypass.Handle

/-- A handle: a root value, and the fields selected from it, in order.
`Path` in `internal/handle/handle.go:30`. The model leaves out `unknown`, a
variable that is written where the analysis does not follow. It is the same
handle as nothing, so it only makes the rule silent. -/
structure Path where
  base : Nat
  fields : List Nat
  deriving DecidableEq, Repr

/-- `Path.with` (`handle.go:236`): one more field. -/
def Path.with (p : Path) (f : Nat) : Path := { p with fields := p.fields ++ [f] }

/-- What `handle.of` reads of one SSA value. Each constructor says which cases
of the `switch` in `of` (`handle.go:158`) it stands for. -/
inductive Node where
  /-- Any value `of` gives as itself: a parameter, a global, the result of a
  call, a variable written more than once or through a field, and the values
  of a kind `of` does not read through (`handle.go:232`). -/
  | root
  /-- A value that is the handle of its operand: a load (`handle.go:159`), a
  conversion (`:169`, `:171`, `:173`), a type assertion that panics when it
  fails (`:175`), a method value that binds its receiver (`:181`), a free
  variable bound by its closure (`:186`), and a call of a method that returns
  its receiver (`:206`, `returnedReceiver`). When `Of` is asked for the context
  a value carries, a call that puts a context in its receiver's place copies
  that argument instead (`Given`, issue #278). Which operand `x` is comes from
  the types, which the model does not read. -/
  | copy (x : Nat)
  /-- A field selected from the handle of `x` (`handle.go:165`, `:167`). -/
  | field (x f : Nat)
  /-- A variable in memory with exactly one store as a whole, of `x`, and
  none through a field, all in its own function (`handle.go:190` to `:205`). Its loads
  are `copy` of it. -/
  | var (x : Nat)
  /-- A φ-node with these edges (`handle.go:210`). -/
  | phi (es : List Nat)
  deriving DecidableEq, Repr

/-- The values of a function, numbered. A number that names no value reads as
`Node.root`. -/
structure Graph where
  nodes : List Node
  deriving Repr

def Graph.n (g : Graph) : Nat := g.nodes.length

def Graph.node (g : Graph) (v : Nat) : Node := g.nodes.getD v .root

def Graph.isPhi (g : Graph) (v : Nat) : Bool :=
  match g.node v with
  | .phi _ => true
  | _ => false

/-- A value `of` puts on the way: a φ-node or a variable. -/
def Graph.isPhiOrVar (g : Graph) (v : Nat) : Bool :=
  match g.node v with
  | .phi _ => true
  | .var _ => true
  | _ => false

/-- The values `of` goes on to from `v`. -/
def Node.ops : Node → List Nat
  | .root => []
  | .copy x => [x]
  | .field x _ => [x]
  | .var x => [x]
  | .phi es => es

def Graph.succs (g : Graph) (v : Nat) : List Nat := (g.node v).ops

/-- `Reach g a b`: `b` is `a`, or one of the values `of` goes on to from a
value `Reach g a` has reached. -/
inductive Reach (g : Graph) : Nat → Nat → Prop where
  | refl (v : Nat) : Reach g v v
  | tail {a b c : Nat} : Reach g a b → c ∈ g.succs b → Reach g a c

theorem Reach.trans {g : Graph} {a b c : Nat} (h : Reach g a b) (h' : Reach g b c) :
    Reach g a c := by
  induction h' with
  | refl => exact h
  | tail _ hc ih => exact .tail ih hc

theorem Reach.head {g : Graph} {a b c : Nat} (hs : b ∈ g.succs a) (h : Reach g b c) :
    Reach g a c :=
  Reach.trans (.tail (.refl a) hs) h

/-- `v` lies on a cycle: it is reached again from one of its own operands. -/
def Graph.Cyc (g : Graph) (v : Nat) : Prop := ∃ y ∈ g.succs v, Reach g y v

/-! ### The decidable checks -/

/-- One round of the closure of a set of values under `succs`. -/
def Graph.stepSet (g : Graph) (S : List Nat) : List Nat :=
  (S ++ S.flatMap g.succs).eraseDups

def Graph.iterSet (g : Graph) : Nat → List Nat → List Nat
  | 0, S => S
  | k + 1, S => g.iterSet k (g.stepSet S)

/-- The values reached from `v` in one step or more, as far as `n` rounds
close them. `Graph.acyclicAt` checks that `n` rounds were enough. -/
def Graph.reachSet (g : Graph) (v : Nat) : List Nat := g.iterSet g.n (g.succs v)

/-- `v` is on no cycle. The closure is checked, so a graph where `n` rounds
do not close it fails, and nothing is assumed of the number of rounds. -/
def Graph.acyclicAt (g : Graph) (v : Nat) : Bool :=
  (g.reachSet v).all (fun x => (g.succs x).all (· ∈ g.reachSet v)) && !(g.reachSet v).contains v

/-- No field is selected inside a loop: no value that selects a field is on a
cycle. -/
def Graph.fieldFree (g : Graph) : Bool :=
  (List.range g.n).all fun v =>
    match g.node v with
    | .field _ _ => g.acyclicAt v
    | _ => true

/-- Every operand names a value of the graph. -/
def Graph.inRange (g : Graph) : Bool :=
  (List.range g.n).all fun v => (g.succs v).all (· < g.n)

/-- A copy or a field selection comes after the value it reads. -/
def Graph.before (g : Graph) : Bool :=
  (List.range g.n).all fun v =>
    match g.node v with
    | .copy x => decide (x < v)
    | .field x _ => decide (x < v)
    | _ => true

/-- One round of the values that some run gives a root. -/
def Graph.liveStep (g : Graph) (L : List Nat) : List Nat :=
  (List.range g.n).filter fun v =>
    match g.node v with
    | .root => true
    | .copy x => x ∈ L
    | .field x _ => x ∈ L
    | .var x => x ∈ L
    | .phi es => es.any (· ∈ L)

def Graph.liveSet (g : Graph) : Nat → List Nat
  | 0 => []
  | k + 1 => g.liveStep (g.liveSet k)

/-- Every value has a run. -/
def Graph.live (g : Graph) : Bool :=
  (List.range g.n).all fun v => v ∈ g.liveSet g.n

/-- The graphs of the SSA shape with no field selected inside a loop. -/
def Graph.wf (g : Graph) : Bool :=
  g.inRange && g.before && g.fieldFree

/-- The graphs the completeness theorem is about. -/
def Graph.exact (g : Graph) : Bool :=
  g.wf && g.live

end Txbypass.Handle
