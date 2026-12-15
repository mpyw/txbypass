import Txbypass.Handle.Model

/-!
# The port of `handle.of`

`Graph.ofF` is `(*Paths).of` (`internal/handle/handle.go:157`) and
`Graph.samePhi` is `(*Paths).samePhi` (`:487`), for a graph of `Node`s. They
read no memory: `walk.phis`, `walk.leans` and `walk.low` are in `Walk.lean`.
The walk without them is this rule (`Graph.walk_none`), and the walk at `main`
is not, on a graph where both answers are a φ-node (`walk_off_rule`, #241).
What stays is `walk.on`, the φ-nodes and variables still on the way,
which is `way` here, innermost first. Its depth in Go is the number of values
below it, so a larger index here is an outer one.

The recursion is on `fuel`, so that `decide` can run it on a small graph. On a
graph that passes `Graph.wf` the fuel is never used up: `Graph.ofF_fuel`.
-/

namespace Txbypass.Handle

/-- A rule that was fixed, or the fixed one. Each of the other two is a fix
that the history rejected, and `Counter.lean` has a graph where it fails. -/
inductive Variant where
  /-- The rule at `main`. -/
  | real
  /-- #97: an edge comes back only when it leads to the φ-node itself. -/
  | selfOnly
  /-- #113: a φ-node whose every edge comes back is a root of its own. -/
  | noBack
  deriving DecidableEq, Repr

/-- Whether the edge that gave `q` comes back around a loop: the handle it
gave is a φ-node still on the way, with no field (`handle.go:492`, `:493`).
`selfOnly` is the rule of #97, which asked that it be `v` itself. -/
def Variant.skipped (var : Variant) (g : Graph) (way : List Nat) (v : Nat) (q : Path) : Bool :=
  match var with
  | .selfOnly => q.base == v && q.fields.isEmpty
  | _ => g.isPhi q.base && q.fields.isEmpty && decide (q.base ∈ way)

/-- What `samePhi` keeps while it reads the edges: the handle the edges that
do not come back agree on (`p`, `found`), and the outermost φ-node that an
edge came back to (`back`). -/
abbrev Scan := Option Path × Option Path

/-- One edge of the loop of `samePhi` (`handle.go:490` to `:504`). `none` is
the early return of the loop, when two edges differ. -/
def Variant.scanStep (var : Variant) (g : Graph) (way : List Nat) (v : Nat)
    (s : Scan) (q : Path) : Option Scan :=
  if var.skipped g way v q then
    match s.2 with
    | none => some (s.1, some q)
    | some b => if way.idxOf b.base < way.idxOf q.base then some (s.1, some q) else some s
  else
    match s.1 with
    | some p => if p = q then some (some q, s.2) else none
    | none => some (some q, s.2)

def Variant.scan (var : Variant) (g : Graph) (way : List Nat) (v : Nat) :
    Scan → List Path → Option Scan
  | s, [] => some s
  | s, q :: qs =>
    match var.scanStep g way v s q with
    | none => none
    | some s' => var.scan g way v s' qs

/-- `samePhi` (`handle.go:487`): the handle every edge gives, when they all
give one, given the handles `qs` the edges gave. `way` holds `v`. -/
def Variant.samePhi (var : Variant) (g : Graph) (way : List Nat) (v : Nat)
    (qs : List Path) : Option Path :=
  match var.scan g way v (none, none) qs with
  | none => none
  | some (p, back) =>
    match p, back with
    | none, some b => if var == .noBack || b.base == v then none else some b
    | _, _ => p

/-- `of` (`handle.go:157`). -/
def Graph.ofF (g : Graph) (var : Variant) : Nat → List Nat → Nat → Path
  | 0, _, v => ⟨v, []⟩
  | f + 1, way, v =>
    match g.node v with
    | .root => ⟨v, []⟩
    | .copy x => g.ofF var f way x
    | .field x i => (g.ofF var f way x).with i
    | .var x => if v ∈ way then ⟨v, []⟩ else g.ofF var f (v :: way) x
    | .phi es =>
      if v ∈ way then ⟨v, []⟩
      else
        (var.samePhi g (v :: way) v (es.map (g.ofF var f (v :: way)))).getD ⟨v, []⟩

/-- Fuel enough for a graph that passes `Graph.wf`: `Graph.ofF_fuel`. -/
def Graph.fuel (g : Graph) : Nat := g.n * (g.n + 1) + g.n + 1

/-- `Of` (`handle.go:75`), without what it remembers. -/
def Graph.of (g : Graph) (v : Nat) : Path := g.ofF .real g.fuel [] v

end Txbypass.Handle
