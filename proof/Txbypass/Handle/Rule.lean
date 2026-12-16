import Txbypass.Handle.Model

/-!
# The port of `handle.of`

`Graph.ofF` is `(*Paths).of` (`internal/handle/handle.go:157`) and
`Graph.samePhi` is `(*Paths).samePhi` (`:487`), for a graph of `Node`s. They
read no memory: `walk.phis`, `walk.leans` and `walk.low` are in `Walk.lean`.
Field selection uses immutable lists here. Go grows the slice while
returning from a chain of selections and clips it at the phi caches
before another selection can share it (#267).
A cache hit that returns a value on the way must record the same
dependency as the direct visit below (#269).
The walk without them is this rule (`Graph.walk_none`).
What stays is `walk.on`, the φ-nodes and variables still on the way,
which is `way` here, innermost first. Its depth in Go is the number of values
below it, so a larger index here is an outer one. `near` is the start of
`way` put on it since the innermost field selection still being read, which
Go keeps as `walk.from`: an edge comes back only to a value of `near`
(issue #236).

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
  /-- #236: an edge comes back to any value on the way, even across a field
  selected on the way back to it. -/
  | acrossField
  /-- #237: only an edge back to a φ-node comes back, not one back to a
  variable. -/
  | phiOnly
  deriving DecidableEq, Repr

/-- Whether the edge that gave `q` comes back around a loop: the handle it
gave is a φ-node or a variable of `near`, with no field (`samePhi` in `handle.go`). No
field is selected on the way from that φ-node to the edge, nor from the edge
back to it, so going around the loop adds nothing. `selfOnly` is the rule of
#97, which asked that it be `v` itself. -/
def Variant.skipped (var : Variant) (g : Graph) (near : List Nat) (v : Nat) (q : Path) : Bool :=
  match var with
  | .selfOnly => q.base == v && q.fields.isEmpty
  | .phiOnly => g.isPhi q.base && q.fields.isEmpty && decide (q.base ∈ near)
  | _ => g.isPhiOrVar q.base && q.fields.isEmpty && decide (q.base ∈ near)

/-- What `samePhi` keeps while it reads the edges: the handle the edges that
do not come back agree on (`p`, `found`), and the outermost φ-node that an
edge came back to (`back`). -/
abbrev Scan := Option Path × Option Path

/-- One edge of the loop of `samePhi` (`handle.go`). `none` is the early
return of the loop, when two edges differ. -/
def Variant.scanStep (var : Variant) (g : Graph) (way near : List Nat) (v : Nat)
    (s : Scan) (q : Path) : Option Scan :=
  if var.skipped g near v q then
    match s.2 with
    | none => some (s.1, some q)
    | some b => if way.idxOf b.base < way.idxOf q.base then some (s.1, some q) else some s
  else
    match s.1 with
    | some p => if p = q then some (some q, s.2) else none
    | none => some (some q, s.2)

def Variant.scan (var : Variant) (g : Graph) (way near : List Nat) (v : Nat) :
    Scan → List Path → Option Scan
  | s, [] => some s
  | s, q :: qs =>
    match var.scanStep g way near v s q with
    | none => none
    | some s' => var.scan g way near v s' qs

/-- `samePhi` (`handle.go`): the handle every edge gives, when they all
give one, given the handles `qs` the edges gave. `way` and `near` hold `v`. -/
def Variant.samePhi (var : Variant) (g : Graph) (way near : List Nat) (v : Nat)
    (qs : List Path) : Option Path :=
  match var.scan g way near v (none, none) qs with
  | none => none
  | some (p, back) =>
    match p, back with
    | none, some b => if var == .noBack || b.base == v then none else some b
    | _, _ => p

/-- What `near` is below a field selection: empty, since every value on
the way is now across a field. The rule of #236 keeps it. -/
def Variant.across (var : Variant) (near : List Nat) : List Nat :=
  if var = .acrossField then near else []

/-- `of` (`handle.go`). -/
def Graph.ofF (g : Graph) (var : Variant) : Nat → List Nat → List Nat → Nat → Path
  | 0, _, _, v => ⟨v, []⟩
  | f + 1, way, near, v =>
    match g.node v with
    | .root => ⟨v, []⟩
    | .copy x => g.ofF var f way near x
    | .field x i => (g.ofF var f way (var.across near) x).with i
    | .var x => if v ∈ way then ⟨v, []⟩ else g.ofF var f (v :: way) (v :: near) x
    | .phi es =>
      if v ∈ way then ⟨v, []⟩
      else
        (var.samePhi g (v :: way) (v :: near) v
          (es.map (g.ofF var f (v :: way) (v :: near)))).getD ⟨v, []⟩

/-- Fuel enough for a graph that passes `Graph.wf`: `Graph.ofF_fuel`. -/
def Graph.fuel (g : Graph) : Nat := g.n * (g.n + 1) + g.n + 1

/-- `Of` (`handle.go:75`), without what it remembers. -/
def Graph.of (g : Graph) (v : Nat) : Path := g.ofF .real g.fuel [] [] v

end Txbypass.Handle
