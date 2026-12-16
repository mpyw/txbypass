import Txbypass.Handle.Wf
import Txbypass.Handle.Rule

/-!
# The walk of `handle.Of`, with its memory

`Graph.walkOf` is `(*Paths).of` (`internal/handle/handle.go`) and
`Graph.walkEdges` the loop of `(*Paths).samePhi`, with the memory of one
`walk`: `phis`, `leans` and `low`. The way, `walk.on` and `walk.way`, is an
argument, innermost first as in `Rule.lean`, since the Go code pushes it on
the way in and pops it on the way out. So is `near`, the start of the way
since the innermost field selection, which Go keeps as `walk.from`, the
depth the way had there. A value's depth in Go is its place in
`walk.way` counted from 1, which is `depth` below. Go keeps an id for each
way, not its values: two ways have one id just when they hold the same
values in order, so `l.way = W` here is `l.way == w.id()` there.

The recursion ends by a measure, not by fuel: a φ-node or a variable is put
on the way only when it is not on it, and a copy or a field reads a value
defined before it (`Graph.before`). The Go code has no other bound, so the
model has none. Each call takes a bound `k` above the measure of its
arguments (`Graph.measureOf`, `Graph.measureEdges`), with the proof, and
passes `k - 1` on: the recursion is structural on `k`, so `decide` runs it,
and no call runs out, since its bound is above its measure. A copy or a
field that reads a value defined after it, which go/ssa never builds, is
read as a root.
-/

namespace Txbypass.Handle

/-- The values of `walk.from` an answer holds for: `above ≤ from` and
`from < below`, with `below = none` where Go holds `math.MaxInt` (`span` in
`handle.go`). `from` is the depth of the way where the innermost field
selection began: `W.length - N.length`. -/
structure Span where
  above : Nat
  below : Option Nat
  deriving DecidableEq, Repr

/-- `anyFrom`: an answer that compared no depth with `from`. -/
def Span.any : Span := ⟨0, none⟩

/-- `span.and`. -/
def Span.and (s t : Span) : Span :=
  ⟨max s.above t.above, match s.below, t.below with
    | none, b => b
    | a, none => a
    | some a, some b => some (min a b)⟩

/-- `span.has`. -/
def Span.has (s : Span) (from' : Nat) : Bool :=
  decide (s.above ≤ from') && match s.below with
    | none => true
    | some b => decide (from' < b)

/-- `span.note`: an edge came back to the value at depth `d` just when
`from' < d`. -/
def Span.note (s : Span) (d from' : Nat) : Span :=
  if from' < d then s.and ⟨0, some d⟩ else s.and ⟨d, none⟩

/-- An answer kept while the way is `way` and `from` is in `holds`:
`leaning` (`handle.go`). It leans on the value at `depth` of the way, which
the walk restores on reuse, even if it has entered the same way again. -/
structure Leaning where
  path : Path
  way : List Nat
  holds : Span
  depth : Nat
  deriving DecidableEq, Repr

/-- What one `walk` remembers. `low` is `none` where Go holds `math.MaxInt`.
`holds` is the span of `from` that what was read for the innermost value on
the way holds for. A map is a list, newest first, so an assignment shadows
the older entry. -/
structure Mem where
  phis : List (Nat × Path)
  leans : List (Nat × Leaning)
  low : Option Nat
  holds : Span
  deriving Repr

/-- The memory of a new walk (`handle.go`, `Of`). -/
def Mem.empty : Mem := ⟨[], [], none, Span.any⟩

/-- `min`, with `none` the largest. -/
def lowMin : Option Nat → Nat → Nat
  | none, d => d
  | some l, d => min l d

/-- The depth of `v` on the way `W`, innermost first: its place counted from
the outermost, from 1. -/
def depth (W : List Nat) (v : Nat) : Nat := W.length - W.idxOf v

/-- The value at depth `d` of the way. -/
def atDepth (W : List Nat) (d : Nat) : Option Nat := W.reverse[d - 1]?

/-- `walk.leaned`: the answer kept for `v`, while the way `W` is the one it
was read on, and `from`, given by `N`, is in the span it holds for. With
`depthOnly`, while the value it leans on is still at its depth (#241). -/
def Mem.leaned (m : Mem) (depthOnly : Bool) (W N : List Nat) (v : Nat) : Option Leaning :=
  match m.leans.lookup v with
  | none => none
  | some l =>
    if depthOnly then
      if l.depth ≤ W.length ∧ atDepth W l.depth = atDepth l.way l.depth then some l else none
    else if l.way = W ∧ l.holds.has (W.length - N.length) = true then some l else none

/-- `walk.leave`: given the low and the span to restore, the memory after
the value leaves, its `lean` and whether it is `own`. `d` is the depth the
value had. -/
def Mem.leave (m : Mem) (low : Option Nat) (holds : Span) (d : Nat) :
    Mem × Option Nat × Bool :=
  let own := match m.low with
    | none => true
    | some l => decide (d ≤ l)
  let low' := if own then low else some (lowMin low (m.low.getD 0))
  ({ m with low := low', holds := holds.and m.holds }, m.low, own)

/-- What a φ-node's scan leaves, as `samePhi` returns it (`handle.go`). -/
def finish (v : Nat) : Option Scan → Option Path
  | none => none
  | some (none, some b) => if b.base = v then none else some b
  | some (p, _) => p

/-- The count of values of the graph not on the way. It falls when a value of
the graph is put on it. -/
def Graph.offWay (g : Graph) (W : List Nat) : Nat :=
  ((List.range g.n).filter (fun x => decide (x ∉ W))).length

theorem filter_length_lt {p q : Nat → Bool} (hpq : ∀ x, p x = true → q x = true) :
    ∀ (l : List Nat), (∃ y ∈ l, q y = true ∧ p y = false) →
      (l.filter p).length < (l.filter q).length := by
  intro l
  induction l with
  | nil => simp
  | cons a l ih =>
    intro ⟨y, hy, hq, hp⟩
    have hle : (l.filter p).length ≤ (l.filter q).length := by
      clear ih hy
      induction l with
      | nil => simp
      | cons b l ih2 =>
        simp only [List.filter_cons]
        cases hb : p b
        · cases q b <;> simp <;> omega
        · simp [hpq b hb]; omega
    rcases List.mem_cons.mp hy with rfl | hy
    · simp [List.filter_cons, hp, hq]; omega
    · have := ih ⟨y, hy, hq, hp⟩
      simp only [List.filter_cons]
      cases ha : p a
      · cases q a <;> simp <;> omega
      · simp [hpq a ha]; omega

theorem Graph.offWay_push {g : Graph} {W : List Nat} {v : Nat} (hv : v ∉ W) (hn : v < g.n) :
    g.offWay (v :: W) < g.offWay W := by
  unfold Graph.offWay
  apply filter_length_lt
  · intro x h; simp at h ⊢; exact h.2
  · exact ⟨v, by simpa using hn, by simpa using hv, by simp⟩

/-- The walk at `main`, or one with its memory used another way. Each wrong
one has a graph in `WalkCounter.lean` where it gives a wrong handle. -/
inductive Memo where
  /-- The walk at `main`. -/
  | real
  /-- An answer that leans on a value still on the way is kept as if it were
  its own, as #113 kept the answer of a φ-node read inside a loop. -/
  | keepLeaning
  /-- A leaning answer is reused whatever is at its depth on the way. -/
  | anyWay
  /-- A leaning answer is reused while the value it leans on is still at its
  depth, though it may have met a value deeper on the way that is no longer
  there, as `main` did before #241 was fixed. -/
  | depthOnly
  /-- Only own answers, `walk.phis`, are reused. -/
  | ownOnly
  /-- #269: a cached root on the way does not lower the lowlink. -/
  | cachedNoLow
  /-- No answer is reused. This walk is the rule: `Graph.walk_none`. -/
  | none
  deriving DecidableEq, Repr

/-- More than the values of the graph and the edges of any φ-node. -/
def Graph.width (g : Graph) : Nat := g.n + (g.nodes.map fun nd => nd.ops.length).foldr max 0 + 2

theorem Graph.ops_le_width (g : Graph) (v : Nat) : (g.node v).ops.length + g.n + 2 ≤ g.width := by
  unfold Graph.width
  have : (g.node v).ops.length ≤ (g.nodes.map fun nd => nd.ops.length).foldr max 0 := by
    unfold Graph.node
    rw [List.getD_eq_getElem?_getD]
    cases h : g.nodes[v]? with
    | none => simp [Node.ops]
    | some nd =>
      simp only [Option.getD_some]
      have hm : nd.ops.length ∈ g.nodes.map fun nd => nd.ops.length :=
        List.mem_map.mpr ⟨nd, List.mem_of_getElem? h, rfl⟩
      clear h
      generalize g.nodes.map (fun nd => nd.ops.length) = l at hm
      induction l with
      | nil => simp at hm
      | cons a l ih =>
        simp only [List.foldr_cons]
        rcases List.mem_cons.mp hm with rfl | hm
        · exact Nat.le_max_left _ _
        · exact Nat.le_trans (ih hm) (Nat.le_max_right _ _)
  omega

/-- The measure of a call of `walkOf`. -/
def Graph.measureOf (g : Graph) (W : List Nat) (v : Nat) : Nat :=
  g.offWay W * g.width + min v g.n

/-- The measure of a call of `walkEdges`. -/
def Graph.measureEdges (g : Graph) (W : List Nat) (es : List Nat) : Nat :=
  g.offWay W * g.width + g.n + es.length + 1

theorem Graph.measure_read {g : Graph} {W : List Nat} {v x k : Nat} (hx : x < v) (hv : v < g.n)
    (h : g.measureOf W v < k + 1) : g.measureOf W x < k := by
  unfold Graph.measureOf at *
  have : min v g.n = v := Nat.min_eq_left (Nat.le_of_lt hv)
  have : min x g.n ≤ x := Nat.min_le_left _ _
  omega

theorem Graph.measure_push {g : Graph} {W : List Nat} {v k : Nat} (hv : v ∉ W) (hn : v < g.n)
    (h : g.measureOf W v < k + 1) :
    ∀ x, g.measureOf (v :: W) x < k ∧ g.measureEdges (v :: W) (g.node v).ops < k := by
  intro x
  have hp := g.offWay_push hv hn
  have hw := g.ops_le_width v
  have hm : (g.offWay (v :: W) + 1) * g.width ≤ g.offWay W * g.width := Nat.mul_le_mul_right _ hp
  unfold Graph.measureOf Graph.measureEdges at *
  have : min x g.n ≤ g.n := Nat.min_le_right _ _
  rw [Nat.add_mul, Nat.one_mul] at hm
  constructor <;> omega

theorem Graph.measure_edge {g : Graph} {W es : List Nat} {e k : Nat}
    (h : g.measureEdges W (e :: es) < k + 1) :
    g.measureOf W e < k ∧ g.measureEdges W es < k := by
  unfold Graph.measureOf Graph.measureEdges at *
  have : min e g.n ≤ g.n := Nat.min_le_right _ _
  simp only [List.length_cons] at h
  constructor <;> omega

mutual

/-- `(*Paths).of` (`handle.go`), with the memory of the walk. -/
def Graph.walkOf (g : Graph) (mv : Memo) :
    (k : Nat) → (W N : List Nat) → (v : Nat) → g.measureOf W v < k → Mem → Path × Mem
  | 0, _, _, _, h, _ => absurd h (Nat.not_lt_zero _)
  | k + 1, W, N, v, hk, m =>
    match h : g.node v with
    | .root => (⟨v, []⟩, m)
    | .copy x =>
      if hx : x < v then g.walkOf mv k W N x (g.measure_read hx (g.node_lt (by simp [h])) hk) m
      else (⟨v, []⟩, m)
    | .field x i =>
      if hx : x < v then
        let r := g.walkOf mv k W [] x (g.measure_read hx (g.node_lt (by simp [h])) hk)
          { m with holds := Span.any }
        (r.1.with i, { r.2 with holds := m.holds })
      else (⟨v, []⟩, m)
    | .var x =>
      if hv : v ∈ W then (⟨v, []⟩, { m with low := some (lowMin m.low (depth W v)) })
      else
        let r := g.walkOf mv k (v :: W) (v :: N) x
          (g.measure_push hv (g.node_lt (by simp [h])) hk x).1
          { m with low := none, holds := Span.any }
        (r.1, (r.2.leave m.low m.holds (W.length + 1)).1)
    | .phi es =>
      match (if mv = .none then none else m.phis.lookup v) with
      | some p =>
        (p, if mv ≠ .cachedNoLow ∧ p.base ∈ W then
          { m with low := some (lowMin m.low (depth W p.base)) } else m)
      | none =>
        if hv : v ∈ W then (⟨v, []⟩, { m with low := some (lowMin m.low (depth W v)) })
        else
          match (if mv = .ownOnly ∨ mv = .none then none
              else if mv = .anyWay then m.leans.lookup v else m.leaned (mv = .depthOnly) W N v) with
          | some l =>
            (l.path, { m with holds := m.holds.and l.holds, low := some (lowMin m.low l.depth) })
          | none =>
            let r := g.walkEdges mv k (v :: W) (v :: N) v es (by
              have := (g.measure_push hv (g.node_lt (by simp [h])) hk 0).2
              simpa [Graph.succs, h, Node.ops] using this) (none, none)
              { m with low := none, holds := Span.any }
            let p := (finish v r.1).getD ⟨v, []⟩
            let (m', lean, own) := r.2.leave m.low m.holds (W.length + 1)
            if own ∨ mv = .keepLeaning then (p, { m' with phis := (v, p) :: m'.phis })
            else
              let d := lean.getD 0
              (p, { m' with leans := (v, ⟨p, W, r.2.holds, d⟩) :: m'.leans })

/-- The loop of `samePhi` (`handle.go`): each edge in order, until two that
do not come back differ. `W` and `N` hold the φ-node `v`. -/
def Graph.walkEdges (g : Graph) (mv : Memo) :
    (k : Nat) → (W N : List Nat) → (v : Nat) → (es : List Nat) → g.measureEdges W es < k →
      Scan → Mem → Option Scan × Mem
  | 0, _, _, _, _, h, _, _ => absurd h (Nat.not_lt_zero _)
  | _ + 1, _, _, _, [], _, s, m => (some s, m)
  | k + 1, W, N, v, e :: es, h, s, m =>
    let r := g.walkOf mv k W N e (g.measure_edge h).1 m
    -- `samePhi` compares the depth of a value on the way that an edge gave
    -- with `from`, and the answer holds only where they compare so.
    let m' := if g.isPhiOrVar r.1.base ∧ r.1.fields = [] ∧ r.1.base ∈ W then
        { r.2 with holds := r.2.holds.note (depth W r.1.base) (W.length - N.length) }
      else r.2
    match Variant.real.scanStep g W N v s r.1 with
    | none => (none, m')
    | some s' => g.walkEdges mv k W N v es (g.measure_edge h).2 s' m'

end

/-- `(*Paths).Of` (`handle.go`): a new walk for each value asked. -/
def Graph.walkWith (g : Graph) (mv : Memo) (v : Nat) : Path :=
  (g.walkOf mv (g.measureOf [] v + 1) [] [] v (Nat.lt_succ_self _) Mem.empty).1

/-- `Of` at `main`. -/
def Graph.walk (g : Graph) (v : Nat) : Path := g.walkWith .real v

end Txbypass.Handle
