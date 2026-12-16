import Txbypass.Region.Exact

/-!
# The body of a range over a function

The builder makes the body of `for x := range seq` into a yield function,
which the iterator calls once for each element. Each way out of the body is
a return:

* `return true`, for the next iteration: the end of the body, or `continue`.
* `return false` after storing an exit: `break`, a `goto` or a labeled
  `break` out of the loop, or a `return` from the function that holds the
  loop. That function reads the exit after the loop and goes to its target.

`Body` is the body's blocks as `region` reads them, with the way out each
block takes, if it ends in a return (`Exit`). Which return is which is the
SSA's to say. `program.yieldReturns` reads it from the jump variable. The
model takes it as data: how the builder lays out the exits is a hypothesis.

A run of the loop (`Iters`) is any number of iterations that end in `next`.
A run after which the function goes on (`GoesOnRun`) then stops, as the
iterator may at any point, or takes a `jump` exit. A run that takes a `ret`
exit returns from the function: what runs after it loads the results and
returns, so no use is there to read.

## The theorems

* `Body.inside_iff`: `InsideBody` says open before an instruction exactly
  when some run of the loop reaches it, and on every such run the
  transaction is open. The body is entered open, and again after each
  iteration that returns true. This is the way out by `next`.
* `Body.yieldEnds_iff`: the closer's `yieldEnds` says the body ends the
  transaction exactly when some run after which the function goes on may
  have ended it. These are the ways out by `break`, `goto` and the iterator
  stopping. A `ret` way out takes no part.
-/

namespace Txbypass.Region

/-- The way out of the body that a block takes, if it ends in a return. -/
inductive Exit where
  /-- The block does not return. -/
  | none
  /-- `return true`: the next iteration. -/
  | next
  /-- `return false` for a `return` from the function that holds the loop. -/
  | ret
  /-- `return false` for a `break`, a labeled `break` or a `goto` out of the
  loop: the function goes on after it. -/
  | jump
  deriving DecidableEq, Repr, Inhabited

/-- The body: its blocks, and each block's way out, by index. -/
structure Body where
  g : Graph
  exits : List Exit
  deriving DecidableEq, Repr

/-- How a rule reads the ways out of the body. `Counter.lean` has a body where
each rule but `real` is wrong. -/
inductive BodyVariant where
  /-- The rule at `main`. -/
  | real
  /-- No second solve from `closed`: an end that goes on to the next
  iteration leaves the entry inside. -/
  | noReentry
  /-- A `break` or a `goto` out of the loop is read as a `return`, as #110
  and #123 read one whose target ends in a return. -/
  | jumpAsRet
  /-- Every end in the body counts, on a path that returns too, as before
  #103 (#98). -/
  | everyEnd
  deriving DecidableEq, Repr


def Body.exitOf (bd : Body) (b : Nat) : Exit := bd.exits.getD b .none

/-- `endsIteration` (`region.go`): some block returns true where the
transaction is closed, before its `Return`. -/
def Body.endsIteration (bd : Body) : Bool :=
  (List.range bd.g.n).any fun r =>
    bd.exitOf r == .next && decide (0 < (bd.g.blk r).instrs.length) &&
    (bd.g.stateAt .real (.opened false) r ((bd.g.blk r).instrs.length - 1)).status == .closed

/-- The state at the entry that `InsideBody` solves from last. -/
def Body.start (bd : Body) (var : BodyVariant) : State :=
  if var ≠ .noReentry ∧ bd.endsIteration then .closed false false else .opened false

/-- `InsideBody` (`region.go`): the state before instruction `i` of block `b`. -/
def Body.insideAt (bd : Body) (var : BodyVariant) (b i : Nat) : State :=
  bd.g.stateAt .real (bd.start var) b i

/-- Whether a way out goes on in the loop or after it: not `program.yieldReturns`. -/
def Body.goesOnExit (var : BodyVariant) : Exit → Bool
  | .next => true
  | .jump => var != .jumpAsRet
  | .ret => var == .everyEnd
  | .none => false

/-- `program.YieldGoesOn`: some block reached from `b` returns, and the way
out goes on. -/
def Body.goesOn (bd : Body) (var : BodyVariant) (b : Nat) : Bool :=
  (bd.g.reachIter bd.g.n [b]).any fun r => goesOnExit var (bd.exitOf r)

/-- `yieldEnds` (`internal/txcloser/closer.go`): some instruction ends the
transaction, in a block from which a path goes on. -/
def Body.yieldEnds (bd : Body) (var : BodyVariant) : Bool :=
  (List.range bd.g.n).any fun b => decide (Instr.ends ∈ (bd.g.blk b).instrs) && bd.goesOn var b

/-- The search from `b` gives a set closed under the edges. The check reads it
as a certificate, so no proof has to show that the search found every
block. -/
def Body.closedFrom (bd : Body) (b : Nat) : Bool :=
  let R := bd.g.reachIter bd.g.n [b]
  decide (b ∈ R) && R.all fun p => decide (Instr.exit ∈ (bd.g.blk p).instrs) || (bd.g.blk p).succs.all (· ∈ R)

/-- The shape the theorems take from go/ssa. The region's `Graph.wf`; the
begin is outside the body, so no instruction is the begin and no edge checks
its error; the builder deletes blocks no path reaches; a block that returns
has no successor and ends in its `Return`, an `other`; and each search from a
block is closed. -/
def Body.wf (bd : Body) : Bool :=
  decide (bd.exits.length ≤ bd.g.n) && bd.g.wf &&
  (List.range bd.g.n).all fun b =>
    !decide (Instr.begin ∈ (bd.g.blk b).instrs) && (bd.g.blk b).failed == none &&
    bd.g.reached b &&
    (bd.exitOf b == .none ||
      ((bd.g.blk b).succs.isEmpty && (bd.g.blk b).instrs.getLast? == some .other)) &&
    bd.closedFrom b


/-- Runs of the loop: iterations from the entry of the body, each to a block
that returns true. -/
inductive Iters (bd : Body) : List Ev → Prop where
  | nil : Iters bd []
  | next {t u : List Ev} {r : Nat} :
      Iters bd t → Walk bd.g r u → bd.exitOf r = .next →
      Iters bd (t ++ u ++ (bd.g.blk r).instrs.map .ins)


/-- A run of the loop reaches instruction `i` of block `b` in its last
iteration, having run `t`. -/
def Body.LoopReaches (bd : Body) (b i : Nat) (t : List Ev) : Prop :=
  ∃ t₁ t₂, Iters bd t₁ ∧ bd.g.Reaches b i t₂ ∧ t = t₁ ++ t₂

/-- A run of the loop after which the function that holds it goes on: the
iterator stops, or the body leaves by a `jump` exit. -/
def Body.GoesOnRun (bd : Body) (l : List Ev) : Prop :=
  Iters bd l ∨
  ∃ t u r, Iters bd t ∧ Walk bd.g r u ∧ bd.exitOf r = .jump ∧
    l = t ++ u ++ (bd.g.blk r).instrs.map .ins

/-- A run of the loop that leaves by a `ret` exit: the function returns. -/
def Body.RetRun (bd : Body) (l : List Ev) : Prop :=
  ∃ t u r, Iters bd t ∧ Walk bd.g r u ∧ bd.exitOf r = .ret ∧
    l = t ++ u ++ (bd.g.blk r).instrs.map .ins

/-! ### What `Body.wf` gives -/

theorem Body.wf_g {bd : Body} (h : bd.wf = true) : bd.g.wf = true := by
  simp only [wf, Bool.and_eq_true] at h
  exact h.1.2

theorem Body.wf_block {bd : Body} (h : bd.wf = true) {b : Nat} (hb : b < bd.g.n) :
    Instr.begin ∉ (bd.g.blk b).instrs ∧ (bd.g.blk b).failed = none ∧ bd.g.reached b = true ∧
    (bd.exitOf b ≠ .none → (bd.g.blk b).succs = [] ∧ (bd.g.blk b).instrs.getLast? = some .other) ∧
    bd.closedFrom b = true := by
  simp only [wf, Bool.and_eq_true, List.all_eq_true, List.mem_range] at h
  have := h.2 b hb
  simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, beq_iff_eq,
    Bool.or_eq_true, List.isEmpty_iff] at this
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := this
  exact ⟨h1, h2, h3, fun hn => h4.resolve_left hn, h5⟩

theorem Body.lt_of_exit {bd : Body} (hwf : bd.wf = true) {b : Nat} (h : bd.exitOf b ≠ .none) :
    b < bd.g.n := by
  simp only [wf, Bool.and_eq_true, decide_eq_true_eq] at hwf
  have hl := hwf.1.1
  rcases Nat.lt_or_ge b bd.exits.length with hb | hb
  · omega
  · simp [exitOf, List.getD, List.getElem?_eq_none hb] at h


end Txbypass.Region
