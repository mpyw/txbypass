import Txbypass.Region.Exact

/-!
# The graphs where `solve` without a guard is wrong

Each guard of `solve` has a graph here where the rule without it is wrong.
`Graph.inside_iff`, `Graph.closed_iff` and `Graph.dead_iff` say what is true
of each graph. Every graph is of the begin's function, so its runs start
outside the transaction (`Run.outside`), and `solve` starts `closed`.

| Graph | The guard left out | What goes wrong |
| --- | --- | --- |
| `commitOnBranch` | `join` asks "on every path" (`Variant.someJoin`) | a use after a branch that committed is reported |
| `errChecked` | a check of `err` drops the paths where the begin failed (`Variant.noFailed`) | a use where the begin failed is reported |
| `failedInLoop` | the same, decided for each path, not for each check (#261) | a use that only a failed begin reaches is reported, when another error reaches the check around a loop |
| `committedThenFailed` | the paths left are open when `err` holds the begin's error on every closed path (`Variant.keepClosed`) | a use where the transaction is open is not reported |
| `loopAfterBegin` | the blocks start `dead` (`Variant.startClosed`) | a use inside a loop is not reported |
| `fatalAfterCommit` | a call that never returns ends its block (`Graph.wf`) | a use after `if c() { tx.Commit(); log.Fatal() }` is not reported |
-/

namespace Txbypass.Region

/-- The state at the entry of the begin's function. -/
abbrev outside : State := State.of (some Run.outside)

/-! ### Open on some path -/

/-- `tx, _ := begin(); if c() { tx.Commit() }; use()`. Block 2 holds the use. -/
def commitOnBranch : Graph :=
  ⟨[⟨[.begin, .other], [1, 2], [], none⟩,
    ⟨[.ends, .other], [2], [0], none⟩,
    ⟨[.other, .other], [], [0, 1], none⟩]⟩

theorem commitOnBranch_wf : commitOnBranch.wf = true := by decide

/-- With open on some path, the use is inside, though a path reaches it
where the transaction ended: a report there is false. -/
theorem someJoin_unsound :
    (commitOnBranch.stateAt .someJoin outside 2 0).status = .opened ∧
    ∃ t, commitOnBranch.Reaches 2 0 t ∧ Takes .outside t ∧ ¬ Opens .outside t :=
  ⟨by decide, (Graph.closed_iff commitOnBranch_wf .outside (by decide)).1 (by decide)⟩

/-! ### A check of the begin's error -/

/-- `tx, err := begin(); if err != nil { use(); return }; return`. Block 1 holds
the use. -/
def errChecked : Graph :=
  ⟨[⟨[.begin, .other], [1, 2], [], some 0⟩,
    ⟨[.other, .other], [], [0], none⟩,
    ⟨[.other], [], [0], none⟩]⟩

theorem errChecked_wf : errChecked.wf = true := by decide

/-- Without the check, the use where the begin failed is inside, though
every path to it saw the begin fail. -/
theorem noFailed_unsound :
    (errChecked.stateAt .noFailed outside 1 0).status = .opened ∧
    ∀ t, errChecked.Reaches 1 0 t → ¬ Takes .outside t :=
  ⟨by decide, (Graph.dead_iff errChecked_wf .outside (by decide)).1 (by decide)⟩

/-- #261: `tx, err := begin(); for c() { if err != nil { use(); err = fail() } };
tx.Commit()`. Block 1 is the loop's header, block 2 the check, block 3 holds
the use. -/
def failedInLoop : Graph :=
  ⟨[⟨[.begin, .other], [1], [], none⟩,
    ⟨[.other], [2, 5], [0, 3, 4], none⟩,
    ⟨[.other], [3, 4], [1], some 0⟩,
    ⟨[.other, .store], [1], [2], none⟩,
    ⟨[.other], [1], [2], none⟩,
    ⟨[.ends, .other], [], [1], none⟩]⟩

theorem failedInLoop_wf : failedInLoop.wf = true := by decide

/-- The rule before #261 took a check for the begin's when `err` held the
begin's error on every path to it, the paths through the check itself
included. Here the store around the loop reaches the check, so the rule took
none: `err` holds the begin's error on some path only, as `solve` without the
check says (`opened false`), and the use is inside. Yet no path that takes
part reaches the use: the first time, `err` is the begin's error, and every
later time, the begin failed already. `solve` says so. -/
theorem perCheck_unsound :
    failedInLoop.stateAt .noFailed outside 2 0 = .opened false ∧
    (failedInLoop.stateAt .noFailed outside 3 0).status = .opened ∧
    failedInLoop.stateAt .real outside 3 0 = .dead ∧
    ∀ t, failedInLoop.Reaches 3 0 t → ¬ Takes .outside t :=
  ⟨by decide, by decide, by decide,
    (Graph.dead_iff failedInLoop_wf .outside (by decide)).1 (by decide)⟩

/-- Near #261, and reported: `tx, err := begin(); if err != nil { return };
for c() { if err != nil { use() }; err = fail() }`. The begin's error is seen
`nil` first, so where the check in the loop sees `err` set, it is the other
error, and the transaction is open. Block 2 is the loop's header, block 3
the check, block 4 holds the use. -/
def otherAfterCheck : Graph :=
  ⟨[⟨[.begin, .other], [1, 2], [], some 0⟩,
    ⟨[.other], [], [0], none⟩,
    ⟨[.other], [3, 6], [0, 5], none⟩,
    ⟨[.other], [4, 5], [2], some 0⟩,
    ⟨[.other, .other], [5], [3], none⟩,
    ⟨[.store, .other], [2], [3, 4], none⟩,
    ⟨[.ends, .other], [], [2], none⟩]⟩

theorem otherAfterCheck_wf : otherAfterCheck.wf = true := by decide

theorem otherAfterCheck_inside :
    (otherAfterCheck.stateAt .real outside 4 0).status = .opened ∧
    (∃ t, otherAfterCheck.Reaches 4 0 t ∧ Takes .outside t) ∧
    ∀ t, otherAfterCheck.Reaches 4 0 t → Takes .outside t → Opens .outside t :=
  have h := (Graph.inside_iff otherAfterCheck_wf .outside (b := 4) (i := 0) (by decide)).1
    (by decide)
  ⟨by decide, h.1, h.2⟩

/-- `tx, err := begin(); if c() { tx.Commit() } else { err = fail() };
if err != nil { use() }`. Block 3 is the check, block 4 holds the use. -/
def committedThenFailed : Graph :=
  ⟨[⟨[.begin, .other], [1, 2], [], none⟩,
    ⟨[.ends], [3], [0], none⟩,
    ⟨[.store], [3], [0], none⟩,
    ⟨[.other], [4, 5], [1, 2], some 0⟩,
    ⟨[.other, .other], [5], [3], none⟩,
    ⟨[.other], [], [3, 4], none⟩]⟩

theorem committedThenFailed_wf : committedThenFailed.wf = true := by decide

/-- On the path that committed, `err` is the begin's error, so a check that
sees it set leaves only the path that stored another error, where the
transaction is open. Leaving the point closed misses the use. -/
theorem keepClosed_incomplete :
    (committedThenFailed.stateAt .keepClosed outside 4 0).status = .closed ∧
    (∃ t, committedThenFailed.Reaches 4 0 t ∧ Takes .outside t) ∧
    ∀ t, committedThenFailed.Reaches 4 0 t → Takes .outside t → Opens .outside t :=
  have h := (Graph.inside_iff committedThenFailed_wf .outside (b := 4) (i := 0) (by decide)).1
    (by decide)
  ⟨by decide, h.1, h.2⟩

/-! ### The start state `dead` -/

/-- `tx, _ := begin(); for c() { use() }; return`. Block 1 is the loop's
header, block 2 its body. -/
def loopAfterBegin : Graph :=
  ⟨[⟨[.begin, .other], [1], [], none⟩,
    ⟨[.other], [2, 3], [0, 2], none⟩,
    ⟨[.other, .other], [1], [1], none⟩,
    ⟨[.other], [], [1], none⟩]⟩

theorem loopAfterBegin_wf : loopAfterBegin.wf = true := by decide

/-- With the blocks after the entry starting `closed`, the back edge of the
loop keeps its header closed, though the transaction is open on every path to
the use. -/
theorem startClosed_incomplete :
    (loopAfterBegin.stateAt .startClosed outside 2 0).status = .closed ∧
    (∃ t, loopAfterBegin.Reaches 2 0 t ∧ Takes .outside t) ∧
    ∀ t, loopAfterBegin.Reaches 2 0 t → Takes .outside t → Opens .outside t :=
  have h := (Graph.inside_iff loopAfterBegin_wf .outside (b := 2) (i := 0) (by decide)).1
    (by decide)
  ⟨by decide, h.1, h.2⟩

/-! ### A call that never returns -/

/-- `tx, _ := begin(); if c() { tx.Commit(); log.Fatal() }; use()`, built as if
`log.Fatal` returned: block 1 goes on to block 2. -/
def fatalReturns : Graph :=
  ⟨[⟨[.begin, .other], [1, 2], [], none⟩,
    ⟨[.ends, .exit], [2], [0], none⟩,
    ⟨[.other], [], [0, 1], none⟩]⟩

/-- The same function, built with `log.Fatal` known not to return. -/
def fatalAfterCommit : Graph :=
  ⟨[⟨[.begin, .other], [1, 2], [], none⟩,
    ⟨[.ends, .exit], [], [0], none⟩,
    ⟨[.other], [], [0], none⟩]⟩

theorem fatalAfterCommit_wf : fatalAfterCommit.wf = true := by decide

/-- A walk of `fatalReturns` is a walk of `fatalAfterCommit`: no path leaves
the block of `log.Fatal`. -/
theorem fatalReturns_walk {b : Nat} {t : List Ev} (h : Walk fatalReturns b t) :
    Walk fatalAfterCommit b t := by
  induction h with
  | entry => exact .entry
  | @next p q t _ hq hx ih =>
    match p, hq, hx with
    | 0, hq, hx => exact Walk.next ih (by simpa [fatalReturns, fatalAfterCommit, Graph.blk] using hq) hx
    | 1, _, hx => exact absurd (by decide) hx
    | 2, hq, _ => simp [fatalReturns, Graph.blk] at hq
    | _ + 3, hq, _ => simp [fatalReturns, Graph.blk, Graph.default_block] at hq

/-- Without the `Panic` that ends the block of a call that never returns,
`solve` takes the path through the commit and `log.Fatal` to the use, and
leaves the use outside, though on every path that reaches it the transaction
is open. -/
theorem noReturn_needed :
    fatalReturns.wf = false ∧
    (fatalReturns.stateAt .real outside 2 0).status = .closed ∧
    (∃ t, fatalReturns.Reaches 2 0 t ∧ Takes .outside t) ∧
    ∀ t, fatalReturns.Reaches 2 0 t → Takes .outside t → Opens .outside t := by
  have hon := (Graph.inside_iff fatalAfterCommit_wf .outside (b := 2) (i := 0)
    (by decide)).1 (by decide)
  refine ⟨by decide, by decide,
    ⟨_, ⟨by decide, _, Walk.next .entry (q := 2) (by decide) (by decide), rfl⟩, by decide⟩, ?_⟩
  rintro t ⟨hi, t₀, ht₀, rfl⟩ hk
  exact hon.2 _ ⟨hi, t₀, fatalReturns_walk ht₀, rfl⟩ hk

end Txbypass.Region
