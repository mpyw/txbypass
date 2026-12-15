import Txbypass.Region.Exact

/-!
# The graphs where `solve` without a guard is wrong

Each guard of `solve` has a graph here where the rule without it is wrong.
`Graph.inside_iff` and `Graph.closed_iff` say what is true of each graph.

| Graph | The guard left out | What goes wrong |
| --- | --- | --- |
| `commitOnBranch` | `join` asks "on every path" (`Variant.someJoin`) | a use after a branch that committed is reported |
| `errChecked` | the failed edge of `err != nil` is closed (`Variant.noFailed`) | a use where the begin failed is reported |
| `loopAfterBegin` | the blocks start `dead` (`Variant.startClosed`) | a use inside a loop is not reported |
| `fatalOnError` | a call that never returns ends its block (`Graph.wf`) | a use after `if err != nil { log.Fatal(err) }` is not reported |
-/

namespace Txbypass.Region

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
    commitOnBranch.stateAt .someJoin .closed 2 0 = .opened ∧
    ∃ t, commitOnBranch.Reaches 2 0 t ∧ ¬ Opens .closed t :=
  ⟨by decide, (Graph.closed_iff commitOnBranch_wf (by decide) (by decide)).1 (by decide)⟩

/-! ### The failed edge of `err != nil` -/

/-- `tx, err := begin(); if err != nil { use(); return }; return`. Block 1 holds
the use. -/
def errChecked : Graph :=
  ⟨[⟨[.begin, .other], [1, 2], [], some 0⟩,
    ⟨[.other, .other], [], [0], none⟩,
    ⟨[.other], [], [0], none⟩]⟩

theorem errChecked_wf : errChecked.wf = true := by decide

/-- Without the failed edge, the use where the begin failed is inside, though
every path to it took the failed edge. -/
theorem noFailed_unsound :
    errChecked.stateAt .noFailed .closed 1 0 = .opened ∧
    ∃ t, errChecked.Reaches 1 0 t ∧ ¬ Opens .closed t :=
  ⟨by decide, (Graph.closed_iff errChecked_wf (by decide) (by decide)).1 (by decide)⟩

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
    loopAfterBegin.stateAt .startClosed .closed 2 0 = .closed ∧
    (∃ t, loopAfterBegin.Reaches 2 0 t) ∧ ∀ t, loopAfterBegin.Reaches 2 0 t → Opens .closed t :=
  have h := (Graph.inside_iff loopAfterBegin_wf (start := .closed) (b := 2) (i := 0)
    (by decide) (by decide)).1 (by decide)
  ⟨by decide, h.1, h.2⟩

/-! ### A call that never returns -/

/-- `tx, err := begin(); if err != nil { log.Fatal(err) }; use()`, built as if
`log.Fatal` returned: block 1 goes on to block 2. -/
def fatalReturns : Graph :=
  ⟨[⟨[.begin, .other], [1, 2], [], some 0⟩,
    ⟨[.other, .exit], [2], [0], none⟩,
    ⟨[.other], [], [0, 1], none⟩]⟩

/-- The same function, built with `log.Fatal` known not to return. -/
def fatalOnError : Graph :=
  ⟨[⟨[.begin, .other], [1, 2], [], some 0⟩,
    ⟨[.other, .exit], [], [0], none⟩,
    ⟨[.other], [], [0], none⟩]⟩

theorem fatalOnError_wf : fatalOnError.wf = true := by decide

/-- A walk of `fatalReturns` is a walk of `fatalOnError`: no path leaves the
block of `log.Fatal`. -/
theorem fatalReturns_walk {b : Nat} {t : List Ev} (h : Walk fatalReturns b t) :
    Walk fatalOnError b t := by
  induction h with
  | entry => exact .entry
  | @next p q t _ hq hx ih =>
    match p, hq, hx with
    | 0, hq, hx => exact Walk.next ih (by simpa [fatalReturns, fatalOnError, Graph.blk] using hq) hx
    | 1, _, hx => exact absurd (by decide) hx
    | 2, hq, _ => simp [fatalReturns, Graph.blk] at hq
    | _ + 3, hq, _ => simp [fatalReturns, Graph.blk, Graph.default_block] at hq

/-- Without the `Panic` that ends the block of a call that never returns,
`solve` takes the path through `log.Fatal` to the use, and leaves the use
outside, though on every path that reaches it the transaction is open. -/
theorem noReturn_needed :
    fatalReturns.wf = false ∧
    fatalReturns.stateAt .real .closed 2 0 = .closed ∧
    (∃ t, fatalReturns.Reaches 2 0 t) ∧ ∀ t, fatalReturns.Reaches 2 0 t → Opens .closed t := by
  have hon := (Graph.inside_iff fatalOnError_wf (start := .closed) (b := 2) (i := 0)
    (by decide) (by decide)).1 (by decide)
  refine ⟨by decide, by decide, ⟨_, by decide, _, Walk.next .entry (q := 2) (by decide) (by decide),
    rfl⟩, ?_⟩
  rintro t ⟨hi, t₀, ht₀, rfl⟩
  exact hon.2 _ ⟨hi, t₀, fatalReturns_walk ht₀, rfl⟩

end Txbypass.Region
