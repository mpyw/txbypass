import Txbypass.Region.BodyExact

/-!
# The bodies where a rule for the ways out is wrong

`Body.inside_iff` and `Body.yieldEnds_iff` say what is true of each body.

| Body | The rule | What goes wrong |
| --- | --- | --- |
| `commitInBody` | no second solve from `closed` (`BodyVariant.noReentry`) | a use before the commit is inside, though the next iteration reaches it committed |
| `useAfterEnd` | a use in the body read where its closure is made, as before #109 | a use after a rollback in the same iteration is reported |
| `endThenReturn` | every end counts (`BodyVariant.everyEnd`, #98) | a rollback that returns closes the region after the loop |
| `endThenReturn` | only the ways out that go on count, in a helper (#111) | a helper that rolls back and returns does end its parameter |
| `endThenBreak` | a `break` read as a `return` (`BodyVariant.jumpAsRet`, #110, #123) | a rollback before a `break` is dropped |
-/

namespace Txbypass.Region

open Body

/-- `for x := range seq { use(tx); tx.Commit() }`. -/
def commitInBody : Body :=
  ⟨⟨[⟨[.other, .ends, .other], [], [], none⟩]⟩, [.next]⟩

theorem commitInBody_wf : commitInBody.wf = true := by decide

theorem commitInBody_reaches : commitInBody.LoopReaches 0 0 [] :=
  ⟨[], [], .nil, ⟨by decide, [], .entry, rfl⟩, rfl⟩

/-- Without the second solve, the use is inside, though the second iteration
reaches it after the commit. -/
theorem noReentry_unsound :
    (commitInBody.insideAt .noReentry 0 0).status = .opened ∧
    ¬ ∀ t, commitInBody.LoopReaches 0 0 t → Opens .inside t :=
  ⟨by decide, fun h => absurd ((inside_iff commitInBody_wf (by decide)).2
    ⟨⟨_, commitInBody_reaches⟩, h⟩) (by decide)⟩

/-- `for x := range seq { tx.Rollback(); use(tx) }`. -/
def useAfterEnd : Body :=
  ⟨⟨[⟨[.ends, .other, .other], [], [], none⟩]⟩, [.next]⟩

theorem useAfterEnd_wf : useAfterEnd.wf = true := by decide

/-- The use is open where the closure is made, but no run of the loop reaches
it open: reading it there gives a false report. -/
theorem atClosure_unsound : ¬ ∀ t, useAfterEnd.LoopReaches 0 1 t → Opens .inside t := by
  intro h
  have := (inside_iff useAfterEnd_wf (b := 0) (i := 1) (by decide)).2
    ⟨⟨_, [], _, .nil, ⟨by decide, [], .entry, rfl⟩, rfl⟩, h⟩
  exact absurd this (by decide)

/-- `for x := range seq { if c() { tx.Rollback(); return err } }`. Block 1
returns from the function, block 2 is the next iteration. -/
def endThenReturn : Body :=
  ⟨⟨[⟨[.other], [1, 2], [], none⟩, ⟨[.ends, .other], [], [0], none⟩,
    ⟨[.other], [], [0], none⟩]⟩, [.none, .ret, .next]⟩

theorem endThenReturn_wf : endThenReturn.wf = true := by decide

/-- Counting every end closes the region after the loop, though no run after
which the function goes on has ended the transaction. -/
theorem everyEnd_incomplete :
    endThenReturn.yieldEnds .everyEnd = true ∧
    ¬ ∃ l, endThenReturn.GoesOnRun l ∧ ¬ Opens .inside l :=
  ⟨by decide, fun h => absurd ((yieldEnds_iff endThenReturn_wf).2 h) (by decide)⟩

/-- A run that rolls back and returns: in a helper, the parameter has ended
when it returns, though `yieldEnds` leaves the run out. -/
theorem retRun_closes :
    endThenReturn.yieldEnds .real = false ∧
    ∃ l, endThenReturn.RetRun l ∧ ¬ Opens .inside l := by
  refine ⟨by decide, _, ⟨[], _, 1, .nil, Walk.next .entry (by decide) (by decide), rfl, rfl⟩, ?_⟩
  have hw : Walk endThenReturn.g 1 _ := Walk.next .entry (by decide) (by decide)
  exact (notOpens_iff (((noBegin_iters endThenReturn_wf .nil).append
    (noBegin_walk endThenReturn_wf hw)).append (noBegin_instrs endThenReturn_wf 1))).2 (by decide)

/-- `for x := range seq { if c() { tx.Rollback(); break } }`. -/
def endThenBreak : Body :=
  ⟨⟨[⟨[.other], [1, 2], [], none⟩, ⟨[.ends, .other], [], [0], none⟩,
    ⟨[.other], [], [0], none⟩]⟩, [.none, .jump, .next]⟩

theorem endThenBreak_wf : endThenBreak.wf = true := by decide

/-- Read as a `return`, the `break` leaves the region open after the loop,
though a run that breaks has rolled back. -/
theorem jumpAsRet_unsound :
    endThenBreak.yieldEnds .jumpAsRet = false ∧
    ∃ l, endThenBreak.GoesOnRun l ∧ ¬ Opens .inside l :=
  ⟨by decide, (yieldEnds_iff endThenBreak_wf).1 (by decide)⟩

end Txbypass.Region
