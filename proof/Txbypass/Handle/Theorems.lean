import Txbypass.Handle.Exact

/-!
# The rule, from its runs

`Graph.of_sound` (in `Sound.lean`): on every graph, whatever `of` answers,
every run of the value is a run of the root it names, followed by the fields
it names.

`Graph.of_complete`: on a graph that passes `Graph.exact`, when every run of
a value gives one handle, `of` gives it.

`Graph.of_silent`: when `of` answers a φ-node, two runs give two handles.
-/

namespace Txbypass.Handle

theorem Graph.exact_parts {g : Graph} (h : g.exact = true) :
    g.before = true ∧ g.inRange = true ∧ g.fieldFree = true ∧ g.varFree = true ∧
      g.live = true := by
  simp only [Graph.exact, Graph.wf, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨a, b⟩, c⟩, d⟩, e⟩ := h
  exact ⟨b, a, c, d, e⟩

theorem Graph.of_complete {g : Graph} (h : g.exact = true) {v : Nat} (hv : v < g.n)
    (x : Path) (hx : ∀ r gs, Run g [] v r gs → r = x.base ∧ gs = x.fields) :
    g.of v = x := by
  obtain ⟨hb, hr, hf, hvf, hl⟩ := g.exact_parts h
  have hI : Inv g [] [] v := ⟨by simp [WayOK], List.nodup_nil, by simp, by simp, by simp, by simp⟩
  obtain ⟨r, gs, hrun⟩ := Graph.live_run hl hv
  have := (Graph.ofF_spec hb hr hf hvf hl g.fuel [] [] v hI hv (by
    simp only [List.length_nil, Nat.sub_zero, Graph.fuel]
    omega)).1 x (fun r gs _ h => hx r gs h) ⟨r, gs, by simp, hrun⟩
  exact this

/-- When `of` answers a φ-node, it is not a handle: two runs of the value
give two handles. -/
theorem Graph.of_silent {g : Graph} (h : g.exact = true) {v : Nat} (hv : v < g.n)
    (hphi : g.isPhi (g.of v).base = true) :
    ∃ r1 gs1 r2 gs2, Run g [] v r1 gs1 ∧ Run g [] v r2 gs2 ∧ (r1 ≠ r2 ∨ gs1 ≠ gs2) := by
  obtain ⟨hb, hr, hf, hvf, hl⟩ := g.exact_parts h
  obtain ⟨r, gs, hrun⟩ := Graph.live_run hl hv
  by_cases hex : ∃ r' gs', Run g [] v r' gs' ∧ ¬ (r' = r ∧ gs' = gs)
  · obtain ⟨r', gs', h', hne⟩ := hex
    refine ⟨r, gs, r', gs', hrun, h', ?_⟩
    by_cases e : r = r'
    · right; intro e2; exact hne ⟨e.symm, e2.symm⟩
    · left; exact e
  · exfalso
    have hall : ∀ r' gs', Run g [] v r' gs' → r' = r ∧ gs' = gs :=
      fun r' gs' h' => Classical.byContradiction fun hn => hex ⟨r', gs', h', hn⟩
    have := Graph.of_complete h hv ⟨r, gs⟩ hall
    rw [this] at hphi
    rcases hrun.end_kind with h' | h'
    · simp at h'
    · simp [Graph.isPhi, h'] at hphi

end Txbypass.Handle
