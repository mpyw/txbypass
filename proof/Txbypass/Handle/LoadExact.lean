import Txbypass.Handle.Load
import Txbypass.Handle.Sound

namespace Txbypass.Handle

theorem Load.fixed_iff (s : Load) (v : Nat) : s.fixed v = true ↔ s.Stable v := by
  simp [fixed, Stable]
  constructor
  · rintro ⟨hd, hw⟩ trace
    induction trace with
    | nil => simp [Change.run]
    | cons e es ih =>
      intro h n
      have he := h e (by simp)
      have ht := ih (fun a ha => h a (by simp [ha]))
      cases e with
      | define x =>
        have hx : x ≠ v := by intro eq; subst x; exact hd he
        simp [Change.run, hx, ht]
      | write x =>
        have hx : x ≠ v := by intro eq; subst x; exact hw he
        simp [Change.run, hx, ht]
  · intro h
    constructor
    · intro he
      have := h [.define v] (by simpa using he) 0
      simp [Change.run] at this
    · intro he
      have := h [.write v] (by simpa using he) 0
      simp [Change.run] at this

theorem Load.read_now (s : Load) (way : List Nat) (p : Path) (b : Backs)
    (h : p.base ∉ way) (hne : p.base ≠ s.site) :
    (s.read way p b).1 = p ↔ s.dominates = true ∨ s.Stable p.base := by
  have ne : (⟨s.site, []⟩ : Path) ≠ p := fun eq => hne (by rw [← eq])
  simp only [read, h, ↓reduceIte, ← fixed_iff]
  cases s.dominates <;> cases hf : s.fixed p.base <;> simp_all

theorem Load.read_back (s : Load) (way : List Nat) (p answer : Path) (b : Backs)
    (hd : s.dominates = false) (h : p.base ∈ way) (hne : answer.base ≠ p.base) :
    let r := s.read way p b
    let t := settle p.base answer r.2
    r.1 = p ∧ t.2 p.base = [] ∧
      (t.1 = answer ↔ s.Stable answer.base ∧ ∀ a ∈ b p.base, a.Stable answer.base) := by
  have ne : (⟨p.base, []⟩ : Path) ≠ answer := fun eq => hne (by rw [← eq])
  simp [read, hd, h, settle, List.all_eq_true, fixed_iff]
  split <;> simp_all [fixed_iff]

/-- The root and fields of the stored value come from the graph proof.
For an undominated load that follows it, the root is still the same
instance when the load runs. -/
theorem Graph.load_sound {g : Graph} {v r : Nat} {gs : List Nat}
    (hr : g.node (g.of v).base = .root) (run : Run g [] v r gs)
    (s : Load) (hd : s.dominates = false) (b : Backs) (hne : (g.of v).base ≠ s.site)
    (h : (s.read [] (g.of v) b).1 = g.of v) :
    r = (g.of v).base ∧ gs = (g.of v).fields ∧ s.Stable r := by
  obtain ⟨e, f⟩ := Graph.handle_sound hr run
  exact ⟨e, f, e.symm ▸ ((s.read_now [] _ b (by simp) hne).mp h).resolve_left (by simp [hd])⟩

end Txbypass.Handle
