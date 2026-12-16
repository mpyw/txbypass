import Txbypass.Handle.Sound

/-!
# What the loop of `samePhi` returns, for the two lists the completeness
proof meets
-/

namespace Txbypass.Handle

/-- Edges that agree, or came back, leave the handle they agree on. -/
theorem Variant.scan_uniform {var : Variant} {g : Graph} {way near : List Nat} {v : Nat}
    {x : Path} (hx : var.skipped g near v x = false) :
    ∀ (qs : List Path) (s : Scan), (s.1 = none ∨ s.1 = some x) →
      (∀ q ∈ qs, var.skipped g near v q = true ∨ q = x) →
      ∃ s', var.scan g way near v s qs = some s' ∧ (x ∈ qs ∨ s.1 = some x → s'.1 = some x) := by
  intro qs
  induction qs with
  | nil => intro s _ _; exact ⟨s, by simp [Variant.scan], by simp⟩
  | cons q qs ih =>
    intro s hs hq
    obtain ⟨p, back⟩ := s
    have step : ∃ s1, var.scanStep g way near v (p, back) q = some s1 ∧
        (s1.1 = none ∨ s1.1 = some x) ∧ (q = x ∨ p = some x → s1.1 = some x) := by
      unfold Variant.scanStep
      rcases hq q (List.mem_cons_self) with hk | rfl
      · simp only [hk, ↓reduceIte]
        have hq' : q ≠ x := by rintro rfl; simp [hx] at hk
        cases back with
        | none => exact ⟨_, rfl, by simpa using hs, by simp [hq']⟩
        | some b =>
          simp only
          by_cases hb : way.idxOf b.base < way.idxOf q.base
          · simp only [hb, ↓reduceIte]
            exact ⟨_, rfl, by simpa using hs, by simp [hq']⟩
          · simp only [hb, ↓reduceIte]
            exact ⟨_, rfl, by simpa using hs, by simp [hq']⟩
      · simp only [hx]
        simp at hs
        cases p with
        | none => exact ⟨_, rfl, by simp, by simp⟩
        | some p0 =>
          simp at hs
          subst hs
          simp
    obtain ⟨s1, hs1, hs1', hs1''⟩ := step
    obtain ⟨s', hscan, hmem⟩ := ih s1 hs1' (fun q' hq' => hq q' (List.mem_cons_of_mem _ hq'))
    refine ⟨s', ?_, ?_⟩
    · simp [Variant.scan, hs1, hscan]
    · intro h
      rcases h with h | h
      · rcases List.mem_cons.mp h with rfl | h
        · exact hmem (Or.inr (hs1'' (Or.inl rfl)))
        · exact hmem (Or.inl h)
      · exact hmem (Or.inr (hs1'' (Or.inr h)))

/-- Edges that all came back leave the outermost value they came back to. -/
theorem Variant.scan_back {var : Variant} {g : Graph} {way near : List Nat} {v : Nat} :
    ∀ (qs : List Path) (s : Scan), (∀ q ∈ qs, var.skipped g near v q = true) →
      ∃ s', var.scan g way near v s qs = some s' ∧ s'.1 = s.1 ∧
        (∀ q ∈ qs, ∃ b, s'.2 = some b ∧ way.idxOf q.base ≤ way.idxOf b.base) ∧
        (∀ b0, s.2 = some b0 → ∃ b, s'.2 = some b ∧ way.idxOf b0.base ≤ way.idxOf b.base) ∧
        (∀ b, s'.2 = some b → b ∈ qs ∨ s.2 = some b) := by
  intro qs
  induction qs with
  | nil =>
    intro s _
    exact ⟨s, by simp [Variant.scan], rfl, by simp, fun b0 h => ⟨b0, h, Nat.le_refl _⟩,
      fun b h => Or.inr h⟩
  | cons q qs ih =>
    intro s hq
    obtain ⟨p, back⟩ := s
    have hk := hq q List.mem_cons_self
    have step : ∃ s1, var.scanStep g way near v (p, back) q = some s1 ∧ s1.1 = p ∧
        (∃ b, s1.2 = some b ∧ way.idxOf q.base ≤ way.idxOf b.base ∧ (b = q ∨ back = some b)) ∧
        (∀ b0, back = some b0 → ∃ b, s1.2 = some b ∧ way.idxOf b0.base ≤ way.idxOf b.base) := by
      unfold Variant.scanStep
      simp only [hk, ↓reduceIte]
      cases back with
      | none => exact ⟨_, rfl, rfl, ⟨q, rfl, Nat.le_refl _, Or.inl rfl⟩, by simp⟩
      | some b =>
        simp only
        by_cases hb : way.idxOf b.base < way.idxOf q.base
        · simp only [hb, ↓reduceIte]
          exact ⟨_, rfl, rfl, ⟨q, rfl, Nat.le_refl _, Or.inl rfl⟩,
            fun b0 h => by simp at h; subst h; exact ⟨q, rfl, Nat.le_of_lt hb⟩⟩
        · simp only [hb, ↓reduceIte]
          exact ⟨_, rfl, rfl, ⟨b, rfl, by omega, Or.inr rfl⟩,
            fun b0 h => ⟨b0, by simpa using h, Nat.le_refl _⟩⟩
    obtain ⟨s1, hs1, hp1, ⟨b1, hb1, hle1, hsrc1⟩, hback1⟩ := step
    obtain ⟨s', hscan, hp', hall, hmono, hsrc⟩ := ih s1 (fun q' h => hq q' (List.mem_cons_of_mem _ h))
    refine ⟨s', by simp [Variant.scan, hs1, hscan], by simp [hp', hp1], ?_, ?_, ?_⟩
    · intro q' hq'
      rcases List.mem_cons.mp hq' with rfl | hq'
      · obtain ⟨b, hb, hle⟩ := hmono b1 hb1
        exact ⟨b, hb, Nat.le_trans hle1 hle⟩
      · exact hall q' hq'
    · intro b0 h
      obtain ⟨b, hb, hle⟩ := hback1 b0 h
      obtain ⟨b', hb', hle'⟩ := hmono b hb
      exact ⟨b', hb', Nat.le_trans hle hle'⟩
    · intro b hb
      rcases hsrc b hb with h | h
      · exact .inl (List.mem_cons_of_mem _ h)
      · rw [hb1] at h
        simp at h; subst h
        rcases hsrc1 with rfl | h
        · exact .inl List.mem_cons_self
        · exact .inr h

end Txbypass.Handle
