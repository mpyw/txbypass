import Txbypass.Handle.Theorems
import Txbypass.Closer.Hold

/-!
# `mayHold` answers yes only for a run

The port is in `Hold.lean`.

`mayHold_sound`: on any graph, when `mayHold` answers yes, some run of
the value gives a handle stored where the transaction is. A run is the one of
`Handle/Run.lean`, which does not read `Rule.lean`.

`MayHoldExact.lean` has what `mayHold` finds.
-/

namespace Txbypass.Closer

open Txbypass.Handle

/-! ### A run of the answer's root is a run of the value -/

theorem scan_mem {var : Variant} {g : Graph} {way near : List Nat} {v : Nat} :
    ∀ {qs : List Path} {s s' : Scan}, var.scan g way near v s qs = some s' →
      (∀ P, s'.1 = some P → s.1 = some P ∨ P ∈ qs) ∧
      (∀ P, s'.2 = some P → s.2 = some P ∨ P ∈ qs) := by
  intro qs
  induction qs with
  | nil => intro s s' h; simp [Variant.scan] at h; subst h; simp
  | cons q qs ih =>
    intro s s' h
    simp only [Variant.scan] at h
    cases hs : var.scanStep g way near v s q with
    | none => simp [hs] at h
    | some s1 =>
      simp only [hs] at h
      obtain ⟨h1, h2⟩ := ih h
      have step : (∀ P, s1.1 = some P → s.1 = some P ∨ P = q) ∧
          (∀ P, s1.2 = some P → s.2 = some P ∨ P = q) := by
        obtain ⟨p0, b0⟩ := s
        unfold Variant.scanStep at hs
        split at hs
        · cases b0 with
          | none =>
            simp at hs; subst hs
            exact ⟨fun P hP => .inl hP, fun P hP => .inr (by simpa using hP.symm)⟩
          | some b =>
            simp only at hs
            split at hs
            · simp at hs; subst hs
              exact ⟨fun P hP => .inl hP, fun P hP => .inr (by simpa using hP.symm)⟩
            · simp at hs; subst hs
              exact ⟨fun P hP => .inl hP, fun P hP => .inl hP⟩
        · cases p0 with
          | none =>
            simp at hs; subst hs
            exact ⟨fun P hP => .inr (by simpa using hP.symm), fun P hP => .inl hP⟩
          | some p =>
            simp only at hs
            split at hs
            · simp at hs; subst hs
              exact ⟨fun P hP => .inr (by simpa using hP.symm), fun P hP => .inl hP⟩
            · simp at hs
      refine ⟨fun P hP => ?_, fun P hP => ?_⟩
      · rcases h1 P hP with h | h
        · rcases step.1 P h with h' | rfl
          · exact .inl h'
          · exact .inr (by simp)
        · exact .inr (by simp [h])
      · rcases h2 P hP with h | h
        · rcases step.2 P h with h' | rfl
          · exact .inl h'
          · exact .inr (by simp)
        · exact .inr (by simp [h])

theorem samePhi_mem {var : Variant} {g : Graph} {way near : List Nat} {v : Nat} {qs : List Path}
    {P : Path} (h : var.samePhi g way near v qs = some P) : P ∈ qs := by
  unfold Variant.samePhi at h
  cases hs : var.scan g way near v (none, none) qs with
  | none => simp [hs] at h
  | some s' =>
    obtain ⟨p, back⟩ := s'
    obtain ⟨h1, h2⟩ := scan_mem hs
    simp only [hs] at h
    cases p with
    | some p0 =>
      simp at h; subst h
      simpa using h1 p0 rfl
    | none =>
      cases back with
      | none => simp at h
      | some b =>
        simp only at h
        split at h
        · simp at h
        · simp at h; subst h
          simpa using h2 b rfl

/-- A run of the root `of` names, followed by the fields it names, is a run
of the value. -/
theorem ofF_lift {g : Graph} :
    ∀ (f : Nat) (W N : List Nat) (v : Nat) {r : Nat} {gs : List Nat},
      Run g [] (g.ofF .real f W N v).base r gs →
        Run g [] v r (gs ++ (g.ofF .real f W N v).fields) := by
  intro f
  induction f with
  | zero => intro W N v r gs h; simpa [Graph.ofF] using h
  | succ f ih =>
    intro W N v r gs h
    simp only [Graph.ofF] at h ⊢
    cases hn : g.node v with
    | root => simp only [hn] at h ⊢; simpa using h
    | copy x =>
      simp only [hn] at h ⊢
      exact .copy (by simp) hn (ih W N x h)
    | field x i =>
      simp only [hn, Path.with] at h ⊢
      have := Run.field (W := []) (by simp) hn (ih W _ x h)
      simpa using this
    | var x =>
      simp only [hn] at h ⊢
      by_cases hv : v ∈ W
      · simp only [hv, ↓reduceIte] at h ⊢; simpa using h
      · simp only [hv, ↓reduceIte] at h ⊢
        exact .var (by simp) hn (ih (v :: W) (v :: N) x h)
    | phi es =>
      simp only [hn] at h ⊢
      by_cases hv : v ∈ W
      · simp only [hv, ↓reduceIte] at h ⊢; simpa using h
      · simp only [hv, ↓reduceIte] at h ⊢
        cases hs : Variant.real.samePhi g (v :: W) (v :: N) v (es.map (g.ofF .real f (v :: W) (v :: N))) with
        | none => simp only [hs, Option.getD_none] at h ⊢; simpa using h
        | some P =>
          simp only [hs, Option.getD_some] at h ⊢
          obtain ⟨e, he, rfl⟩ := List.mem_map.mp (samePhi_mem hs)
          exact .phi (by simp) hn he (ih (v :: W) (v :: N) e h)

theorem of_lift {g : Graph} {v r : Nat} {gs : List Nat} (h : Run g [] (g.of v).base r gs) :
    Run g [] v r (gs ++ (g.of v).fields) := ofF_lift _ _ _ _ h

/-! ### Soundness -/

theorem foldl_true {g : Graph} {var : HoldVariant} {txs : List Path} {f : Nat} {fs : List Nat} :
    ∀ (es : List Nat) (acc : Bool × List Nat),
      (es.foldl (fun acc e => if acc.1 then acc else mayHoldF g var txs f acc.2 fs e) acc).1 = true →
        acc.1 = true ∨ ∃ e ∈ es, ∃ S, (mayHoldF g var txs f S fs e).1 = true := by
  intro es
  induction es with
  | nil => intro acc h; exact .inl h
  | cons e es ih =>
    intro acc h
    simp only [List.foldl_cons] at h
    rcases ih _ h with h' | ⟨e', he', S, hS⟩
    · by_cases ha : acc.1 = true
      · exact .inl ha
      · simp only [ha, Bool.false_eq_true, ↓reduceIte] at h'
        exact .inr ⟨e, by simp, acc.2, h'⟩
    · exact .inr ⟨e', by simp [he'], S, hS⟩

/-- When `mayHold` answers yes for `v` with the fields `fs` after it, some
run of the value, followed by `fs`, gives a handle stored where one of the
transactions is. Each transaction's handle is a value `of` gives as itself,
as the result of a begin is. -/
theorem mayHoldF_sound {g : Graph} {var : HoldVariant} {txs : List Path}
    (htx : ∀ t ∈ txs, g.node t.base = .root) :
    ∀ (f : Nat) (seen fs : List Nat) (v : Nat), (mayHoldF g var txs f seen fs v).1 = true →
      ∃ r gs, Run g [] v r gs ∧ ∃ t ∈ txs, stored ⟨r, gs ++ fs⟩ t = true := by
  intro f
  induction f with
  | zero => intro seen fs v h; simp [mayHoldF] at h
  | succ f ih =>
    intro seen fs v h
    simp only [mayHoldF] at h
    by_cases hit : txs.any (stored ⟨(g.of v).base, (g.of v).fields ++ fs⟩) = true
    · obtain ⟨t, ht, hst⟩ := List.any_eq_true.mp hit
      have hb : (g.of v).base = t.base := by
        simp only [stored, Bool.and_eq_true, beq_iff_eq] at hst; exact hst.1
      have hroot : g.node (g.of v).base = .root := hb ▸ htx t ht
      refine ⟨(g.of v).base, [] ++ (g.of v).fields, of_lift (.root hroot), t, ht, ?_⟩
      simpa using hst
    · simp only [hit, Bool.false_eq_true, ↓reduceIte] at h
      by_cases hv : var = .noPhi
      · simp [hv] at h
      · simp only [hv, ↓reduceIte] at h
        cases hn : g.node (g.of v).base with
        | phi es =>
          simp only [hn] at h
          by_cases hc : ((decide (var = .noField) && !(g.of v).fields.isEmpty) ||
              decide ((g.of v).base ∈ seen)) = true
          · simp [hc] at h
          · simp only [hc, Bool.false_eq_true, ↓reduceIte] at h
            rcases foldl_true es _ h with h' | ⟨e, he, S, hS⟩
            · simp at h'
            · obtain ⟨r, gs, hrun, t, ht, hst⟩ := ih S _ e hS
              have hP : Run g [] (g.of v).base r gs := .phi (by simp) hn he hrun
              refine ⟨r, gs ++ (g.of v).fields, of_lift hP, t, ht, ?_⟩
              simpa using hst
        | root => simp [hn] at h
        | copy _ => simp [hn] at h
        | field _ _ => simp [hn] at h
        | var _ => simp [hn] at h

theorem mayHold_sound {g : Graph} {var : HoldVariant} {txs : List Path}
    (htx : ∀ t ∈ txs, g.node t.base = .root) {v : Nat} (h : mayHold g var txs v = true) :
    ∃ r gs, Run g [] v r gs ∧ ∃ t ∈ txs, stored ⟨r, gs⟩ t = true := by
  simpa using mayHoldF_sound htx _ _ _ _ h

end Txbypass.Closer
