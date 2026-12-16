import Txbypass.Memory.Closed
import Txbypass.Memory.Stored

/-!
# A yes from `Stored` holds on every run

When the port answers yes, the loads it saw and the block ends it read form
a closed set (`Graph.Closed`), and `Graph.closed_runs` proves that such a set
holds on every run.

`Graph.Inv` is what one call leaves behind. A block it is still walking back
from, in `sb`, is taken to hold, as Go takes it, and the set is closed only
once the call that put it there is done. That call is `LastStored` from
`loaded`, which starts with no block seen, so its answer is closed.
-/

namespace Txbypass.Memory


/-- What a call that answered yes leaves behind, from `sl` and `sb` to `sl'` and
`sb'`, for address `a`: the block ends `B` it read. Each is justified, or is
a block still walked back from. Each new load is justified, and each new
block's predecessors are in `B`. -/
def Graph.Inv (g : Graph) (sl sb sl' sb' : List Nat) (a : Nat) (B : List (Nat × Nat)) : Prop :=
  sl ⊆ sl' ∧ sb ⊆ sb' ∧
  (∀ pa ∈ B, (pa.2 = a ∧ pa.1 ∈ sb' ∧ g.lastStore pa.1 (g.blk pa.1).instrs.length a = none) ∨
      g.JustPt sl' B pa.1 (g.blk pa.1).instrs.length pa.2) ∧
  (∀ y ∈ sl', y ∉ sl → g.JustL sl' B y) ∧
  (∀ p ∈ sb', p ∉ sb → (g.blk p).preds ≠ [] ∧ ∀ q ∈ (g.blk p).preds, (q, a) ∈ B)

theorem Graph.Inv.refl (g : Graph) (sl sb : List Nat) (a : Nat) : g.Inv sl sb sl sb a [] :=
  ⟨fun _ h => h, fun _ h => h, fun _ h => by simp at h, fun _ h h' => absurd h h',
    fun _ h h' => absurd h h'⟩

theorem Graph.Inv.trans {g : Graph} {sl₀ sb₀ sl₁ sb₁ sl₂ sb₂ : List Nat} {a : Nat}
    {B₁ B₂ : List (Nat × Nat)} (h₁ : g.Inv sl₀ sb₀ sl₁ sb₁ a B₁) (h₂ : g.Inv sl₁ sb₁ sl₂ sb₂ a B₂) :
    g.Inv sl₀ sb₀ sl₂ sb₂ a (B₁ ++ B₂) := by
  obtain ⟨hl₁, hb₁, hB₁, hL₁, hP₁⟩ := h₁
  obtain ⟨hl₂, hb₂, hB₂, hL₂, hP₂⟩ := h₂
  have s₁ : B₁ ⊆ B₁ ++ B₂ := fun _ h => List.mem_append_left _ h
  have s₂ : B₂ ⊆ B₁ ++ B₂ := fun _ h => List.mem_append_right _ h
  refine ⟨fun _ h => hl₂ (hl₁ h), fun _ h => hb₂ (hb₁ h), ?_, ?_, ?_⟩
  · intro pa hpa
    rcases List.mem_append.1 hpa with h | h
    · rcases hB₁ pa h with ⟨e, hm, hn⟩ | hj
      · exact .inl ⟨e, hb₂ hm, hn⟩
      · exact .inr (hj.mono hl₂ s₁)
    · rcases hB₂ pa h with ⟨e, hm, hn⟩ | hj
      · exact .inl ⟨e, hm, hn⟩
      · exact .inr (hj.mono (fun _ h => h) s₂)
  · intro y hy hy₀
    by_cases h : y ∈ sl₁
    · exact (hL₁ y h hy₀).mono hl₂ s₁
    · exact (hL₂ y hy h).mono (fun _ h => h) s₂
  · intro p hp hp₀
    by_cases h : p ∈ sb₁
    · exact ⟨(hP₁ p h hp₀).1, fun q hq => s₁ ((hP₁ p h hp₀).2 q hq)⟩
    · exact ⟨(hP₂ p hp h).1, fun q hq => s₂ ((hP₂ p hp h).2 q hq)⟩

theorem Graph.Inv.cons {g : Graph} {sl sb sl' sb' : List Nat} {a : Nat} {B : List (Nat × Nat)}
    (h : g.Inv sl sb sl' sb' a B) {pa : Nat × Nat}
    (hpa : g.JustPt sl' B pa.1 (g.blk pa.1).instrs.length pa.2 ∨ pa ∈ B) :
    g.Inv sl sb sl' sb' a (pa :: B) := by
  obtain ⟨hl, hb, hB, hL, hP⟩ := h
  have s : B ⊆ pa :: B := fun _ h => List.mem_cons_of_mem _ h
  have hold : ∀ x ∈ B, (x.2 = a ∧ x.1 ∈ sb' ∧ g.lastStore x.1 (g.blk x.1).instrs.length a = none) ∨
      g.JustPt sl' (pa :: B) x.1 (g.blk x.1).instrs.length x.2 := fun x hx =>
    (hB x hx).imp_right fun hj => hj.mono (fun _ h => h) s
  refine ⟨hl, hb, ?_, fun y hy hy' => (hL y hy hy').mono (fun _ h => h) s,
    fun p hp hp' => ⟨(hP p hp hp').1, fun q hq => s ((hP p hp hp').2 q hq)⟩⟩
  intro x hx
  rcases List.mem_cons.1 hx with rfl | hx
  · rcases hpa with hj | hm
    · exact .inr (hj.mono (fun _ h => h) s)
    · exact hold x hm
  · exact hold x hx

/-- What a call of `loaded` started from no block seen leaves is closed. -/
theorem Graph.Inv.widen {g : Graph} {sl sl' : List Nat} {a₀ : Nat} {B : List (Nat × Nat)}
    (h : g.Inv sl [] sl' [] a₀ B) (sb : List Nat) (a : Nat) : g.Inv sl sb sl' sb a B := by
  obtain ⟨hl, _, hB, hL, _⟩ := h
  refine ⟨hl, fun _ h => h, fun pa hpa => ?_, hL, fun _ h h' => absurd h h'⟩
  rcases hB pa hpa with ⟨_, hm, _⟩ | hj
  · simp at hm
  · exact .inr hj

/-- What `lastStored` leaves when it answers yes. -/
def Graph.PostS (g : Graph) (sl sb sl' sb' : List Nat) (b i a : Nat) : Prop :=
  ∃ B, g.Inv sl sb sl' sb' a B ∧
    (g.JustPt sl' B b i a ∨ (i = (g.blk b).instrs.length ∧ (b, a) ∈ B))

/-- What `loaded` leaves when it answers yes. -/
def Graph.PostL (g : Graph) (sl sl' : List Nat) (x : Nat) : Prop :=
  ∃ B, g.Inv sl [] sl' [] 0 B ∧ (x ∈ g.acc ∨ (x ∈ sl' ∧ g.isLoad x = true))

/-- The step of the loop over the predecessors in `lastStored`. -/
abbrev Graph.predStep (g : Graph) (var : Variant) (f a : Nat) (acc : Option (Bool × List Nat × List Nat)) (p : Nat) :
    Option (Bool × List Nat × List Nat) :=
  match acc with
  | some (true, sl, sb) => g.lastStored var f sl sb p (g.blk p).instrs.length a
  | r => r

theorem Graph.predStep_stuck (g : Graph) (var : Variant) (f a : Nat) :
    ∀ (ps : List Nat) (r : Option (Bool × List Nat × List Nat)),
      (∀ sl sb, r ≠ some (true, sl, sb)) → ps.foldl (g.predStep var f a) r = r
  | [], _, _ => rfl
  | p :: ps, r, h => by
    have : g.predStep var f a r p = r := by
      unfold predStep
      split
      · rename_i sl sb; exact absurd rfl (h sl sb)
      · rfl
    simp only [List.foldl_cons, this]
    exact predStep_stuck g var f a ps r h

theorem Graph.post_fold {g : Graph} {f : Nat}
    (hS : ∀ sl sb b i a sl' sb', (sb = [] ∨ i = (g.blk b).instrs.length) →
      g.lastStored .real f sl sb b i a = some (true, sl', sb') → g.PostS sl sb sl' sb' b i a)
    (a : Nat) :
    ∀ (ps sl sb sl' sb' : List Nat),
      ps.foldl (g.predStep .real f a) (some (true, sl, sb)) = some (true, sl', sb') →
      ∃ B, g.Inv sl sb sl' sb' a B ∧ ∀ p ∈ ps, (p, a) ∈ B
  | [], sl, sb, sl', sb', h => by
    simp only [List.foldl_nil, Option.some.injEq, Prod.mk.injEq, true_and] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨[], Inv.refl g sl sb a, fun _ h => by simp at h⟩
  | p :: ps, sl, sb, sl', sb', h => by
    simp only [List.foldl_cons] at h
    match hr : g.lastStored .real f sl sb p (g.blk p).instrs.length a with
    | some (true, sl₁, sb₁) =>
      have hstep : g.predStep .real f a (some (true, sl, sb)) p = some (true, sl₁, sb₁) := hr
      rw [hstep] at h
      obtain ⟨B₁, hi₁, hc₁⟩ := hS sl sb p _ a sl₁ sb₁ (.inr rfl) hr
      obtain ⟨B₂, hi₂, hps⟩ := post_fold hS a ps sl₁ sb₁ sl' sb' h
      have hi := (hi₁.trans hi₂).cons (pa := (p, a)) (by
        rcases hc₁ with hj | ⟨_, hm⟩
        · exact .inl (hj.mono hi₂.1 (fun _ h => List.mem_append_left _ h))
        · exact .inr (List.mem_append_left _ hm))
      refine ⟨_, hi, fun q hq => ?_⟩
      rcases List.mem_cons.1 hq with rfl | hq
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (List.mem_append_right _ (hps q hq))
    | some (false, sl₁, sb₁) =>
      have hstep : g.predStep .real f a (some (true, sl, sb)) p = some (false, sl₁, sb₁) := hr
      rw [hstep, predStep_stuck g .real f a ps _ (fun _ _ h => by simp at h)] at h
      simp at h
    | none =>
      have hstep : g.predStep .real f a (some (true, sl, sb)) p = none := hr
      rw [hstep, predStep_stuck g .real f a ps _ (fun _ _ h => by simp at h)] at h
      simp at h

theorem Graph.post (g : Graph) : ∀ f : Nat,
    (∀ sl x sl', g.loaded .real f sl x = some (true, sl') → g.PostL sl sl' x) ∧
    (∀ sl sb b i a sl' sb', (sb = [] ∨ i = (g.blk b).instrs.length) →
      g.lastStored .real f sl sb b i a = some (true, sl', sb') → g.PostS sl sb sl' sb' b i a)
  | 0 => ⟨fun _ _ _ h => by simp [loaded] at h, fun _ _ _ _ _ _ _ _ h => by simp [lastStored] at h⟩
  | f + 1 => by
    obtain ⟨ihL, ihS⟩ := post g f
    constructor
    · intro sl x sl' h
      rw [loaded] at h
      by_cases hx : x ∈ g.acc
      · simp only [hx, ite_true, Option.some.injEq, Prod.mk.injEq, true_and] at h
        subst h
        exact ⟨[], Inv.refl g sl [] 0, .inl hx⟩
      simp only [hx, ite_false] at h
      match hlo : g.loadOf x with
      | none => simp [hlo] at h
      | some (b, i, a) =>
        simp only [hlo] at h
        by_cases hs : x ∈ sl
        · simp only [hs, ite_true, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨_, rfl⟩ := h
          exact ⟨[], Inv.refl g sl [] 0, .inr ⟨hs, isLoad_iff.2 ⟨_, hlo⟩⟩⟩
        simp only [hs, ite_false] at h
        match hr : g.lastStored .real f (x :: sl) [] b i a with
        | none => simp [hr] at h
        | some (r, sl'', sb'') =>
          simp only [hr, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          obtain ⟨B, ⟨hl, _, hB, hL, hP⟩, hc⟩ := ihS _ _ _ _ _ _ _ (.inl rfl) hr
          have hilt := (loadOf_some hlo).2.1
          refine ⟨B, ⟨fun _ h => hl (List.mem_cons_of_mem _ h), fun _ h => h, ?_, ?_,
            fun _ h => by simp at h⟩, .inr ⟨hl List.mem_cons_self, isLoad_iff.2 ⟨_, hlo⟩⟩⟩
          · intro pa hpa
            rcases hB pa hpa with ⟨e, hm, hn⟩ | hj
            · refine .inr ?_
              have := hP pa.1 hm (by simp)
              unfold JustPt
              rw [e, hn]
              exact this
            · exact .inr hj
          · intro y hy hy'
            by_cases hyx : y = x
            · subst hyx
              intro b' i' a' h'
              rw [hlo] at h'
              simp only [Option.some.injEq, Prod.mk.injEq] at h'
              obtain ⟨rfl, rfl, rfl⟩ := h'
              rcases hc with hj | ⟨he, _⟩
              · exact hj
              · omega
            · exact hL y hy (by simp [hyx, hy'])
    · intro sl sb b i a sl' sb' hpre h
      rw [lastStored] at h
      match hls : g.lastStore b i a with
      | some y =>
        simp only [hls] at h
        match hr : g.loaded .real f sl y with
        | none => simp [hr] at h
        | some (r, sl'') =>
          simp only [hr, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl, rfl⟩ := h
          obtain ⟨B, hi, hy⟩ := ihL _ _ _ hr
          refine ⟨B, hi.widen sb a, .inl ?_⟩
          unfold JustPt
          rw [hls]
          exact hy
      | none =>
        simp only [hls] at h
        by_cases he : (g.blk b).preds.isEmpty
        · simp [he] at h
        simp only [he, ite_false, reduceCtorEq] at h
        by_cases hb : b ∈ sb
        · simp only [hb, ite_true, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨_, rfl, rfl⟩ := h
          have hi : i = (g.blk b).instrs.length := hpre.resolve_left (fun h => by simp [h] at hb)
          refine ⟨[(b, a)], ⟨fun _ h => h, fun _ h => h, ?_, fun _ h h' => absurd h h',
            fun _ h h' => absurd h h'⟩, .inr ⟨hi, List.mem_singleton_self _⟩⟩
          intro pa hpa
          simp only [List.mem_singleton] at hpa
          subst hpa
          exact .inl ⟨rfl, hb, by rw [← hi]; exact hls⟩
        simp only [hb, ite_false] at h
        obtain ⟨B, ⟨hl, hsb, hB, hL, hP⟩, hps⟩ := post_fold ihS a _ sl (b :: sb) sl' sb' h
        have hne : (g.blk b).preds ≠ [] := by simpa using he
        refine ⟨B, ⟨hl, fun _ h => hsb (List.mem_cons_of_mem _ h), hB, hL, ?_⟩, .inl ?_⟩
        · intro p hp hp'
          by_cases hpb : p = b
          · subst hpb; exact ⟨hne, hps⟩
          · exact hP p hp (by simp [hpb, hp'])
        · unfold JustPt
          rw [hls]
          exact ⟨hne, hps⟩

/-- A yes from `Stored` holds on every run. -/
theorem Graph.stored_sound {g : Graph} (hwf : g.wf = true) {x : Nat}
    (h : g.stored .real x = some true) : g.Holds x := by
  unfold stored at h
  match hr : g.loaded .real g.fuel [] x with
  | none => simp [hr] at h
  | some (r, sl') =>
    simp only [hr, Option.map_some, Option.some.injEq] at h
    subst h
    obtain ⟨B, ⟨_, _, hB, hL, _⟩, hx⟩ := (g.post g.fuel).1 _ _ _ hr
    have hc : g.Closed sl' B := by
      refine ⟨fun y hy => hL y hy (by simp), fun pa hpa => ?_⟩
      rcases hB pa hpa with ⟨_, hm, _⟩ | hj
      · simp at hm
      · exact hj
    rcases hx with hacc | ⟨hxs, hxl⟩
    · exact .inl hacc
    · obtain ⟨⟨b, i, a⟩, hlo⟩ := isLoad_iff.1 hxl
      refine .inr ⟨b, i, a, hlo, fun t ht => ?_⟩
      exact (closed_runs hwf hc _ t rfl b i ht).2 a (hc.1 x hxs b i a hlo)


end Txbypass.Memory
