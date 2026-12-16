import Txbypass.Memory.Sound

/-!
# `Stored` ends on every graph

Each call of `LastStored` from `loaded` puts a new load in `sl`, and each step
back to the predecessors puts a new block in `sb`. Neither set loses a member.
So the depth of the calls is at most about the number of loads times the
number of blocks, and `Graph.fuel` is more than that: the port never runs
out, and makes the calls Go makes.
-/

namespace Txbypass.Memory

theorem countP_le {α : Type} (p q : α → Bool) :
    ∀ l : List α, (∀ x ∈ l, q x = true → p x = true) → l.countP q ≤ l.countP p
  | [], _ => by simp
  | x :: l, h => by
    have ih := countP_le p q l (fun y hy => h y (List.mem_cons_of_mem _ hy))
    simp only [List.countP_cons]
    have := h x List.mem_cons_self
    cases hq : q x <;> cases hp : p x <;> simp_all <;> omega

theorem countP_lt {α : Type} (p q : α → Bool) :
    ∀ l : List α, (∀ x ∈ l, q x = true → p x = true) → (∃ x ∈ l, p x = true ∧ q x = false) →
      l.countP q < l.countP p
  | [], _, ⟨_, hx, _⟩ => by simp at hx
  | x :: l, h, ⟨y, hy, hpy, hqy⟩ => by
    have hle := countP_le p q l (fun z hz => h z (List.mem_cons_of_mem _ hz))
    simp only [List.countP_cons]
    rcases List.mem_cons.1 hy with rfl | hy
    · simp [hpy, hqy]; omega
    · have ih := countP_lt p q l (fun z hz => h z (List.mem_cons_of_mem _ hz)) ⟨y, hy, hpy, hqy⟩
      have := h x List.mem_cons_self
      cases hq : q x <;> cases hp : p x <;> simp_all <;> omega


/-- The load points whose value is not in `sl`. -/
def Graph.unseenL (g : Graph) (sl : List Nat) : Nat :=
  g.points.countP fun p => match g.instrAt p.1 p.2 with
    | .load _ v => !decide (v ∈ sl)
    | _ => false

/-- The blocks not in `sb`. -/
def Graph.unseenB (g : Graph) (sb : List Nat) : Nat := (List.range g.n).countP fun b => !decide (b ∈ sb)

theorem Graph.unseenL_mono (g : Graph) {sl sl' : List Nat} (h : sl ⊆ sl') : g.unseenL sl' ≤ g.unseenL sl := by
  apply countP_le
  intro p _ hq
  split at hq <;> simp_all
  exact fun hv => hq (h hv)

theorem Graph.unseenL_lt (g : Graph) {sl : List Nat} {x b i a : Nat} (hlo : g.loadOf x = some (b, i, a))
    (hx : x ∉ sl) : g.unseenL (x :: sl) < g.unseenL sl := by
  obtain ⟨hb, hi, hat⟩ := loadOf_some hlo
  apply countP_lt
  · intro p _ hq
    split at hq <;> simp_all
  · exact ⟨(b, i), mem_points.2 ⟨hb, hi⟩, by simp [hat, hx], by simp [hat]⟩

theorem Graph.unseenB_mono (g : Graph) {sb sb' : List Nat} (h : sb ⊆ sb') : g.unseenB sb' ≤ g.unseenB sb := by
  apply countP_le
  intro p _ hq
  simp_all
  exact fun hv => hq (h hv)

theorem Graph.unseenB_lt (g : Graph) {sb : List Nat} {b : Nat} (hb : b < g.n) (hs : b ∉ sb) :
    g.unseenB (b :: sb) < g.unseenB sb := by
  apply countP_lt
  · intro p _ hq; simp_all
  · exact ⟨b, List.mem_range.2 hb, by simp [hs], by simp⟩

theorem Graph.unseenB_le (g : Graph) (sb : List Nat) : g.unseenB sb ≤ g.n := by
  have := List.countP_le_length (p := fun b => !decide (b ∈ sb)) (l := List.range g.n)
  simpa [unseenB] using this

theorem Graph.unseenL_le (g : Graph) (sl : List Nat) : g.unseenL sl ≤ g.points.length :=
  List.countP_le_length

/-- Fuel enough for `loaded` from `sl`. -/
def Graph.needL (g : Graph) (sl : List Nat) : Nat := (g.n + 3) * g.unseenL sl + 1

/-- Fuel enough for `lastStored` from `sl` and `sb`. -/
def Graph.needS (g : Graph) (sl sb : List Nat) : Nat := (g.n + 3) * g.unseenL sl + g.unseenB sb + 3

theorem Graph.fold_ends {g : Graph} {var : Variant} {f a : Nat} {sl sb : List Nat}
    (hS : ∀ sl' sb' b i a, sl ⊆ sl' → sb ⊆ sb' → b < g.n →
      ∃ r, g.lastStored var f sl' sb' b i a = some r ∧ sl' ⊆ r.2.1 ∧ sb' ⊆ r.2.2) :
    ∀ (ps : List Nat), (∀ p ∈ ps, p < g.n) → ∀ (r : Option (Bool × List Nat × List Nat)) sl₀ sb₀,
      r = some (true, sl₀, sb₀) ∨ r = some (false, sl₀, sb₀) → sl ⊆ sl₀ → sb ⊆ sb₀ →
      ∃ r', ps.foldl (g.predStep var f a) r = some r' ∧ sl₀ ⊆ r'.2.1 ∧ sb₀ ⊆ r'.2.2
  | [], _, r, sl₀, sb₀, hr, _, _ => by
    rcases hr with rfl | rfl <;> exact ⟨_, rfl, fun _ h => h, fun _ h => h⟩
  | p :: ps, hps, r, sl₀, sb₀, hr, hl, hb => by
    simp only [List.foldl_cons]
    rcases hr with rfl | rfl
    · obtain ⟨⟨c, sl₁, sb₁⟩, hc, h1, h2⟩ := hS sl₀ sb₀ p _ a hl hb (hps p List.mem_cons_self)
      have hstep : g.predStep var f a (some (true, sl₀, sb₀)) p = some (c, sl₁, sb₁) := hc
      rw [hstep]
      obtain ⟨r', h, h3, h4⟩ := fold_ends hS ps (fun q hq => hps q (List.mem_cons_of_mem _ hq))
        (some (c, sl₁, sb₁)) sl₁ sb₁ (by cases c <;> simp) (fun _ h => h1 (hl h)) (fun _ h => h2 (hb h))
      exact ⟨r', h, fun _ h => h3 (h1 h), fun _ h => h4 (h2 h)⟩
    · have hstep : g.predStep var f a (some (false, sl₀, sb₀)) p = some (false, sl₀, sb₀) := rfl
      rw [hstep, predStep_stuck g var f a ps _ (fun _ _ h => by simp at h)]
      exact ⟨_, rfl, fun _ h => h, fun _ h => h⟩

theorem Graph.ends {g : Graph} (hwf : g.wf = true) (var : Variant) : ∀ f : Nat,
    (∀ sl x, g.needL sl ≤ f → ∃ r, g.loaded var f sl x = some r ∧ sl ⊆ r.2) ∧
    (∀ sl sb b i a, b < g.n → g.needS sl sb ≤ f →
      ∃ r, g.lastStored var f sl sb b i a = some r ∧ sl ⊆ r.2.1 ∧ sb ⊆ r.2.2)
  | 0 => ⟨fun _ _ h => by simp [needL] at h, fun _ _ _ _ _ _ h => by simp [needS] at h⟩
  | f + 1 => by
    obtain ⟨ihL, ihS⟩ := ends hwf var f
    constructor
    · intro sl x hf
      rw [loaded]
      by_cases hx : x ∈ g.acc
      · simp only [hx, ite_true]; exact ⟨_, rfl, fun _ h => h⟩
      simp only [hx, ite_false]
      match hlo : g.loadOf x with
      | none => exact ⟨_, rfl, fun _ h => h⟩
      | some (b, i, a) =>
        simp only
        by_cases hs : x ∈ sl
        · simp only [hs, ite_true]; exact ⟨_, rfl, fun _ h => h⟩
        simp only [hs, ite_false]
        have hlt := g.unseenL_lt hlo hs
        have hB := g.unseenB_le []
        have : g.needS (x :: sl) [] ≤ f := by
          simp only [needL, needS] at hf ⊢
          have := Nat.mul_le_mul_left (g.n + 3) (Nat.succ_le_of_lt hlt)
          rw [Nat.mul_succ] at this
          omega
        obtain ⟨⟨r, sl', sb'⟩, h, h1, _⟩ := ihS _ [] b i a (loadOf_some hlo).1 this
        rw [h]
        exact ⟨_, rfl, fun _ h => h1 (List.mem_cons_of_mem _ h)⟩
    · intro sl sb b i a hb hf
      rw [lastStored]
      match hls : g.lastStore b i a with
      | some y =>
        simp only
        obtain ⟨⟨r, sl'⟩, h, h1⟩ := ihL sl y (by simp only [needL, needS] at hf ⊢; omega)
        rw [h]
        exact ⟨_, rfl, h1, fun _ h => h⟩
      | none =>
        simp only
        by_cases he : (g.blk b).preds.isEmpty
        · simp only [he, ite_true]; exact ⟨_, rfl, fun _ h => h, fun _ h => h⟩
        simp only [he, ite_false, Bool.false_eq_true]
        by_cases ho : var = .ownBlock
        · simp only [ho, ite_true]; exact ⟨_, rfl, fun _ h => h, fun _ h => h⟩
        simp only [ho, ite_false]
        by_cases hs : b ∈ sb
        · simp only [hs, ite_true]; exact ⟨_, rfl, fun _ h => h, fun _ h => h⟩
        simp only [hs, ite_false]
        have hlt := g.unseenB_lt hb hs
        have hS : ∀ sl' sb' c i a, sl ⊆ sl' → (b :: sb) ⊆ sb' → c < g.n →
            ∃ r, g.lastStored var f sl' sb' c i a = some r ∧ sl' ⊆ r.2.1 ∧ sb' ⊆ r.2.2 := by
          intro sl' sb' c i a h1 h2 hc
          refine ihS sl' sb' c i a hc ?_
          have := g.unseenL_mono h1
          have := g.unseenB_mono h2
          have := Nat.mul_le_mul_left (g.n + 3) (g.unseenL_mono h1)
          simp only [needS] at hf ⊢
          omega
        obtain ⟨r', h, h1, h2⟩ := fold_ends hS (g.blk b).preds (fun p hp => (wf_pred hwf hp).1)
          _ sl (b :: sb) (.inl rfl) (fun _ h => h) (fun _ h => h)
        exact ⟨r', h, h1, fun _ h => h2 (List.mem_cons_of_mem _ h)⟩

/-- `Stored` answers on every graph that passes the check, within `Graph.fuel`. -/
theorem Graph.stored_ends {g : Graph} (hwf : g.wf = true) (var : Variant) (x : Nat) :
    ∃ r, g.stored var x = some r := by
  have h1 := g.unseenL_le []
  have : g.needL [] ≤ g.fuel := by
    simp only [needL, fuel]
    have := Nat.mul_le_mul_left (g.n + 3) h1
    have : (g.n + 3) * g.points.length + 1 ≤ 2 * (g.points.length + 1) * (g.n + 2) := by
      rw [Nat.mul_right_comm, Nat.mul_succ]
      have := Nat.mul_le_mul_right g.points.length (show g.n + 3 ≤ 2 * (g.n + 2) by omega)
      omega
    omega
  obtain ⟨r, h, _⟩ := (ends hwf var g.fuel).1 [] x this
  exact ⟨r.1, by simp [stored, h]⟩


end Txbypass.Memory
