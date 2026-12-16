import Txbypass.Memory.Sound

/-!
# A no from `Stored` has a run that reads another value

When the port answers no, the step that said no is a real one: a block with
no predecessor and no store, or a store of a value that is neither accepted
nor a load that holds. A load or a block met again answers yes, so it never
says no. Each step back is an edge, so the steps make a run, and on it the
load reads a value the test does not accept (`Graph.BadAt`).

A load stored in another block needs a path from it to the store that does
not run the load again. `Graph.wf` gives one (`Graph.avoid_walk`).
-/

namespace Txbypass.Memory


/-- Some run reaches instruction `i` of block `b` with no accepted value at `a`. -/
def Graph.BadAt (g : Graph) (b i a : Nat) : Prop := ∃ t, g.Reaches b i t ∧ (g.exec t).mem a = false

/-- `x` is not accepted, and is no load, or a load with a run that reads
another value. -/
def Graph.BadV (g : Graph) (x : Nat) : Prop :=
  x ∉ g.acc ∧ (g.loadOf x = none ∨ ∃ b i a, g.loadOf x = some (b, i, a) ∧ g.BadAt b i a)

theorem Graph.exec_append (g : Graph) (t u : List Instr) : g.exec (t ++ u) = u.foldl g.exec1 (g.exec t) := by
  simp [exec, List.foldl_append]

theorem Graph.foldl_reg (g : Graph) {y : Nat} :
    ∀ (u : List Instr) (m : Mach), (∀ a, Instr.load a y ∉ u) → (u.foldl g.exec1 m).reg y = m.reg y
  | [], _, _ => rfl
  | ins :: u, m, h => by
    simp only [List.foldl_cons]
    rw [foldl_reg g u _ (fun a ha => h a (List.mem_cons_of_mem _ ha))]
    cases ins with
    | store => rfl
    | load a v =>
      have : v ≠ y := fun e => h a (by simp [e])
      simp [exec1, upd, Ne.symm this]
    | other => rfl

theorem Graph.foldl_mem (g : Graph) {a : Nat} (u : List Instr) :
    lastStoreIn a u = none → ∀ m : Mach, (u.foldl g.exec1 m).mem a = m.mem a := by
  induction u using snoc_ind with
  | nil => intro _ _; rfl
  | snoc u ins ih =>
    intro h m
    rw [lastStoreIn_snoc] at h
    rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
    cases ins with
    | store a' v =>
      by_cases ha : a' = a
      · simp [ha] at h
      · simp only [ha, ite_false] at h
        simp [exec1, upd, Ne.symm ha, ih h m]
    | load => exact ih h m
    | other => exact ih h m

theorem Graph.lastStoreIn_some {a y : Nat} (l : List Instr) :
    lastStoreIn a l = some y → ∃ l₁ l₂, l = l₁ ++ .store a y :: l₂ ∧ lastStoreIn a l₂ = none := by
  induction l using snoc_ind with
  | nil => intro h; simp [lastStoreIn] at h
  | snoc l ins ih =>
    intro h
    rw [lastStoreIn_snoc] at h
    have keep : ∀ ins' : Instr, (∀ l', lastStoreIn a (l' ++ [ins']) = lastStoreIn a l') →
        ins' = ins → lastStoreIn a l = some y →
        ∃ l₁ l₂, l ++ [ins] = l₁ ++ .store a y :: l₂ ∧ lastStoreIn a l₂ = none := by
      intro ins' hk he h'
      subst he
      obtain ⟨l₁, l₂, rfl, hn⟩ := ih h'
      exact ⟨l₁, l₂ ++ [ins'], by simp, by rw [hk, hn]⟩
    cases ins with
    | store a' v =>
      by_cases ha : a' = a
      · simp only [ha, ite_true, Option.some.injEq] at h
        subst h ha
        exact ⟨l, [], rfl, rfl⟩
      · simp only [ha, ite_false] at h
        exact keep _ (fun l' => by rw [lastStoreIn_snoc]; simp [ha]) rfl h
    | load a' v => exact keep _ (fun l' => by rw [lastStoreIn_snoc]) rfl h
    | other => exact keep _ (fun l' => by rw [lastStoreIn_snoc]) rfl h

theorem Graph.mem_drop_idx {l : List Instr} {m : Nat} {ins : Instr} (h : ins ∈ l.drop m) :
    ∃ k, m ≤ k ∧ ∃ hk : k < l.length, l[k] = ins := by
  obtain ⟨n, hn, he⟩ := List.mem_iff_getElem.1 h
  simp only [List.length_drop] at hn
  exact ⟨m + n, Nat.le_add_right _ _, by omega, by simpa [List.getElem_drop] using he⟩

/-- A load of `y` sits only where `loadOf` finds it: not in another block. -/
theorem Graph.noLoad_blk {g : Graph} (hwf : g.wf = true) {y by_ iy ay c : Nat}
    (hlo : g.loadOf y = some (by_, iy, ay)) (hc : c ≠ by_) {ins : Instr}
    (hi : ins ∈ (g.blk c).instrs) : ∀ a', ins ≠ .load a' y := by
  rintro a' rfl
  obtain ⟨i, h⟩ := wf_load_mem hwf hi
  rw [hlo] at h
  simp only [Option.some.injEq, Prod.mk.injEq] at h
  exact hc h.1.symm

/-- Nor at another index of its block. -/
theorem Graph.noLoad_idx {g : Graph} (hwf : g.wf = true) {y by_ iy ay k : Nat}
    (hlo : g.loadOf y = some (by_, iy, ay)) (hk : k ≠ iy) (hl : k < (g.blk by_).instrs.length) :
    ∀ a', (g.blk by_).instrs[k] ≠ .load a' y := by
  intro a' he
  have h := wf_load_unique hwf (by rw [List.getElem?_eq_getElem hl, he])
  rw [hlo] at h
  simp only [Option.some.injEq, Prod.mk.injEq] at h
  exact hk h.2.1.symm

/-- After a run reads `y` from an unaccepted value, and runs no load of `y`
again, `y` is not accepted. -/
theorem Graph.reg_after_load {g : Graph} {t : List Instr} {a y : Nat} (hm : (g.exec t).mem a = false)
    (u : List Instr) (hu : ∀ ins ∈ u, ∀ a', ins ≠ .load a' y) :
    (g.exec (t ++ [.load a y] ++ u)).reg y = false := by
  rw [exec_append, foldl_reg g u _ (fun a' ha => hu _ ha a' rfl), exec_snoc]
  simp [exec1, upd, hm]

/-- A store of `y` that is the last before instruction `i` of block `b`, where
`y` is not accepted, gives a run that finds no accepted value there. -/
theorem Graph.badAt_store {g : Graph} (hwf : g.wf = true) {b i a y : Nat} (hb : b < g.n)
    (hi : i ≤ (g.blk b).instrs.length) (hls : g.lastStore b i a = some y) (hy : g.BadV y) :
    g.BadAt b i a := by
  obtain ⟨l₁, l₂, hl, hn⟩ := lastStoreIn_some _ hls
  have hlen := congrArg List.length hl
  simp only [List.length_take, List.length_append, List.length_cons] at hlen
  have hl₁ : l₁ = (g.blk b).instrs.take l₁.length := by
    have := congrArg (List.take l₁.length) hl
    rw [List.take_take, List.take_left' rfl, Nat.min_eq_left (by omega)] at this
    exact this.symm
  have hj : l₁.length < (g.blk b).instrs.length := by
    have h2 := congrArg List.length hl
    simp only [List.length_take, List.length_append, List.length_cons] at h2
    omega
  have hjs : (g.blk b).instrs[l₁.length] = .store a y := by
    have h3 := congrArg (fun l => l[l₁.length]?) hl
    simp only [List.getElem?_take, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
      List.getElem?_cons_zero] at h3
    have hji : l₁.length < i := by
      have h2 := congrArg List.length hl
      simp only [List.length_take, List.length_append, List.length_cons] at h2
      omega
    simp only [hji, ite_true, List.getElem?_eq_getElem hj, Option.some.injEq] at h3
    exact h3
  have key : ∀ t₀, Walk g b t₀ → g.tag (g.exec (t₀ ++ l₁)) y = false → g.BadAt b i a := by
    intro t₀ hw ht
    refine ⟨_, ⟨hi, t₀, hw, rfl⟩, ?_⟩
    rw [exec_append, hl, List.foldl_append, List.foldl_cons, foldl_mem g _ hn, ← exec_append]
    simpa [exec1, upd] using ht
  obtain ⟨hacc, hy⟩ := hy
  rcases hy with hnl | ⟨by_, iy, ay, hlo, t, ⟨hiy, ty, hwy, rfl⟩, hm⟩
  · obtain ⟨t₀, hw⟩ := wf_walk hwf hb
    exact key t₀ hw (by simp [tag, hacc, isLoad, hnl])
  · obtain ⟨_, hiy', hat⟩ := loadOf_some hlo
    rw [instrAt_eq hiy'] at hat
    have hpt := wf_point hwf hb hj
    rw [instrAt_eq hj, hjs] at hpt
    simp only at hpt
    have hsal := hpt.resolve_left hacc
    simp only [storeAfterLoad, hlo, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hsal
    have hsplit : (g.blk by_).instrs = (g.blk by_).instrs.take iy ++ [.load ay y] ++
        (g.blk by_).instrs.drop (iy + 1) := by
      rw [← hat, ← take_succ_eq hiy', List.take_append_drop]
    have hdrop : ∀ ins ∈ (g.blk by_).instrs.drop (iy + 1), ∀ a', ins ≠ .load a' y := by
      intro ins hins
      obtain ⟨k, hk, hkl, rfl⟩ := mem_drop_idx hins
      exact noLoad_idx hwf hlo (by omega) hkl
    rcases hsal with ⟨rfl, hlt⟩ | ⟨⟨hne, _⟩, hav⟩
    · refine key ty hwy ?_
      have : ty ++ l₁ = ty ++ (g.blk by_).instrs.take iy ++ [.load ay y] ++ l₁.drop (iy + 1) := by
        conv => lhs; rw [← List.take_append_drop (iy + 1) l₁]
        rw [hl₁, List.take_take, Nat.min_eq_left (by omega), take_succ_eq hiy', hat, ← hl₁]
        simp
      rw [this]
      simp only [tag, hacc, decide_false, Bool.false_or, Bool.and_eq_false_imp]
      intro _
      refine reg_after_load hm _ fun ins hins => ?_
      obtain ⟨k, hk, hkl, rfl⟩ := mem_drop_idx hins
      have e : l₁[k] = (g.blk by_).instrs[k]'(by omega) := by
        rw [List.getElem_of_eq hl₁ hkl, List.getElem_take]
      rw [e]
      exact noLoad_idx hwf hlo (by omega) _
    · obtain ⟨_, u, hwu, hnu⟩ := avoid_walk g hav hwy
      refine key _ hwu ?_
      have : ty ++ (g.blk by_).instrs ++ [.other] ++ u ++ l₁ =
          ty ++ (g.blk by_).instrs.take iy ++ [.load ay y] ++
            ((g.blk by_).instrs.drop (iy + 1) ++ [.other] ++ u ++ l₁) := by
        conv => lhs; rw [hsplit]
        simp
      rw [this]
      simp only [tag, hacc, decide_false, Bool.false_or, Bool.and_eq_false_imp]
      intro _
      refine reg_after_load hm _ fun ins hins => ?_
      simp only [List.mem_append, List.mem_singleton] at hins
      rcases hins with ((h | rfl) | h) | h
      · exact hdrop ins h
      · intro a' h; cases h
      · rcases hnu ins h with rfl | ⟨c, hc, hci⟩
        · intro a' h; cases h
        · exact noLoad_blk hwf hlo hc hci
      · have : ins ∈ (g.blk b).instrs := by
          rw [hl₁] at h
          exact List.mem_of_mem_take h
        exact noLoad_blk hwf hlo (Ne.symm hne) this

theorem Graph.fold_false {g : Graph} {f a : Nat} :
    ∀ (ps sl sb sl' sb' : List Nat),
      ps.foldl (g.predStep .real f a) (some (true, sl, sb)) = some (false, sl', sb') →
      ∃ p ∈ ps, ∃ sl₁ sb₁ sl₂ sb₂,
        g.lastStored .real f sl₁ sb₁ p (g.blk p).instrs.length a = some (false, sl₂, sb₂)
  | [], _, _, _, _, h => by simp at h
  | p :: ps, sl, sb, sl', sb', h => by
    simp only [List.foldl_cons] at h
    match hr : g.lastStored .real f sl sb p (g.blk p).instrs.length a with
    | some (true, sl₁, sb₁) =>
      have hstep : g.predStep .real f a (some (true, sl, sb)) p = some (true, sl₁, sb₁) := hr
      rw [hstep] at h
      obtain ⟨q, hq, rest⟩ := fold_false ps sl₁ sb₁ sl' sb' h
      exact ⟨q, List.mem_cons_of_mem _ hq, rest⟩
    | some (false, sl₁, sb₁) => exact ⟨p, List.mem_cons_self, sl, sb, sl₁, sb₁, hr⟩
    | none =>
      have hstep : g.predStep .real f a (some (true, sl, sb)) p = none := hr
      rw [hstep, predStep_stuck g .real f a ps _ (fun _ _ h => by simp at h)] at h
      simp at h

/-- No store to `a` before instruction `i` of `b`: the value at `a` there is what
it was at the start of `b`. -/
theorem Graph.mem_take {g : Graph} {b i a : Nat} (h : g.lastStore b i a = none) (t : List Instr) :
    (g.exec (t ++ (g.blk b).instrs.take i)).mem a = (g.exec t).mem a := by
  rw [exec_append, foldl_mem g _ h]

theorem Graph.neg {g : Graph} (hwf : g.wf = true) : ∀ f : Nat,
    (∀ sl x sl', g.loaded .real f sl x = some (false, sl') → g.BadV x) ∧
    (∀ sl sb b i a sl' sb', b < g.n → i ≤ (g.blk b).instrs.length →
      g.lastStored .real f sl sb b i a = some (false, sl', sb') → g.BadAt b i a)
  | 0 => ⟨fun _ _ _ h => by simp [loaded] at h, fun _ _ _ _ _ _ _ _ _ h => by simp [lastStored] at h⟩
  | f + 1 => by
    obtain ⟨ihL, ihS⟩ := neg hwf f
    constructor
    · intro sl x sl' h
      rw [loaded] at h
      by_cases hx : x ∈ g.acc
      · simp [hx] at h
      simp only [hx, ite_false] at h
      refine ⟨hx, ?_⟩
      match hlo : g.loadOf x with
      | none => exact .inl rfl
      | some (b, i, a) =>
        simp only [hlo] at h
        by_cases hs : x ∈ sl
        · simp [hs] at h
        simp only [hs, ite_false] at h
        match hr : g.lastStored .real f (x :: sl) [] b i a with
        | none => simp [hr] at h
        | some (r, sl'', sb'') =>
          simp only [hr, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          obtain ⟨hb, hi, _⟩ := loadOf_some hlo
          exact .inr ⟨b, i, a, rfl, ihS _ _ _ _ _ _ _ hb (Nat.le_of_lt hi) hr⟩
    · intro sl sb b i a sl' sb' hb hi h
      rw [lastStored] at h
      match hls : g.lastStore b i a with
      | some y =>
        simp only [hls] at h
        match hr : g.loaded .real f sl y with
        | none => simp [hr] at h
        | some (r, sl'') =>
          simp only [hr, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, _, _⟩ := h
          exact badAt_store hwf hb hi hls (ihL _ _ _ hr)
      | none =>
        simp only [hls] at h
        by_cases he : (g.blk b).preds.isEmpty
        · refine ⟨_, ⟨hi, [], Walk.entry hb (by simpa using he), rfl⟩, ?_⟩
          rw [mem_take hls]
          rfl
        simp only [he, ite_false, reduceCtorEq] at h
        by_cases hsb : b ∈ sb
        · simp [hsb] at h
        simp only [hsb, ite_false] at h
        obtain ⟨p, hp, sl₁, sb₁, sl₂, sb₂, hr⟩ := fold_false _ _ _ _ _ h
        obtain ⟨hpn, hbp⟩ := wf_pred hwf hp
        obtain ⟨t, ⟨_, t₀, hw, rfl⟩, hm⟩ := ihS _ _ _ _ _ _ _ hpn (Nat.le_refl _) hr
        refine ⟨_, ⟨hi, _, Walk.next hw hbp, rfl⟩, ?_⟩
        rw [mem_take hls, exec_snoc]
        simpa [List.take_length, exec1] using hm

/-- A no from `Stored` has a run where the load finds another value. -/
theorem Graph.stored_complete {g : Graph} (hwf : g.wf = true) {x : Nat}
    (h : g.stored .real x = some false) : ¬ g.Holds x := by
  unfold stored at h
  match hr : g.loaded .real g.fuel [] x with
  | none => simp [hr] at h
  | some (r, sl') =>
    simp only [hr, Option.map_some, Option.some.injEq] at h
    subst h
    obtain ⟨hacc, hb⟩ := (neg hwf g.fuel).1 _ _ _ hr
    rintro (hx | ⟨b, i, a, hlo, hall⟩)
    · exact hacc hx
    · rcases hb with hn | ⟨b', i', a', hlo', t, ht, hm⟩
      · rw [hlo] at hn; simp at hn
      · rw [hlo] at hlo'
        simp only [Option.some.injEq, Prod.mk.injEq] at hlo'
        obtain ⟨rfl, rfl, rfl⟩ := hlo'
        rw [hall t ht] at hm
        simp at hm


end Txbypass.Memory
