import Txbypass.Memory.Wf

/-!
# A set of loads and block ends that justify each other holds on every run

`Stored` answers yes when its walk back met nothing but accepted values, and
loads and blocks it had met already. A load or a block met again is taken to
hold. `Graph.Closed L B` is what the walk leaves behind when it answers
yes: each load in `L` and each block end in `B` is justified by one step back,
to an accepted value, a load in `L`, or predecessors in `B`.

`Graph.closed_runs` proves that such a set holds on every run, by induction
on the length of the run. A run starts with nothing stored, so a step back
that ends at the start of a run is no justification. That is why the
answer of a loop is sound: a run is finite, and every load it reads was
justified by something earlier in it.
-/

namespace Txbypass.Memory


/-- One step back from instruction `i` of block `b`, for address `a`: the last
store before it stores an accepted value or a load in `L`, or there is no
store and every predecessor's end is in `B`. -/
def Graph.JustPt (g : Graph) (L : List Nat) (B : List (Nat × Nat)) (b i a : Nat) : Prop :=
  match g.lastStore b i a with
  | some y => y ∈ g.acc ∨ (y ∈ L ∧ g.isLoad y = true)
  | none => (g.blk b).preds ≠ [] ∧ ∀ p ∈ (g.blk b).preds, (p, a) ∈ B

def Graph.JustL (g : Graph) (L : List Nat) (B : List (Nat × Nat)) (x : Nat) : Prop :=
  ∀ b i a, g.loadOf x = some (b, i, a) → g.JustPt L B b i a

def Graph.Closed (g : Graph) (L : List Nat) (B : List (Nat × Nat)) : Prop :=
  (∀ x ∈ L, g.JustL L B x) ∧ ∀ pa ∈ B, g.JustPt L B pa.1 (g.blk pa.1).instrs.length pa.2

theorem Graph.JustPt.mono {g : Graph} {L L' : List Nat} {B B' : List (Nat × Nat)} {b i a : Nat}
    (hL : L ⊆ L') (hB : B ⊆ B') (h : g.JustPt L B b i a) : g.JustPt L' B' b i a := by
  unfold JustPt at *
  split at h <;> rename_i heq
  · exact h.imp_right fun h => ⟨hL h.1, h.2⟩
  · exact ⟨h.1, fun p hp => hB (h.2 p hp)⟩

theorem Graph.JustL.mono {g : Graph} {L L' : List Nat} {B B' : List (Nat × Nat)} {x : Nat}
    (hL : L ⊆ L') (hB : B ⊆ B') (h : g.JustL L B x) : g.JustL L' B' x :=
  fun b i a hx => (h b i a hx).mono hL hB

theorem Graph.lastStore_succ {g : Graph} {b i a : Nat} (hi : i < (g.blk b).instrs.length) :
    g.lastStore b (i + 1) a = match (g.blk b).instrs[i] with
      | .store a' v => if a' = a then some v else g.lastStore b i a
      | _ => g.lastStore b i a := by
  rw [lastStore, take_succ_eq hi, lastStoreIn_snoc]
  rfl

theorem Graph.exec_reg_of_not_load (g : Graph) (m : Mach) {ins : Instr} {y : Nat}
    (h : ∀ a, ins ≠ .load a y) : (g.exec1 m ins).reg y = m.reg y := by
  cases ins with
  | store => rfl
  | load a v =>
    have : v ≠ y := fun e => h a (by rw [e])
    simp [exec1, upd, Ne.symm this]
  | other => rfl

theorem Graph.exec_mem_of_not_store (g : Graph) (m : Mach) {ins : Instr} {a : Nat}
    (h : ∀ v, ins ≠ .store a v) : (g.exec1 m ins).mem a = m.mem a := by
  cases ins with
  | store a' v =>
    have : a' ≠ a := fun e => h v (by rw [e])
    simp [exec1, upd, Ne.symm this]
  | load => rfl
  | other => rfl

/-- A closed set holds on every run: each load in `L` that ran read an
accepted value, and each point it justifies finds one. -/
theorem Graph.closed_runs {g : Graph} (hwf : g.wf = true) {L : List Nat} {B : List (Nat × Nat)}
    (hc : g.Closed L B) : ∀ n t, t.length = n → ∀ b i, g.Reaches b i t →
      (∀ y ∈ L, (∃ a, Instr.load a y ∈ t) → (g.exec t).reg y = true) ∧
      ∀ a, g.JustPt L B b i a → (g.exec t).mem a = true := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
  rintro t rfl b i ⟨hi, t₀, hw, rfl⟩
  cases i with
  | zero =>
    simp only [List.take_zero, List.append_nil]
    cases hw with
    | entry _ hp =>
      refine ⟨fun y _ ⟨a, ha⟩ => by simp at ha, fun a hj => ?_⟩
      unfold JustPt at hj
      simp [lastStore, lastStoreIn] at hj
      exact absurd hp hj.1
    | @next p _ t₁ hw' hq =>
      have hr : g.Reaches p (g.blk p).instrs.length (t₁ ++ (g.blk p).instrs) :=
        ⟨Nat.le_refl _, t₁, hw', by simp⟩
      obtain ⟨ihR, ihM⟩ := ih _ (by simp) _ rfl p _ hr
      have he : g.exec (t₁ ++ (g.blk p).instrs ++ [.other]) = g.exec (t₁ ++ (g.blk p).instrs) := by
        rw [exec_snoc]; rfl
      rw [he]
      refine ⟨fun y hy ⟨a, ha⟩ => ihR y hy ⟨a, ?_⟩, fun a hj => ?_⟩
      · simp only [List.mem_append, List.mem_singleton, reduceCtorEq, or_false] at ha
        simpa using ha
      · unfold JustPt at hj
        simp only [lastStore, List.take_zero, lastStoreIn, List.foldl_nil] at hj
        exact ihM a (hc.2 _ (hj.2 p (wf_succ hwf hq).2))
  | succ i =>
    have hi' : i < (g.blk b).instrs.length := hi
    have hr : g.Reaches b i (t₀ ++ (g.blk b).instrs.take i) := ⟨Nat.le_of_lt hi', t₀, hw, rfl⟩
    have ht : t₀ ++ (g.blk b).instrs.take (i + 1) =
        (t₀ ++ (g.blk b).instrs.take i) ++ [(g.blk b).instrs[i]] := by
      rw [take_succ_eq hi', List.append_assoc]
    rw [ht]
    obtain ⟨ihR, ihM⟩ := ih _ (by rw [ht]; simp; omega) _ rfl b i hr
    generalize hins : (g.blk b).instrs[i] = ins
    rw [exec_snoc]
    constructor
    · intro y hy ⟨a, ha⟩
      by_cases hl : ∃ a', ins = .load a' y
      · obtain ⟨a', ha'⟩ := hl
        have hlo : g.loadOf y = some (b, i, a') :=
          wf_load_unique hwf (by rw [List.getElem?_eq_getElem hi', hins, ha'])
        have hm := ihM a' (hc.1 y hy b i a' hlo)
        rw [ha']
        simp [exec1, upd, hm]
      · have hn : ∀ a', ins ≠ .load a' y := fun a' e => hl ⟨a', e⟩
        rw [exec_reg_of_not_load g _ hn]
        refine ihR y hy ⟨a, ?_⟩
        rcases List.mem_append.1 ha with h | h
        · exact h
        · simp only [List.mem_singleton] at h
          exact absurd h.symm (hn a)
    · intro a hj
      unfold JustPt at hj
      rw [lastStore_succ hi', hins] at hj
      by_cases hs : ∃ v, ins = .store a v
      · obtain ⟨v, hv⟩ := hs
        rw [hv] at hj
        simp only [ite_true] at hj
        rw [hv]
        simp only [exec1, upd, ite_true, tag, Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true]
        by_cases hacc : v ∈ g.acc
        · exact .inl hacc
        rcases hj with hacc' | ⟨hvL, hvl⟩
        · exact absurd hacc' hacc
        · refine .inr ⟨hvl, ihR v hvL ?_⟩
          obtain ⟨⟨bv, iv, av⟩, hlo⟩ := isLoad_iff.1 hvl
          obtain ⟨hbv, hiv, hat⟩ := loadOf_some hlo
          have hpt := wf_point hwf (lt_of_instr (List.getElem_mem hi')) hi'
          rw [instrAt_eq hi', hins, hv] at hpt
          simp only at hpt
          have hsal := hpt.resolve_left hacc
          simp only [storeAfterLoad, hlo, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hsal
          rw [instrAt_eq hiv] at hat
          refine ⟨av, ?_⟩
          rcases hsal with ⟨rfl, hlt⟩ | ⟨⟨hne, hdom⟩, _⟩
          · refine List.mem_append_right _ ?_
            rw [← hat]
            exact List.mem_iff_getElem.2 ⟨iv, by simp; omega, by simp⟩
          · have hd' := hdom
            simp only [dominates, Bool.and_eq_true, decide_eq_true_eq] at hd'
            exact List.mem_append_left _
              (dominates_walk hwf hdom hw hd'.1 (Ne.symm hne) _ (hat ▸ List.getElem_mem hiv))
      · have hn : ∀ v, ins ≠ .store a v := fun v e => hs ⟨v, e⟩
        rw [exec_mem_of_not_store g _ hn]
        refine ihM a ?_
        unfold JustPt
        cases ins with
        | store a' v =>
          have : a' ≠ a := fun e => hn v (by rw [e])
          simpa [this] using hj
        | load => exact hj
        | other => exact hj


end Txbypass.Memory
