import Txbypass.Memory.Run

/-!
# What `Graph.wf` gives the proofs, and the facts of runs they share
-/

namespace Txbypass.Memory

/-! ### Lists of instructions -/

/-- Induction on a list from its end. -/
theorem snoc_ind {α : Type} {P : List α → Prop} (nil : P [])
    (snoc : ∀ l x, P l → P (l ++ [x])) : ∀ l, P l := by
  intro l
  have : ∀ r : List α, P r.reverse := by
    intro r
    induction r with
    | nil => exact nil
    | cons x r ih => simpa using snoc _ x ih
  simpa using this l.reverse

theorem lastStoreIn_snoc (a : Nat) (l : List Instr) (i : Instr) :
    lastStoreIn a (l ++ [i]) = match i with
      | .store a' v => if a' = a then some v else lastStoreIn a l
      | _ => lastStoreIn a l := by
  simp only [lastStoreIn, List.foldl_append, List.foldl_cons, List.foldl_nil]
  cases i <;> rfl

theorem take_succ_eq {l : List Instr} {i : Nat} (h : i < l.length) :
    l.take (i + 1) = l.take i ++ [l[i]] := by
  rw [List.take_add_one, List.getElem?_eq_getElem h]
  rfl


theorem Graph.exec_snoc (g : Graph) (t : List Instr) (i : Instr) :
    g.exec (t ++ [i]) = g.exec1 (g.exec t) i := by
  simp [exec, List.foldl_append]

theorem Graph.default_block : (default : Block) = ⟨[], [], []⟩ := rfl

theorem Graph.blk_of_ge {g : Graph} {b : Nat} (h : g.n ≤ b) : g.blk b = default := by
  simp [blk, n] at h ⊢
  simp [List.getElem?_eq_none h]

theorem Graph.lt_of_succ {g : Graph} {p q : Nat} (h : q ∈ (g.blk p).succs) : p < g.n := by
  rcases Nat.lt_or_ge p g.n with hp | hp
  · exact hp
  · rw [blk_of_ge hp] at h
    simp [default_block] at h

theorem Graph.lt_of_pred {g : Graph} {p q : Nat} (h : p ∈ (g.blk q).preds) : q < g.n := by
  rcases Nat.lt_or_ge q g.n with hq | hq
  · exact hq
  · rw [blk_of_ge hq] at h
    simp [default_block] at h

theorem Graph.lt_of_instr {g : Graph} {b : Nat} {ins : Instr} (h : ins ∈ (g.blk b).instrs) : b < g.n := by
  rcases Nat.lt_or_ge b g.n with hb | hb
  · exact hb
  · rw [blk_of_ge hb] at h
    simp [default_block] at h

theorem Graph.mem_points {g : Graph} {b i : Nat} :
    (b, i) ∈ g.points ↔ b < g.n ∧ i < (g.blk b).instrs.length := by
  simp [points]

theorem Graph.instrAt_eq {g : Graph} {b i : Nat} (h : i < (g.blk b).instrs.length) :
    g.instrAt b i = (g.blk b).instrs[i] := by
  simp [instrAt, List.getD, List.getElem?_eq_getElem h]

/-- What `loadOf` finds is a load of the value. -/
theorem Graph.loadOf_some {g : Graph} {x b i a : Nat} (h : g.loadOf x = some (b, i, a)) :
    b < g.n ∧ i < (g.blk b).instrs.length ∧ g.instrAt b i = .load a x := by
  obtain ⟨⟨b', i'⟩, hp, hf⟩ := List.exists_of_findSome?_eq_some h
  obtain ⟨hb, hi⟩ := mem_points.1 hp
  simp only at hf
  split at hf
  · rename_i a' v hv
    split at hf
    · simp only [Option.some.injEq, Prod.mk.injEq] at hf
      obtain ⟨rfl, rfl, rfl⟩ := hf
      subst_vars
      exact ⟨hb, hi, hv⟩
    · simp at hf
  · simp at hf

theorem Graph.isLoad_iff {g : Graph} {x : Nat} : g.isLoad x = true ↔ ∃ p, g.loadOf x = some p := by
  simp [isLoad, Option.isSome_iff_exists]

/-! ### `Graph.wf` -/

theorem Graph.wf_dual {g : Graph} (h : g.wf = true) : g.dual = true := by
  simp only [wf, Bool.and_eq_true] at h
  exact h.1.1

theorem Graph.wf_succ {g : Graph} (h : g.wf = true) {p q : Nat} (hq : q ∈ (g.blk p).succs) :
    q < g.n ∧ p ∈ (g.blk q).preds := by
  have hd := wf_dual h
  simp only [dual, List.all_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq] at hd
  exact (hd p (lt_of_succ hq)).1 q hq

theorem Graph.wf_pred {g : Graph} (h : g.wf = true) {p q : Nat} (hp : p ∈ (g.blk q).preds) :
    p < g.n ∧ q ∈ (g.blk p).succs := by
  have hd := wf_dual h
  simp only [dual, List.all_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq] at hd
  exact (hd q (lt_of_pred hp)).2 p hp

theorem Graph.wf_reached {g : Graph} (h : g.wf = true) {b : Nat} (hb : b < g.n) : b ∈ g.reachedSet := by
  simp only [wf, Bool.and_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq] at h
  exact h.1.2 b hb

theorem Graph.wf_point {g : Graph} (h : g.wf = true) {b i : Nat} (hb : b < g.n)
    (hi : i < (g.blk b).instrs.length) :
    match g.instrAt b i with
    | .load a v => g.loadOf v = some (b, i, a)
    | .store _ v => v ∈ g.acc ∨ g.storeAfterLoad b i v = true
    | .other => True := by
  simp only [wf, Bool.and_eq_true, List.all_eq_true] at h
  have := h.2 (b, i) (mem_points.2 ⟨hb, hi⟩)
  simp only at this
  split
  · rename_i a v hv
    rw [hv] at this
    simpa using this
  · rename_i a v hv
    rw [hv] at this
    simpa using this
  · trivial

/-- A value has one load. -/
theorem Graph.wf_load_unique {g : Graph} (h : g.wf = true) {b i a x : Nat}
    (hl : (g.blk b).instrs[i]? = some (.load a x)) : g.loadOf x = some (b, i, a) := by
  have hi : i < (g.blk b).instrs.length := by
    rcases Nat.lt_or_ge i (g.blk b).instrs.length with hi | hi
    · exact hi
    · simp [List.getElem?_eq_none hi] at hl
  have hb : b < g.n := lt_of_instr (List.mem_of_getElem? hl)
  have := wf_point h hb hi
  have he : g.instrAt b i = .load a x := by
    rw [instrAt_eq hi]
    simpa [List.getElem?_eq_getElem hi] using hl
  rw [he] at this
  exact this

/-- A load of `x` in block `b` is the one `loadOf` finds. -/
theorem Graph.wf_load_mem {g : Graph} (h : g.wf = true) {b a x : Nat}
    (hl : Instr.load a x ∈ (g.blk b).instrs) :
    ∃ i, g.loadOf x = some (b, i, a) := by
  obtain ⟨i, hi, he⟩ := List.getElem_of_mem hl
  exact ⟨i, wf_load_unique h (by simp [List.getElem?_eq_getElem hi, he])⟩

/-! ### Searches forward -/

/-- What the forward search adds keeps a property its start has, when every
edge it takes keeps it. -/
theorem Graph.fwdIter_mem (g : Graph) (avoid : Option Nat) (P : Nat → Prop)
    (hstep : ∀ p q, P p → q ∈ (g.blk p).succs → avoid ≠ some q → P q) :
    ∀ k (r : List Nat), (∀ c ∈ r, P c) → ∀ q ∈ g.fwdIter avoid k r, P q
  | 0, _, hr => hr
  | k + 1, r, hr => by
    simp only [fwdIter]
    refine fwdIter_mem g avoid P hstep k _ ?_
    intro q hq
    simp only [fwdStep, List.mem_filter, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq,
      List.mem_flatMap, bne_iff_ne, ne_eq] at hq
    rcases hq.2.1 with hq' | ⟨p, hp, hs⟩
    · exact hr q hq'
    · exact hstep p q (hr p hp) hs hq.2.2

/-- Every block of a graph that passes the check has a run to it. -/
theorem Graph.wf_walk {g : Graph} (h : g.wf = true) {b : Nat} (hb : b < g.n) : ∃ t, Walk g b t := by
  refine g.fwdIter_mem none (fun c => ∃ t, Walk g c t) ?_ g.n g.entries ?_ b (wf_reached h hb)
  · rintro p q ⟨t, ht⟩ hq _
    exact ⟨_, Walk.next ht hq⟩
  · intro c hc
    simp only [entries, List.mem_filter, List.mem_range, List.isEmpty_iff] at hc
    exact ⟨[], Walk.entry hc.1 hc.2⟩

/-- Instructions of blocks other than `d`, and edges. -/
def Graph.NotIn (g : Graph) (d : Nat) (u : List Instr) : Prop :=
  ∀ ins ∈ u, ins = .other ∨ ∃ c, c ≠ d ∧ ins ∈ (g.blk c).instrs

theorem Graph.NotIn.append {g : Graph} {d : Nat} {u v : List Instr} (hu : g.NotIn d u) (hv : g.NotIn d v) :
    g.NotIn d (u ++ v) := by
  intro ins hi
  rcases List.mem_append.1 hi with h | h
  · exact hu ins h
  · exact hv ins h

/-- A block in `avoidSet d` is reached from `d` by a path that does not pass
`d` again. -/
theorem Graph.avoid_walk (g : Graph) {d c : Nat} (hc : c ∈ g.avoidSet d) {t : List Instr}
    (hw : Walk g d t) :
    c ≠ d ∧ ∃ u, Walk g c (t ++ (g.blk d).instrs ++ [.other] ++ u) ∧ g.NotIn d u := by
  refine g.fwdIter_mem (some d)
    (fun c => c ≠ d ∧ ∃ u, Walk g c (t ++ (g.blk d).instrs ++ [.other] ++ u) ∧ g.NotIn d u)
    ?_ g.n _ ?_ c hc
  · rintro p q ⟨hpd, u, hu, hn⟩ hq hqd
    refine ⟨fun h => hqd (by rw [h]), u ++ (g.blk p).instrs ++ [.other], ?_, ?_⟩
    · have := Walk.next hu hq
      simpa [List.append_assoc] using this
    · refine (hn.append ?_).append ?_
      · intro ins hi
        exact .inr ⟨p, hpd, hi⟩
      · intro ins hi
        simp at hi
        exact .inl hi
  · intro c hc
    simp only [List.mem_filter, bne_iff_ne, ne_eq] at hc
    refine ⟨hc.2, [], ?_, fun _ h => by simp at h⟩
    simpa using Walk.next hw hc.1

/-- A run to a block that `d` dominates ran the instructions of `d`. -/
theorem Graph.dominates_walk {g : Graph} (h : g.wf = true) {d c₀ : Nat} (hd : g.dominates d c₀ = true)
    {c : Nat} {t : List Instr} (hw : Walk g c t) (hc : c ∈ g.backSet d c₀) (hcd : c ≠ d) :
    ∀ ins ∈ (g.blk d).instrs, ins ∈ t := by
  simp only [dominates, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, decide_eq_true_eq,
    Bool.not_eq_true', List.isEmpty_eq_false_iff] at hd
  induction hw with
  | entry _ hp =>
    rcases hd.2 _ hc with h' | ⟨h', _⟩
    · exact absurd h' hcd
    · exact absurd hp h'
  | @next p q t hw hq ih =>
    have hpq := (wf_succ h hq).2
    rcases hd.2 _ hc with h' | ⟨_, hall⟩
    · exact absurd h' hcd
    have hp : p ∈ g.backSet d c₀ := by simpa using hall p hpq
    intro ins hi
    by_cases hpd : p = d
    · subst hpd
      simp [hi]
    · simp [ih hp hpd ins hi]


end Txbypass.Memory
