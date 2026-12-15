import Txbypass.Region.Opens

/-!
# What `Graph.wf` gives the proofs
-/

namespace Txbypass.Region

theorem Graph.default_block : (default : Block) = ⟨[], [], [], none⟩ := rfl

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

theorem Graph.wf_dual {g : Graph} (h : g.wf = true) : g.dual = true := by
  simp only [wf, Bool.and_eq_true] at h
  exact h.1.1

theorem Graph.wf_succ {g : Graph} (h : g.wf = true) {p q : Nat} (hq : q ∈ (g.blk p).succs) :
    q < g.n ∧ p ∈ (g.blk q).preds := by
  have hd := wf_dual h
  simp only [dual, List.all_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq] at hd
  exact (hd p (lt_of_succ hq)).1 q hq

theorem Graph.wf_pred {g : Graph} (h : g.wf = true) {p q : Nat} (hp : p ∈ (g.blk q).preds) :
    q ∈ (g.blk p).succs := by
  have hd := wf_dual h
  simp only [dual, List.all_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq] at hd
  exact ((hd q (lt_of_pred hp)).2 p hp).2

theorem Graph.wf_entry {g : Graph} (h : g.wf = true) : (g.blk 0).preds = [] := by
  simp only [wf, Bool.and_eq_true, List.isEmpty_iff] at h
  exact h.1.2

theorem Graph.wf_blocks {g : Graph} (h : g.wf = true) {b : Nat} (hb : b < g.n) :
    (Instr.exit ∈ (g.blk b).instrs → (g.blk b).succs = []) ∧
      (Instr.begin ∈ (g.blk b).instrs → g.reached b = true) := by
  simp only [wf, Bool.and_eq_true, List.all_eq_true, List.mem_range] at h
  have := h.2 b hb
  simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
    List.isEmpty_iff] at this
  exact ⟨fun hx => this.1.resolve_left (fun hn => hn hx),
    fun hx => this.2.resolve_left (fun hn => hn hx)⟩

/-- A block with a successor holds no `exit`. -/
theorem Graph.wf_no_exit {g : Graph} (h : g.wf = true) {p q : Nat} (hq : q ∈ (g.blk p).succs) :
    Instr.exit ∉ (g.blk p).instrs := by
  intro hx
  rw [(wf_blocks h (lt_of_succ hq)).1 hx] at hq
  simp at hq

/-- Each block `reachStep` adds has a walk. -/
theorem Graph.reachStep_walk (g : Graph) {r : List Nat} (hr : ∀ b ∈ r, ∃ t, Walk g b t) :
    ∀ b ∈ g.reachStep r, ∃ t, Walk g b t := by
  intro q hq
  simp only [reachStep, List.mem_filter, Bool.or_eq_true, decide_eq_true_eq, List.mem_flatMap] at hq
  rcases hq.2 with hq | ⟨p, hp, hs⟩
  · exact hr q hq
  · obtain ⟨t, ht⟩ := hr p hp
    split at hs
    · simp at hs
    · exact ⟨_, Walk.next ht hs (by assumption)⟩

theorem Graph.reachIter_walk (g : Graph) :
    ∀ k (r : List Nat), (∀ b ∈ r, ∃ t, Walk g b t) → ∀ b ∈ g.reachIter k r, ∃ t, Walk g b t
  | 0, _, hr => hr
  | k + 1, _, hr => by
    simp only [reachIter]
    split
    · exact g.reachStep_walk hr
    · exact Graph.reachIter_walk g k _ (g.reachStep_walk hr)

theorem Graph.reached_walk {g : Graph} {b : Nat} (h : g.reached b = true) : ∃ t, Walk g b t := by
  simp only [reached, decide_eq_true_eq] at h
  refine g.reachIter_walk g.n [0] ?_ b h
  intro c hc
  simp only [List.mem_singleton] at hc
  subst hc
  exact ⟨[], .entry⟩

/-- A block that holds the begin has a walk. -/
theorem Graph.wf_begin {g : Graph} (h : g.wf = true) {b : Nat} (hb : Instr.begin ∈ (g.blk b).instrs) :
    ∃ t, Walk g b t := by
  have hlt : b < g.n := by
    rcases Nat.lt_or_ge b g.n with hn | hn
    · exact hn
    · rw [blk_of_ge hn] at hb
      simp [default_block] at hb
  exact reached_walk ((wf_blocks h hlt).2 hb)

end Txbypass.Region
