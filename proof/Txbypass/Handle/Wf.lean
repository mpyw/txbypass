import Txbypass.Handle.Run

/-!
# What `Graph.wf` and `Graph.exact` give

Each check in `Model.lean` is a `Bool`. This file turns each into the fact the
proofs use.
-/

namespace Txbypass.Handle

theorem Graph.sub_iterSet (g : Graph) (k : Nat) :
    ∀ S : List Nat, S ⊆ g.iterSet k S := by
  induction k with
  | zero => intro S; exact fun _ h => h
  | succ k ih =>
    intro S x hx
    apply ih
    simp [Graph.stepSet, List.mem_eraseDups]
    exact Or.inl hx

theorem Graph.Reach.mem_closed {g : Graph} {S : List Nat}
    (hc : ∀ x ∈ S, ∀ y ∈ g.succs x, y ∈ S) {b c : Nat} (hb : b ∈ S) (h : Reach g b c) :
    c ∈ S := by
  induction h with
  | refl => exact hb
  | tail _ hy ih => exact hc _ ih _ hy

/-- A value that passes `acyclicAt` is on no cycle. -/
theorem Graph.not_cyc_of_acyclicAt {g : Graph} {v : Nat} (h : g.acyclicAt v = true) :
    ¬ g.Cyc v := by
  rintro ⟨y, hy, hr⟩
  simp only [Graph.acyclicAt, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq,
    Bool.not_eq_true'] at h
  obtain ⟨hc, hv0⟩ := h
  have hv : v ∉ g.reachSet v := by
    generalize g.reachSet v = S at hv0
    intro hm
    have := List.elem_eq_true_of_mem hm
    have h2 : S.contains v = true := this
    rw [h2] at hv0
    exact Bool.noConfusion hv0
  have hy' : y ∈ g.reachSet v := g.sub_iterSet g.n _ hy
  have := Graph.Reach.mem_closed (S := g.reachSet v)
    (fun x hx z hz => by simpa using hc x hx z hz) hy' hr
  exact hv this

theorem Graph.node_lt {g : Graph} {v : Nat} (h : g.node v ≠ .root) : v < g.n := by
  rcases Nat.lt_or_ge v g.n with hl | hl
  · exact hl
  · exfalso
    apply h
    have hn : g.nodes[v]? = none := List.getElem?_eq_none (by unfold Graph.n at hl; omega)
    simp [Graph.node, List.getD_eq_getElem?_getD, hn]

/-- No field selection is on a cycle. -/
theorem Graph.fieldFree_spec {g : Graph} (h : g.fieldFree = true) {u x i : Nat}
    (hn : g.node u = .field x i) : ¬ g.Cyc u := by
  have hu : u < g.n := g.node_lt (by simp [hn])
  simp only [Graph.fieldFree, List.all_eq_true, List.mem_range] at h
  have := h u hu
  rw [hn] at this
  exact g.not_cyc_of_acyclicAt this

theorem Graph.varFree_spec {g : Graph} (h : g.varFree = true) {u x : Nat}
    (hn : g.node u = .var x) : ¬ g.Cyc u := by
  have hu : u < g.n := g.node_lt (by simp [hn])
  simp only [Graph.varFree, List.all_eq_true, List.mem_range] at h
  have := h u hu
  rw [hn] at this
  exact g.not_cyc_of_acyclicAt this

theorem Graph.before_copy {g : Graph} (h : g.before = true) {v x : Nat}
    (hn : g.node v = .copy x) : x < v := by
  have hv : v < g.n := g.node_lt (by simp [hn])
  simp only [Graph.before, List.all_eq_true, List.mem_range] at h
  have := h v hv
  rw [hn] at this
  simpa using this

theorem Graph.before_field {g : Graph} (h : g.before = true) {v x i : Nat}
    (hn : g.node v = .field x i) : x < v := by
  have hv : v < g.n := g.node_lt (by simp [hn])
  simp only [Graph.before, List.all_eq_true, List.mem_range] at h
  have := h v hv
  rw [hn] at this
  simpa using this

theorem Graph.inRange_succ {g : Graph} (h : g.inRange = true) {v x : Nat} (hv : v < g.n)
    (hx : x ∈ g.succs v) : x < g.n := by
  simp only [Graph.inRange, List.all_eq_true, List.mem_range] at h
  have := h v hv
  simpa using this x hx

/-- Every value of a graph that passes `live` has a run. -/
theorem Graph.live_run {g : Graph} (h : g.live = true) {v : Nat} (hv : v < g.n) :
    ∃ r gs, Run g [] v r gs := by
  have key : ∀ k, ∀ v ∈ g.liveSet k, ∃ r gs, Run g [] v r gs := by
    intro k
    induction k with
    | zero => intro v hv; simp [Graph.liveSet] at hv
    | succ k ih =>
      intro v hv
      simp only [Graph.liveSet, Graph.liveStep, List.mem_filter] at hv
      obtain ⟨_, hv⟩ := hv
      cases hn : g.node v with
      | root => exact ⟨v, [], .root hn⟩
      | copy x =>
        rw [hn] at hv
        obtain ⟨r, gs, h'⟩ := ih x (by simpa using hv)
        exact ⟨r, gs, .copy (by simp) hn h'⟩
      | field x i =>
        rw [hn] at hv
        obtain ⟨r, gs, h'⟩ := ih x (by simpa using hv)
        exact ⟨r, _, .field (by simp) hn h'⟩
      | var x =>
        rw [hn] at hv
        obtain ⟨r, gs, h'⟩ := ih x (by simpa using hv)
        exact ⟨r, gs, .var (by simp) hn h'⟩
      | phi es =>
        rw [hn] at hv
        simp only [List.any_eq_true, decide_eq_true_eq] at hv
        obtain ⟨e, he, heL⟩ := hv
        obtain ⟨r, gs, h'⟩ := ih e heL
        exact ⟨r, gs, .phi (by simp) hn he h'⟩
  simp only [Graph.live, List.all_eq_true, List.mem_range, decide_eq_true_eq] at h
  exact key _ v (h v hv)

end Txbypass.Handle
