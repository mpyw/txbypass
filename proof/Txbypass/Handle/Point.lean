import Txbypass.Handle.Route
import Txbypass.Handle.Walk

/-! # A common point, up to the active part of the way -/
namespace Txbypass.Handle

variable {g : Graph} {v e k : Nat} {xs : List Path} {p : Path} {W N : List Nat}

theorem depth_pos : 0 < depth W v ↔ v ∈ W := by
  simp [depth, Nat.sub_pos_iff_lt, List.idxOf_lt_length_iff]

theorem depth_le (W : List Nat) (v : Nat) : depth W v ≤ W.length := Nat.sub_le _ _

theorem depth_push (hne : e ≠ v) : depth (v :: W) e = depth W e := by
  simp [depth, List.idxOf_cons_ne' hne]

theorem depth_top (v : Nat) (W : List Nat) : depth (v :: W) v = W.length + 1 := by
  simp [depth]

theorem depth_out (h : v ∉ W) : depth W v = 0 := by
  have := mt depth_pos.mp h
  omega

/-- Leave v for the last time. No field is selected on the discarded loop. -/
theorem Route.exit (hf : g.fieldFree = true) (h : Route g v xs) (hn : g.node v ≠ .root) :
    ∃ e ∈ g.succs v, ∃ ys, Route g e ys ∧
      (∀ q ∈ ys, q.base ≠ v) ∧ ∀ q ∈ ys, q.extend (g.label v) ∈ xs := by
  suffices ∀ n zs, Route g v zs → zs.length = n →
      ∃ e ∈ g.succs v, ∃ ys, Route g e ys ∧
        (∀ q ∈ ys, q.base ≠ v) ∧ ∀ q ∈ ys, q.extend (g.label v) ∈ zs from this _ xs h rfl
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rintro zs hz rfl
    cases hz with
    | root eq => contradiction
    | @step _ e ys he hy =>
      by_cases has : ∃ q ∈ ys, q.base = v
      · obtain ⟨⟨a, fs⟩, ha, rfl⟩ := has
        have nil := (hy.reaches hf ha).2 (Reach.head he (.refl e))
        change fs = [] at nil
        subst fs
        obtain ⟨ws, hw, len, _, sub⟩ := hy.suffix ha
        obtain ⟨b, hb, us, hu, no, hm⟩ := ih ws.length (by simp; omega) ws hw rfl
        refine ⟨b, hb, us, hu, no, fun q hq => List.mem_cons_of_mem _ ?_⟩
        have z := sub _ (hm q hq)
        have hl : g.label a = [] := by
          unfold Graph.label
          split <;> try rfl
          rename_i x i eq
          exact absurd ⟨e, he, (hy.reaches hf ha).1⟩ (Graph.fieldFree_spec hf eq)
        simp only [hl, Path.extend, List.append_nil] at z ⊢
        exact List.mem_map.mpr ⟨q, z, rfl⟩
      · exact ⟨e, he, ys, hy, fun q hq eq => has ⟨q, hq, eq⟩,
          fun q hq => List.mem_cons_of_mem _ (List.mem_map.mpr ⟨q, hq, rfl⟩)⟩

/-- A target shared by every route. The active ancestors all lead
through its base before they can finish. -/
structure Target (g : Graph) (W : List Nat) (k v : Nat) (t : Path) : Prop where
  pass : Pass g v t
  rigid : Rigid g t.base
  older : ∀ a, k < depth W a → a ≠ t.base ∧ ∃ fs, Pass g a ⟨t.base, fs⟩

def Covered (W : List Nat) (k : Nat) (p : Path) (xs : List Path) : Prop :=
  p ∈ xs ∨ ∃ q ∈ xs, k < depth W q.base ∧ depth W p.base ≤ depth W q.base

/-- The answer lies on a route. Every route sees it or comes back to
an active ancestor at least as deep. If a target exists, the answer is
that target or comes back. Only depths strictly above k are active. -/
structure Point (g : Graph) (W : List Nat) (k v : Nat) (p : Path) : Prop where
  seen : ∃ xs, Route g v xs ∧ p ∈ xs
  active : p.base ∈ W → k < depth W p.base
  cover : ∀ xs, Route g v xs → Covered W k p xs
  solve : ∀ t, Target g W k v t → p = t ∨ p.base ∈ W

theorem Point.back (h : Point g W k v p) (hw : p.base ∈ W)
    (hx : Route g v xs) : ∃ q ∈ xs, k < depth W q.base ∧ depth W p.base ≤ depth W q.base := by
  rcases h.cover _ hx with hp | hp
  · exact ⟨p, hp, h.active hw, Nat.le_refl _⟩
  · exact hp

theorem Point.skip (h : Point g W k v p) (hf : g.fieldFree = true) (hi : Inv g W N v)
    (a : Nat) : Variant.real.skipped g N a p = true ↔ p.base ∈ W := by
  constructor
  · simp only [Variant.skipped, Bool.and_eq_true, decide_eq_true_eq]
    exact fun z => hi.2.2.2.2.1 _ z.2
  intro hw
  obtain ⟨xs, hx, hp⟩ := h.seen
  obtain ⟨hr, nil⟩ := hx.reaches hf hp
  obtain ⟨y, hy, hr'⟩ := hi.2.2.2.1 _ hw
  have hn : p.base ∈ N := Classical.byContradiction fun hn => hi.2.2.2.2.2 _ hw hn hr
  have hk := hi.1 _ hw
  have emp := nil (Reach.head hy hr')
  rcases hk with ⟨_, hk⟩ | ⟨_, hk⟩ <;> simp [Variant.skipped, Graph.isPhiOrVar, hk, emp, hn]

theorem Point.reuse (h : Point g [] 0 v p) (ha : p.base ∈ W → k < depth W p.base) :
    Point g W k v p := by
  refine ⟨h.seen, ha, fun xs hx => ?_, fun t ht => ?_⟩
  · have := h.cover _ hx
    exact .inl (by simpa [Covered, depth] using this)
  · have := h.solve t ⟨ht.pass, ht.rigid, by simp [depth]⟩
    exact Or.inl (by simpa using this)

end Txbypass.Handle
