import Txbypass.Handle.Scan

/-!
# `Of` is complete

When every run of `v` gives one handle, `of` gives it: `Graph.of_complete`.
As in `Sound.lean`, the statement is for the answer for any way `W`, where
the runs that end at a value of the way are the ones the answer ignores. It
says two things of `ofF f W v`, which `Graph.ofF_spec` proves together:

* if the runs that do not end at a value of `W` agree on one handle, `ofF` is
  that handle;
* if there are none, and some run ends at a value of `W`, `ofF` is the
  outermost φ-node of the way that a run ends at. A φ-node that reads it as the
  answer of an edge then knows that the edge comes back.
-/

namespace Txbypass.Handle

theorem Graph.isPhi_iff {g : Graph} {q : Nat} : g.isPhi q = true ↔ ∃ es, g.node q = .phi es := by
  unfold Graph.isPhi
  cases h : g.node q <;> simp

/-- A run that ends at a value that reaches where the run began gives no field:
the field would be selected inside a loop. -/
theorem Run.nil_of_reach {g : Graph} (hf : g.fieldFree = true) {W : List Nat} {x r : Nat}
    {gs : List Nat} (h : Run g W x r gs) : Reach g r x → gs = [] := by
  induction h with
  | cut _ => intro _; rfl
  | root _ => intro _; rfl
  | @copy v y r gs hv hn h ih =>
    intro hr; exact ih (.tail hr (by simp [Graph.succs, hn, Node.ops]))
  | @field v y i r gs hv hn h ih =>
    intro hr
    exact absurd ⟨y, by simp [Graph.succs, hn, Node.ops], Reach.trans h.reach hr⟩
      (Graph.fieldFree_spec hf hn)
  | @var v y r gs hv hn h ih =>
    intro hr; exact ih (.tail hr (by simp [Graph.succs, hn, Node.ops]))
  | @phi v e r es gs hv hn he h ih =>
    intro hr; exact ih (.tail hr (by simp [Graph.succs, hn, Node.ops, he]))

/-- What the proof keeps true of the way: its values are φ-nodes and
variables, each once, each of the graph, and each reaches the value being read
by one step or more. -/
def Inv (g : Graph) (W : List Nat) (v : Nat) : Prop :=
  WayOK g W ∧ W.Nodup ∧ (∀ q ∈ W, q < g.n) ∧ (∀ q ∈ W, ∃ y ∈ g.succs q, Reach g y v)

theorem Inv.step {g : Graph} {W : List Nat} {v x : Nat} (h : Inv g W v) (hx : x ∈ g.succs v) :
    Inv g W x :=
  ⟨h.1, h.2.1, h.2.2.1, fun q hq => by
    obtain ⟨y, hy, hr⟩ := h.2.2.2 q hq
    exact ⟨y, hy, .tail hr hx⟩⟩

theorem Inv.push {g : Graph} {W : List Nat} {v x : Nat} (h : Inv g W v) (hx : x ∈ g.succs v)
    (hk : (∃ es, g.node v = .phi es) ∨ (∃ x, g.node v = .var x)) (hvW : v ∉ W) (hn : v < g.n) :
    Inv g (v :: W) x := by
  refine ⟨h.1.cons hk, List.nodup_cons.mpr ⟨hvW, h.2.1⟩, ?_, ?_⟩
  · intro q hq
    rcases List.mem_cons.mp hq with rfl | hq
    · exact hn
    · exact h.2.2.1 q hq
  · intro q hq
    rcases List.mem_cons.mp hq with rfl | hq
    · exact ⟨x, hx, .refl _⟩
    · obtain ⟨y, hy, hr⟩ := h.2.2.2 q hq
      exact ⟨y, hy, .tail hr hx⟩

theorem Inv.length_lt {g : Graph} {W : List Nat} {v : Nat} (h : Inv g W v) (hvW : v ∉ W)
    (hn : v < g.n) : W.length < g.n := by
  have hnd : (v :: W).Nodup := List.nodup_cons.mpr ⟨hvW, h.2.1⟩
  have hsub : (v :: W) ⊆ List.range g.n := by
    intro q hq
    rcases List.mem_cons.mp hq with rfl | hq
    · simpa using hn
    · simpa using h.2.2.1 q hq
  have := hnd.length_le_of_subset hsub
  simp at this
  omega

theorem bound_push {n w v e f : Nat} (hw : w < n) (he : e < n)
    (h : (n - w) * (n + 1) + v + 1 ≤ f + 1) : (n - (w + 1)) * (n + 1) + e + 1 ≤ f := by
  obtain ⟨k, hk⟩ : ∃ k, n - w = k + 1 := ⟨n - w - 1, by omega⟩
  have hk' : n - (w + 1) = k := by omega
  rw [hk] at h
  rw [hk', Nat.succ_mul] at *
  omega

theorem List.idxOf_cons_ne' {a b : Nat} {l : List Nat} (h : b ≠ a) :
    (a :: l).idxOf b = l.idxOf b + 1 := by
  simp [List.idxOf_cons, h.symm]

end Txbypass.Handle
