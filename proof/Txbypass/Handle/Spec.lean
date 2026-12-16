import Txbypass.Handle.Complete

/-!
# What `of` answers for a way, from the runs

`Spec g f W N v` is what the completeness proof shows of `ofF f W N v`. The lemmas
after it say what a run of each kind of value is, in terms of the runs of
the values it reads.
-/

namespace Txbypass.Handle

/-- What `ofF f W N v` is, from the runs of `v` that stop at `W`. -/
def Spec (g : Graph) (f : Nat) (W N : List Nat) (v : Nat) : Prop :=
  (∀ x : Path, (∀ r gs, r ∉ W → Run g W v r gs → r = x.base ∧ gs = x.fields) →
      (∃ r gs, r ∉ W ∧ Run g W v r gs) → g.ofF .real f W N v = x) ∧
  ((¬ ∃ r gs, r ∉ W ∧ Run g W v r gs) → (∃ r gs, Run g W v r gs) →
      ∃ q ∈ N, g.isPhi q = true ∧ g.ofF .real f W N v = ⟨q, []⟩ ∧ Run g W v q [] ∧
        ∀ q' gs', Run g W v q' gs' → W.idxOf q' ≤ W.idxOf q)

theorem Run.root_inv {g : Graph} {W : List Nat} {v r : Nat} {gs : List Nat}
    (hn : g.node v = .root) (h : Run g W v r gs) : r = v ∧ gs = [] := by
  cases h with
  | cut => exact ⟨rfl, rfl⟩
  | root => exact ⟨rfl, rfl⟩
  | copy _ hn' => simp [hn] at hn'
  | field _ hn' => simp [hn] at hn'
  | var _ hn' => simp [hn] at hn'
  | phi _ hn' => simp [hn] at hn'

theorem Run.copy_iff {g : Graph} {W : List Nat} {v x r : Nat} {gs : List Nat}
    (hn : g.node v = .copy x) (hv : v ∉ W) : Run g W v r gs ↔ Run g W x r gs := by
  constructor
  · intro h
    cases h with
    | cut h => exact absurd h hv
    | root hn' => simp [hn] at hn'
    | copy _ hn' h' => simp [hn] at hn'; subst hn'; exact h'
    | field _ hn' => simp [hn] at hn'
    | var _ hn' => simp [hn] at hn'
    | phi _ hn' => simp [hn] at hn'
  · exact fun h => .copy hv hn h

theorem Run.field_iff {g : Graph} {W : List Nat} {v x i r : Nat} {gs : List Nat}
    (hn : g.node v = .field x i) (hv : v ∉ W) :
    Run g W v r gs ↔ ∃ gs0, Run g W x r gs0 ∧ gs = gs0 ++ [i] := by
  constructor
  · intro h
    cases h with
    | cut h => exact absurd h hv
    | root hn' => simp [hn] at hn'
    | copy _ hn' => simp [hn] at hn'
    | field _ hn' h' => simp [hn] at hn'; obtain ⟨rfl, rfl⟩ := hn'; exact ⟨_, h', rfl⟩
    | var _ hn' => simp [hn] at hn'
    | phi _ hn' => simp [hn] at hn'
  · rintro ⟨gs0, h, rfl⟩
    exact .field hv hn h

theorem Run.var_iff {g : Graph} (hf : g.fieldFree = true) (hvf : g.varFree = true)
    {W : List Nat} {v x r : Nat} {gs : List Nat}
    (hn : g.node v = .var x) (hv : v ∉ W) :
    Run g W v r gs ↔ Run g (v :: W) x r gs := by
  have hnv : ∀ gs, ¬ Run g (v :: W) x v gs := fun gs h =>
    Graph.varFree_spec hvf hn ⟨x, by simp [Graph.succs, hn, Node.ops], h.reach⟩
  constructor
  · intro h
    obtain ⟨y, hy, h1, _⟩ := Run.collapse hf hv (.inr ⟨x, hn⟩) h
    simp [Graph.succs, hn, Node.ops] at hy; subst hy
    exact h1
  · intro h
    have hr : r ≠ v := by rintro rfl; exact hnv gs h
    exact .var hv hn (Run.mono h hr)

theorem Run.phi_iff {g : Graph} (hf : g.fieldFree = true)
    {W : List Nat} {v r : Nat} {es gs : List Nat}
    (hn : g.node v = .phi es) (hv : v ∉ W) :
    Run g W v r gs ↔ ∃ e ∈ es, Run g (v :: W) e r gs ∧ r ≠ v := by
  constructor
  · intro h
    obtain ⟨y, hy, h1, h2⟩ := Run.collapse hf hv (.inl ⟨es, hn⟩) h
    simp [Graph.succs, hn, Node.ops] at hy
    exact ⟨y, hy, h1, h2⟩
  · rintro ⟨e, he, h1, h2⟩
    exact .phi hv hn he (Run.mono h1 h2)

end Txbypass.Handle
