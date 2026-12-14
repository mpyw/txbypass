import Txbypass.Handle.Model

/-!
# What a run gives, apart from the rule

A run reads a value the way the program does: a copy gives what it copies, a
field selection gives a field of what it reads, a variable with one store gives
the value stored, and a φ-node gives the value of whichever edge was taken.
This file does not read `Rule.lean`, so a theorem that compares them is not true
by construction.

A run is a finite derivation. A loop that is never left gives no run, and a
φ-node that is met again takes one more edge, so a run may go around a loop
any number of times.

`Run g W v r gs` is a run of `v` that stops at the values of `W`, as if each
were a root. The runs of the program are those with `W = []`. The rule reads
a φ-node with the φ-nodes still on its way cut this way, so its answers are
stated for any `W`.
-/

namespace Txbypass.Handle

inductive Run (g : Graph) (W : List Nat) : Nat → Nat → List Nat → Prop where
  | cut {v : Nat} : v ∈ W → Run g W v v []
  | root {v : Nat} : g.node v = .root → Run g W v v []
  | copy {v x r : Nat} {gs : List Nat} :
      v ∉ W → g.node v = .copy x → Run g W x r gs → Run g W v r gs
  | field {v x i r : Nat} {gs : List Nat} :
      v ∉ W → g.node v = .field x i → Run g W x r gs → Run g W v r (gs ++ [i])
  | var {v x r : Nat} {gs : List Nat} :
      v ∉ W → g.node v = .var x → Run g W x r gs → Run g W v r gs
  | phi {v e r : Nat} {es gs : List Nat} :
      v ∉ W → g.node v = .phi es → e ∈ es → Run g W e r gs → Run g W v r gs

/-- `a` and the fields after it, read in the runs that stop at `W`. -/
def Res (g : Graph) (W : List Nat) (a : Path) (r : Nat) (gs : List Nat) : Prop :=
  ∃ gs', Run g W a.base r gs' ∧ gs = gs' ++ a.fields

/-- A run ends at a value of `W` or at a root. -/
theorem Run.end_kind {g : Graph} {W : List Nat} {v r : Nat} {gs : List Nat}
    (h : Run g W v r gs) : r ∈ W ∨ g.node r = .root := by
  induction h with
  | cut hv => exact .inl hv
  | root hr => exact .inr hr
  | copy _ _ _ ih => exact ih
  | field _ _ _ ih => exact ih
  | var _ _ _ ih => exact ih
  | phi _ _ _ _ ih => exact ih

/-- A run reaches the value it ends at. -/
theorem Run.reach {g : Graph} {W : List Nat} {v r : Nat} {gs : List Nat}
    (h : Run g W v r gs) : Reach g v r := by
  induction h with
  | cut _ => exact .refl _
  | root _ => exact .refl _
  | copy _ hn _ ih => exact Reach.head (by simp [Graph.succs, hn, Node.ops]) ih
  | field _ hn _ ih => exact Reach.head (by simp [Graph.succs, hn, Node.ops]) ih
  | var _ hn _ ih => exact Reach.head (by simp [Graph.succs, hn, Node.ops]) ih
  | phi _ hn he _ ih => exact Reach.head (by simp [Graph.succs, hn, Node.ops, he]) ih

/-- A run that stops at fewer values is a run that stops at more, when it does
not end at one of the new ones. -/
theorem Run.mono {g : Graph} {W : List Nat} {v y r : Nat} {gs : List Nat}
    (h : Run g (v :: W) y r gs) (hr : r ≠ v) : Run g W y r gs := by
  induction h with
  | cut hy =>
    rcases List.mem_cons.mp hy with rfl | hy
    · exact absurd rfl hr
    · exact .cut hy
  | root hn => exact .root hn
  | copy hy hn _ ih => exact .copy (fun h => hy (List.mem_cons_of_mem _ h)) hn (ih hr)
  | field hy hn _ ih => exact .field (fun h => hy (List.mem_cons_of_mem _ h)) hn (ih hr)
  | var hy hn _ ih => exact .var (fun h => hy (List.mem_cons_of_mem _ h)) hn (ih hr)
  | phi hy hn he _ ih => exact .phi (fun h => hy (List.mem_cons_of_mem _ h)) hn he (ih hr)

/-- A run that stops at `W` is the start of a run of the program, so a
value that has a run has one that stops at `W`. -/
theorem Run.stop {g : Graph} (W : List Nat) {v r : Nat} {gs : List Nat}
    (h : Run g [] v r gs) : ∃ r' gs', Run g W v r' gs' := by
  induction h with
  | cut hv => exact absurd hv (by simp)
  | root hn => exact ⟨_, _, .root hn⟩
  | @copy v x r gs hv hn _ ih =>
    by_cases hW : v ∈ W
    · exact ⟨_, _, .cut hW⟩
    · obtain ⟨r', gs', h'⟩ := ih
      exact ⟨r', gs', .copy hW hn h'⟩
  | @field v x i r gs hv hn _ ih =>
    by_cases hW : v ∈ W
    · exact ⟨_, _, .cut hW⟩
    · obtain ⟨r', gs', h'⟩ := ih
      exact ⟨r', _, .field hW hn h'⟩
  | @var v x r gs hv hn _ ih =>
    by_cases hW : v ∈ W
    · exact ⟨_, _, .cut hW⟩
    · obtain ⟨r', gs', h'⟩ := ih
      exact ⟨r', gs', .var hW hn h'⟩
  | @phi v e r es gs hv hn he _ ih =>
    by_cases hW : v ∈ W
    · exact ⟨_, _, .cut hW⟩
    · obtain ⟨r', gs', h'⟩ := ih
      exact ⟨r', gs', .phi hW hn he h'⟩

end Txbypass.Handle
