import Txbypass.Handle.Theorems

/-!
# Where every finite route passes

A route records every value on a run, with the fields already selected.
Its last common point is a root or an irreducible join. Keeping the
intermediate points distinguishes two joins with the same set of roots.
-/
namespace Txbypass.Handle

def here (v : Nat) : Path := ⟨v, []⟩
def Path.extend (p : Path) (s : List Nat) : Path := ⟨p.base, p.fields ++ s⟩
def Graph.label (g : Graph) (v : Nat) : List Nat :=
  match g.node v with
  | .field _ i => [i]
  | _ => []

inductive Route (g : Graph) : Nat → List Path → Prop where
  | root {v} : g.node v = .root → Route g v [here v]
  | step {v e xs} : e ∈ g.succs v → Route g e xs →
      Route g v (here v :: xs.map (fun p => p.extend (g.label v)))

variable {g : Graph} {v e : Nat} {xs : List Path} {p : Path}

theorem Route.head (h : Route g v xs) : here v ∈ xs := by cases h <;> simp

theorem Route.exists (hl : g.live = true) (hv : v < g.n) : ∃ xs, Route g v xs := by
  obtain ⟨r, fs, h⟩ := Graph.live_run hl hv
  clear hv
  induction h with
  | cut h => simp at h
  | root hn => exact ⟨_, .root hn⟩
  | copy _ hn _ ih | field _ hn _ ih | var _ hn _ ih =>
    obtain ⟨_, h⟩ := ih
    exact ⟨_, .step (by simp [Graph.succs, hn, Node.ops]) h⟩
  | phi _ hn he _ ih =>
    obtain ⟨_, h⟩ := ih
    exact ⟨_, .step (by simp [Graph.succs, hn, Node.ops, he]) h⟩

theorem Route.reaches (hf : g.fieldFree = true) (h : Route g v xs) (hp : p ∈ xs) :
    Reach g v p.base ∧ (Reach g p.base v → p.fields = []) := by
  induction h generalizing p with
  | root =>
    simp at hp; subst p; exact ⟨.refl _, fun _ => rfl⟩
  | @step v e xs he _ ih =>
    rcases List.mem_cons.mp hp with rfl | hp
    · exact ⟨.refl _, fun _ => rfl⟩
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
    obtain ⟨hr, hb⟩ := ih hq
    refine ⟨Reach.head he hr, fun h => ?_⟩
    have hl : g.label v = [] := by
      unfold Graph.label
      split <;> try rfl
      rename_i x i hn
      exact absurd ⟨e, he, hr.trans h⟩ (Graph.fieldFree_spec hf hn)
    simp [Path.extend, hb (.tail h he), hl]

theorem Route.suffix (h : Route g v xs) (hp : p ∈ xs) :
    ∃ ys, Route g p.base ys ∧ ys.length ≤ xs.length ∧
      (p ≠ here v → ys.length < xs.length) ∧
      ∀ q ∈ ys, q.extend p.fields ∈ xs := by
  induction h generalizing p with
  | root hn =>
    simp at hp; subst p
    exact ⟨_, .root hn, Nat.le_refl _, by simp, by intro a ha; cases a; simpa [here, Path.extend] using ha⟩
  | @step v e xs he h ih =>
    rcases List.mem_cons.mp hp with rfl | hp
    · exact ⟨_, .step he h, Nat.le_refl _, by simp, by intro a ha; cases a; simpa [here, Path.extend] using ha⟩
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
    obtain ⟨ys, hy, hl, _, hm⟩ := ih hq
    refine ⟨ys, hy, by simp; omega, by simp; omega, ?_⟩
    intro r hr
    exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨_, hm r hr, by simp [Path.extend]⟩)

def Pass (g : Graph) (v : Nat) (p : Path) : Prop := ∀ xs, Route g v xs → p ∈ xs
def Rigid (g : Graph) (v : Nat) : Prop := ∀ q, Pass g v q → q = here v

theorem Pass.next (h : Pass g v p) (hne : p ≠ here v) (he : e ∈ g.succs v)
    (hl : g.live = true) (hr : g.inRange = true) (hv : v < g.n) :
    ∃ q, Pass g e q ∧ q.extend (g.label v) = p := by
  obtain ⟨xs, hx⟩ := Route.exists hl (Graph.inRange_succ hr hv he)
  obtain ⟨q, _, eq⟩ := List.mem_map.mp ((List.mem_cons.mp (h _ (.step he hx))).resolve_left hne)
  refine ⟨q, fun ys hy => ?_, eq⟩
  obtain ⟨a, ha, ea⟩ := List.mem_map.mp ((List.mem_cons.mp (h _ (.step he hy))).resolve_left hne)
  have : a = q := by
    have := ea.trans eq.symm
    cases a; cases q; simp [Path.extend] at this ⊢; exact this
  exact this ▸ ha

/-- Among the points all routes visit, take one with a shortest
remaining route. If that point could be reduced further, a strictly
shorter suffix would witness another common point. -/
theorem rigid_exists (hl : g.live = true) (hv : v < g.n) :
    ∃ p, Pass g v p ∧ Rigid g p.base := by
  obtain ⟨xs, hx⟩ := Route.exists hl hv
  suffices ∀ n (p : Path), Pass g v p → (∃ ys, Route g p.base ys ∧ ys.length = n) →
      ∃ q, Pass g v q ∧ Rigid g q.base from
    this _ (here v) (fun _ h => h.head) ⟨xs, hx, rfl⟩
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rintro p hp ⟨ys, hy, rfl⟩
    by_cases h : Rigid g p.base
    · exact ⟨p, hp, h⟩
    unfold Rigid at h
    replace h : ∃ q, Pass g p.base q ∧ q ≠ here p.base := Classical.byContradiction fun hn => h fun q hq => Classical.byContradiction fun ne => hn ⟨q, hq, ne⟩
    obtain ⟨q, hq, hne⟩ := h
    obtain ⟨zs, hz, _, lt, _⟩ := hy.suffix (hq _ hy)
    apply ih _ (lt hne) (q.extend p.fields) _ ⟨zs, hz, rfl⟩
    intro us hu
    obtain ⟨ws, hw, _, _, hm⟩ := hu.suffix (hp _ hu)
    exact hm _ (hq _ hw)

end Txbypass.Handle
