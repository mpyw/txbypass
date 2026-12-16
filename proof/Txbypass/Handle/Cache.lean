import Txbypass.Handle.JoinPoint

/-!
# Memory invariant

At cutoff zero, and for each k below low, only the part of the way deeper than k
matters. An own answer admits k equal to the length of the way, so it
carries a global Point. A leaning answer needs only the original way
and the bound on k. On an exact graph a field never crosses a loop,
so the extra span check can only decline such a reuse.
-/
namespace Txbypass.Handle

def Above (low : Option Nat) (k : Nat) : Prop := ∀ d, low = some d → k = 0 ∨ k < d

structure Valid (g : Graph) (m : Mem) : Prop where
  own : ∀ v p, m.phis.lookup v = some p → Point g [] 0 v p
  lean : ∀ v l, m.leans.lookup v = some l →
    ∀ k, k ≤ l.way.length → (k = 0 ∨ k < l.depth) → Point g l.way k v l.path

structure Post (g : Graph) (W : List Nat) (m r : Mem) (P : Nat → Prop) : Prop where
  valid : Valid g r
  result : ∀ k, k ≤ W.length → Above r.low k → Above m.low k ∧ P k

variable {g : Graph} {v k : Nat} {W N : List Nat} {m r : Mem} {p : Path}

theorem above_min {l : Option Nat} {d : Nat} :
    Above (some (lowMin l d)) k ↔ Above l k ∧ (k = 0 ∨ k < d) := by
  cases l <;> simp [Above, lowMin] <;> omega

theorem above_leave (h : Above (r.leave m.low m.holds (W.length + 1)).1.low k)
    (hk : k ≤ W.length) : Above m.low k ∧ Above r.low k := by
  cases he : r.low with
  | none =>
    simp [Mem.leave, he] at h
    exact ⟨h, by simp [Above]⟩
  | some d =>
    by_cases hd : W.length + 1 ≤ d
    · simp [Mem.leave, he, hd] at h
      exact ⟨h, by simp [Above]; omega⟩
    · simp [Mem.leave, he, hd, above_min] at h
      exact ⟨h.1, by simp [Above]; exact h.2⟩

theorem Post.hit (hv : Valid g m) (hw : v ∈ W) (hl : g.live = true) (hn : v < g.n) :
    Post g W m {m with low := some (lowMin m.low (depth W v))}
      (fun k => Point g W k v (here v)) := by
  refine ⟨⟨hv.own, hv.lean⟩, fun k _ h => ?_⟩
  obtain ⟨h1, h2⟩ := above_min.mp h
  obtain ⟨xs, hx⟩ := Route.exists hl hn
  exact ⟨h1, ⟨⟨_, hx, hx.head⟩, fun _ => by have := depth_pos.mpr hw; change k < depth W v; omega, fun _ hy => .inl hy.head, fun _ _ => .inr hw⟩⟩

theorem Post.cached (hv : Valid g m) (hp : m.phis.lookup v = some p) :
    Post g W m (if p.base ∈ W then
      {m with low := some (lowMin m.low (depth W p.base))} else m)
      (fun k => Point g W k v p) := by
  have hg := hv.own _ _ hp
  split
  · refine ⟨⟨hv.own, hv.lean⟩, fun k _ h => ?_⟩
    obtain ⟨h1, h2⟩ := above_min.mp h
    exact ⟨h1, hg.reuse (fun hw => by have := depth_pos.mpr hw; omega)⟩
  · rename_i no
    exact ⟨hv, fun _ _ h => ⟨h, hg.reuse (fun hw => absurd hw no)⟩⟩

theorem Post.leaned (hv : Valid g m) {l : Leaning} (hp : m.leaned false W N v = some l) :
    Post g W m {m with holds := m.holds.and l.holds, low := some (lowMin m.low l.depth)}
      (fun k => Point g W k v l.path) := by
  unfold Mem.leaned at hp
  cases h : m.leans.lookup v with
  | none => simp [h] at hp
  | some a =>
    simp only [h, Bool.false_eq_true, ↓reduceIte] at hp
    split at hp
    · rename_i ha
      cases hp
      obtain ⟨rfl, _⟩ := ha
      refine ⟨⟨hv.own, hv.lean⟩, fun k hk hlow => ?_⟩
      obtain ⟨h1, h2⟩ := above_min.mp hlow
      exact ⟨h1, hv.lean _ _ h k hk h2⟩
    · contradiction

theorem Post.save (hv : Valid g r)
    (ans : ∀ k, k ≤ W.length → Above r.low k → Point g W k v p) :
    let (m', lean, own) := r.leave m.low m.holds (W.length + 1)
    Post g W m (if own then { m' with phis := (v, p) :: m'.phis }
      else { m' with leans := (v, ⟨p, W, r.holds, lean.getD 0⟩) :: m'.leans })
      (fun k => Point g W k v p) := by
  dsimp only
  have post := fun k (hk : k ≤ W.length) (ha : Above (r.leave m.low m.holds (W.length + 1)).1.low k) =>
    And.intro (above_leave ha hk).1 (ans k hk (above_leave ha hk).2)
  split
  · rename_i own
    refine ⟨⟨?_, hv.lean⟩, post⟩
    intro a q hq
    change ((v, p) :: r.phis).lookup a = some q at hq
    by_cases eq : a = v
    · subst a
      simp [List.lookup] at hq
      subst q
      apply Point.closed
      apply ans _ (Nat.le_refl _)
      intro d hd
      simp [Mem.leave, hd] at own
      omega
    · exact hv.own _ _ (by simpa [List.lookup, beq_eq_false_iff_ne.mpr eq] using hq)
  · refine ⟨⟨hv.own, ?_⟩, post⟩
    intro a l hl
    change ((v, (⟨p, W, r.holds, r.low.getD 0⟩ : Leaning)) :: r.leans).lookup a = some l at hl
    by_cases eq : a = v
    · subst a
      simp [List.lookup] at hl
      subst l
      intro k hk hd
      apply ans _ hk
      intro d h
      simpa [h] using hd
    · exact hv.lean _ _ (by simpa [List.lookup, beq_eq_false_iff_ne.mpr eq] using hl)

end Txbypass.Handle
