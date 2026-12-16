import Txbypass.Handle.Point

namespace Txbypass.Handle

variable {g : Graph} {v e k : Nat} {xs : List Path} {p t : Path} {W N : List Nat}

theorem Point.closed (h : Point g W W.length v p) : Point g [] 0 v p := by
  have no := fun a => Nat.not_lt.mpr (depth_le W a)
  refine ⟨h.seen, by simp, fun ys hy => ?_, fun t ht => ?_⟩
  · rcases h.cover _ hy with hp | ⟨q, _, hq, _⟩
    · exact .inl hp
    · exact absurd hq (no _)
  · exact .inl ((h.solve _ ⟨ht.pass, ht.rigid, fun a ha => absurd ha (no _)⟩).resolve_right
      (fun hp => no _ (h.active hp)))

theorem Target.base (h : Target g W k v t) (hf : g.fieldFree = true) (eq : t.base = v)
    (hx : Route g v xs) : t = here v := by
  have nil := (hx.reaches hf (h.pass _ hx)).2 (by rw [eq]; exact .refl _)
  cases t; simp_all [here]

/-- When the target is v itself, a route that comes back via an active
ancestor contains a shorter route from v. Rigidity then forces the answer. -/
theorem Target.self (h : Target g W k v (here v)) (hf : g.fieldFree = true)
    (hc : ∀ ys, Route g v ys → Covered W k p ys) : p = here v := by
  apply h.rigid p
  suffices ∀ n ys, Route g v ys → ys.length = n → p ∈ ys from fun ys hy => this _ ys hy rfl
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rintro ys hy rfl
    rcases hc _ hy with hp | ⟨q, hq, hk, _⟩
    · exact hp
    obtain ⟨hne, fs, ha⟩ := h.older _ hk
    obtain ⟨zs, hz, _, lt, sub⟩ := hy.suffix hq
    have l := lt (fun eq => hne (congrArg Path.base eq))
    have hm := ha _ hz
    obtain ⟨us, hu, le, _, sub'⟩ := hz.suffix hm
    have h1 := (hy.reaches hf hq).1
    have h2 := (hz.reaches hf hm).1
    have nil := (hy.reaches hf hq).2 h2
    have nil' : fs = [] := (hz.reaches hf hm).2 h1
    have := sub _ (sub' p (ih _ (Nat.lt_of_le_of_lt le l) us hu rfl))
    simpa [Path.extend, nil, nil'] using this

theorem point_make (hf : g.fieldFree = true) (hs : ∃ xs, Route g v xs ∧ p ∈ xs)
    (ha : p.base ∈ W → k < depth W p.base)
    (hc : ∀ xs, Route g v xs → Covered W k p xs)
    (hu : ∀ t, Target g W k v t → t.base ≠ v → p = t ∨ p.base ∈ W) :
    Point g W k v p := by
  refine ⟨hs, ha, hc, fun t ht => ?_⟩
  by_cases eq : t.base = v
  · obtain ⟨xs, hx, _⟩ := hs
    have := ht.base hf eq hx
    subst t
    exact .inl (ht.self hf hc)
  exact hu _ ht eq

theorem Target.down (h : Target g W k v t) (hne : t.base ≠ v) (he : e ∈ g.succs v)
    (hl : g.live = true) (hr : g.inRange = true) (hv : v < g.n) (lab : g.label v = []) :
    Target g (v :: W) k e t := by
  obtain ⟨q, hq, eq⟩ := h.pass.next (fun e => hne (congrArg Path.base e)) he hl hr hv
  have : q = t := by simpa [Path.extend, lab] using eq
  subst q
  refine ⟨hq, h.rigid, fun a ha => ?_⟩
  by_cases av : a = v
  · subst a; exact ⟨Ne.symm hne, t.fields, h.pass⟩
  · rw [depth_push av] at ha; exact h.older a ha

theorem Point.reached (h : Point g W k e p) (he : e ∈ g.succs v) :
    ∃ xs, Route g v xs ∧ p.extend (g.label v) ∈ xs := by
  obtain ⟨xs, hx, hp⟩ := h.seen
  exact ⟨_, .step he hx, List.mem_cons_of_mem _ (List.mem_map.mpr ⟨_, hp, rfl⟩)⟩

/-- Copy or field. A field cannot lie on a cycle. -/
theorem Point.read (h : Point g W k e p) (he : g.succs v = [e])
    (hf : g.fieldFree = true) (hl : g.live = true) (hr : g.inRange = true)
    (hv : v < g.n) :
    Point g W k v (p.extend (g.label v)) := by
  have hes : e ∈ g.succs v := by simp [he]
  have hn : g.node v ≠ .root := by intro hn; simp [Graph.succs, hn, Node.ops] at he
  apply point_make hf (h.reached hes) h.active
  · intro xs hx
    obtain ⟨a, ha, ys, hy, _, hm⟩ := hx.exit hf hn
    rw [he, List.mem_singleton] at ha; subst a
    rcases h.cover _ hy with hp | ⟨q, hq, hk, hd⟩
    · exact .inl (hm _ hp)
    · exact .inr ⟨_, hm _ hq, hk, hd⟩
  · intro t ht hne
    obtain ⟨q, hq, eq⟩ := ht.pass.next (fun a => hne (congrArg Path.base a)) hes hl hr hv
    rcases h.solve q ⟨hq, by rw [← eq] at ht; exact ht.rigid, by rw [← eq] at ht; exact ht.older⟩ with rfl | hp
    · exact .inl eq
    · exact .inr hp

end Txbypass.Handle
