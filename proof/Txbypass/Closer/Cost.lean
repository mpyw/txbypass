import Txbypass.Closer.Exact

/-!
# How many reads the questions take

`Prog.asks_reads`: questions asked in any order take at most `(E + 1) · K`
reads of a key's function, where `K` is the number of keys asked about and
`E` the number of keys known to end. When no key ends, as for a package of
repository functions that take a transaction and run statements on it, that
is one read per key (#65). It is never more than `(n + 1) · n`, where #44 took
a number of reads factorial in `n`.

It rests on `settled`: a fixpoint reads only the keys it added, and each of
its passes but the last turns a key true (`Prog.loop_cost`). So a fixpoint of
`m` keys that turns `t` true reads at most `(t + 1) · m` times.
-/

namespace Txbypass.Closer

open St

/-- The keys of the program known to end. -/
def Prog.ended (p : Prog) (s : St) : Nat := p.n - p.left s

theorem Prog.visit_reads (p : Prog) (s : St) (k : Nat) : (p.visit s k).1.reads ≤ s.reads + 1 := by
  unfold Prog.visit
  by_cases ht : s.known k = some true
  · simp [ht]
  · simp only [ht, ↓reduceIte]
    have hr := (body_reads (its := p.body k) (s := { s with reads := s.reads + 1 })).1
    generalize ({ s with reads := s.reads + 1 } : St).body (p.body k) = r at hr ⊢
    obtain ⟨b, s2⟩ := r
    cases b <;> simp_all [St.set]

/-- A pass from position `i` reads at most once at each position it reaches. -/
theorem Prog.passFrom_reads {p : Prog} (hw : p.wf = true) (stop : Nat) :
    ∀ (fuel i : Nat) (s : St) (ch : Bool) (s' : St) (ch' : Bool),
      p.passFrom .real stop fuel i s ch = some (s', ch') → Ok p s → p.Sound s →
      i ≤ s.order.length → s'.reads + i ≤ s.reads + s'.order.length := by
  intro fuel
  induction fuel with
  | zero => intro i s ch s' ch' h; simp [Prog.passFrom] at h
  | succ fuel ih =>
    intro i s ch s' ch' h hok hs hi
    unfold Prog.passFrom at h
    simp only [reduceCtorEq, ↓reduceIte] at h
    by_cases hlt : i < s.order.length
    · simp only [hlt, ↓reduceIte] at h
      have hk := getD_mem hlt
      obtain ⟨hok1, hs1, g1, _, _⟩ := visit_spec hw hok hs hk
      have hr := visit_reads p s (s.order.getD i 0)
      have hl := g1.pre.length_le
      have := ih (i + 1) _ _ s' ch' h hok1 hs1 (by omega)
      omega
    · simp only [hlt, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      omega

/-- The passes of a fixpoint: each reads at most the keys after `settled`,
and each but the last turns a key true. -/
theorem Prog.loop_cost {p : Prog} (hw : p.wf = true) :
    ∀ (fuel : Nat) (s s' : St) (np : Nat), p.loop .real fuel s = some (s', np) →
      Ok p s → p.Sound s → p.Fixed s →
      s'.reads ≤ s.reads + np * (s'.order.length - s.settled) ∧
        np ≤ p.left s - p.left s' + 1 ∧ p.left s' ≤ p.left s ∧
        s.order.length ≤ s'.order.length ∧ s'.settled = s.settled := by
  intro fuel
  induction fuel with
  | zero => intro s s' np h; simp [Prog.loop] at h
  | succ fuel ih =>
    intro s s' np h hok hs hfx
    obtain ⟨s1, ch, hp, hok1, hs1, g, _, hT⟩ :=
      passFrom_spec hw s s.order.length (p.n + s.order.length + 1) s.settled s false hok hs
        (Grows.refl s) (Nat.le_refl _) hfx.1 (by omega)
        (fun _ => ⟨Adds.refl s, fun j hj hj' => by omega⟩) (by simp)
    have hr1 := passFrom_reads hw s.order.length _ _ _ _ _ _ hp hok hs hfx.1
    have hpass : p.pass .real s = some (s1, ch) := by simpa [Prog.pass] using hp
    have hfx1 := fixed_grows hok g hs1 hfx
    have hl1 := left_grows (p := p) g
    unfold Prog.loop at h
    rw [hpass] at h
    cases ch with
    | true =>
      simp only at h
      cases hl : p.loop .real fuel s1 with
      | none => simp [hl] at h
      | some r =>
        obtain ⟨s2, np2⟩ := r
        simp only [hl, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        obtain ⟨hr2, hn2, hl2, hlen2, hset2⟩ := ih s1 s2 np2 hl hok1 hs1 hfx1
        have hlt := hT rfl
        have hset1 := g.settled
        refine ⟨?_, by omega, by omega, Nat.le_trans g.pre.length_le hlen2, hset2.trans hset1⟩
        rw [hset1] at hr2
        have : s1.order.length - s.settled ≤ s2.order.length - s.settled := by omega
        calc s2.reads ≤ s1.reads + np2 * (s2.order.length - s.settled) := hr2
          _ ≤ s.reads + (s1.order.length - s.settled) + np2 * (s2.order.length - s.settled) := by
            omega
          _ ≤ s.reads + (s2.order.length - s.settled) + np2 * (s2.order.length - s.settled) := by
            omega
          _ = s.reads + (np2 + 1) * (s2.order.length - s.settled) := by
            rw [Nat.add_mul, Nat.one_mul]; omega
    | false =>
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      refine ⟨by omega, by omega, hl1, g.pre.length_le, g.settled⟩

/-- What the questions keep between them: the state is exact, and the reads
so far are within the bound. -/
def Prog.Paid (p : Prog) (s : St) : Prop :=
  Ok p s ∧ p.Sound s ∧ p.Idle s ∧ s.reads ≤ (p.ended s + 1) * s.order.length

theorem Prog.left_add (p : Prog) {s : St} {k : Nat} (hn : s.known k = none) :
    p.left (s.add k) = p.left s := by
  unfold Prog.left
  congr 1
  funext c
  by_cases e : c = k
  · subst e; simp [St.add, hn]; rfl
  · simp [St.add, e]

theorem Prog.ask_paid {p : Prog} (hw : p.wf = true) {s : St} (h : p.Paid s) {k : Nat} (hk : k < p.n) :
    ∃ b s', p.ask .real s k = some (b, s') ∧ p.Paid s' := by
  obtain ⟨hok, hs, hi, hr⟩ := h
  obtain ⟨b, s', ha, _, hok', hs', hi'⟩ := ask_spec hw hok hs hi hk
  refine ⟨b, s', ha, hok', hs', hi', ?_⟩
  unfold Prog.ask at ha
  cases hn : s.known k with
  | some b0 =>
    simp only [hn, Option.some.injEq, Prod.mk.injEq] at ha
    obtain ⟨_, rfl⟩ := ha
    exact hr
  | none =>
    simp only [hn] at ha
    have h1 := hok.add hk hn
    have hs1 : p.Sound (s.add k) := by
      intro c hc
      by_cases e : c = k
      · subst e; simp [St.add] at hc
      · simp only [St.add, e, ↓reduceIte] at hc; exact hs c hc
    have hfx1 : p.Fixed (s.add k) := by
      refine ⟨by simp [St.add, hi.1], fun j hj b hb => ?_⟩
      have hnm : k ∉ s.order := fun hm => by simp [← hok.mem k, hn] at hm
      simp only [St.add] at hj hb ⊢
      rw [hi.1] at hj
      rw [getD_pre (List.prefix_append _ _) hj] at hb ⊢
      have hm := getD_mem hj
      have e : s.order.getD j 0 ≠ k := fun e => hnm (e ▸ hm)
      simp only [e, ↓reduceIte] at hb
      exact hi.2 _ hm b hb
    cases hl : p.loop .real (p.n + (s.add k).order.length + 1) (s.add k) with
    | none => simp [Prog.solve, hl] at ha
    | some r =>
      obtain ⟨s2, np⟩ := r
      simp only [Prog.solve, hl, Option.map_some, Option.some.injEq, Prod.mk.injEq] at ha
      obtain ⟨_, rfl⟩ := ha
      obtain ⟨hr2, hn2, hl2, hlen2, _⟩ := loop_cost hw _ _ _ _ hl h1 hs1 hfx1
      simp only [St.add] at hr2 hlen2
      rw [left_add p hn] at hn2 hl2
      have hset : s.settled = s.order.length := hi.1
      rw [hset] at hr2
      have hle := left_le p s2
      have hle' := left_le p s
      simp only [Prog.ended]
      -- the bound before, and the reads of this fixpoint
      have ha1 : p.n - p.left s + 1 ≤ p.n - p.left s2 + 1 := by omega
      have hnp : np ≤ p.n - p.left s2 + 1 := by omega
      have hlen : s.order.length ≤ s2.order.length := by simp at hlen2; omega
      calc s2.reads ≤ s.reads + np * (s2.order.length - s.order.length) := hr2
        _ ≤ (p.n - p.left s + 1) * s.order.length +
              (p.n - p.left s2 + 1) * (s2.order.length - s.order.length) :=
            Nat.add_le_add hr (Nat.mul_le_mul_right _ hnp)
        _ ≤ (p.n - p.left s2 + 1) * s.order.length +
              (p.n - p.left s2 + 1) * (s2.order.length - s.order.length) :=
            Nat.add_le_add_right (Nat.mul_le_mul_right _ ha1) _
        _ = (p.n - p.left s2 + 1) * s2.order.length := by
            rw [← Nat.mul_add]; congr 1; omega

/-- The reads are within `(E + 1) · K`, for questions in any order: `K` is
the number of keys asked about, `E` the number of keys known to end. -/
theorem Prog.asks_reads {p : Prog} (hw : p.wf = true) {qs : List Nat} (hq : ∀ k ∈ qs, k < p.n) :
    ∃ bs s, p.asks .real St.init qs = some (bs, s) ∧
      s.reads ≤ (p.ended s + 1) * s.order.length := by
  have gen : ∀ (qs : List Nat) (s : St), p.Paid s → (∀ k ∈ qs, k < p.n) →
      ∃ bs s', p.asks .real s qs = some (bs, s') ∧ p.Paid s' := by
    intro qs
    induction qs with
    | nil => intro s h _; exact ⟨[], s, rfl, h⟩
    | cons k qs ih =>
      intro s h hq
      obtain ⟨b, s1, ha, h1⟩ := ask_paid hw h (hq k (by simp))
      obtain ⟨bs, s2, has, h2⟩ := ih s1 h1 (fun c hc => hq c (by simp [hc]))
      exact ⟨b :: bs, s2, by simp [Prog.asks, ha, has], h2⟩
  obtain ⟨bs, s, ha, h⟩ := gen qs St.init
    ⟨⟨fun k => by simp [St.init], List.nodup_nil, by simp [St.init]⟩,
      fun k hk => by simp [St.init] at hk, ⟨rfl, by simp [St.init]⟩, by simp [St.init]⟩ hq
  exact ⟨bs, s, ha, h.2.2.2⟩

end Txbypass.Closer
