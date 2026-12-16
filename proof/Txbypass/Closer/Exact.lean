import Txbypass.Closer.Read

/-!
# The answers are the runs, whatever order the questions come in

`Prog.asks_exact`: on a program that passes `Prog.wf`, questions asked in any
order all get an answer, and each answer is yes exactly when the key has a
run that ends its root (`Prog.Ends`). So is the answer kept for every key
`order` holds, including the keys a fixpoint added while it ran.

The proof follows the Go comments. An answer turns true only when a read
finds an item that ends the root, so a yes is a run (`Prog.Sound`). A pass
that turns no key true leaves every key it read closed: no item ends the root
by what is known (`St.ClosedKey`). The keys before `settled` are final
already (`Prog.Fixed`). Then a key still `false` has no run: a run's first
call would be a key known to end. Each pass but the last turns a key true, so
the passes are at most the keys (`Prog.left`), and a pass reads each
position of `order` once.
-/

namespace Txbypass.Closer

open St

/-- The runs are the least fixpoint of the rule: `Ends` is a fixpoint, and
every set of keys the rule keeps holds it. -/
theorem Prog.ends_lfp (p : Prog) :
    (∀ k, p.Ends k ↔ p.Step p.Ends k) ∧
      ∀ X : Nat → Prop, (∀ k, p.Step X k → X k) → ∀ k, p.Ends k → X k := by
  refine ⟨fun k => ⟨fun h => ?_, fun ⟨it, hit, h⟩ => ?_⟩, fun X hX k h => ?_⟩
  · cases h with
    | direct h => exact ⟨_, h, .inl rfl⟩
    | call h hc he => exact ⟨_, h, .inr ⟨_, hc, he⟩⟩
    | closure h hc he => exact ⟨_, h, rfl, _, hc, he⟩
  · cases it with
    | call d ks =>
      rcases h with rfl | ⟨c, hc, he⟩
      · exact .direct hit
      · exact .call hit hc he
    | closure ks away =>
      obtain ⟨rfl, c, hc, he⟩ := h
      exact .closure hit hc he
  · induction h with
    | direct h => exact hX _ ⟨_, h, .inl rfl⟩
    | call h hc _ ih => exact hX _ ⟨_, h, .inr ⟨_, hc, ih⟩⟩
    | closure h hc _ ih => exact hX _ ⟨_, h, rfl, _, hc, ih⟩

/-- Every key an item of a key in range names is in range. -/
theorem Prog.wf_keys {p : Prog} (hw : p.wf = true) {k : Nat} (hk : k < p.n) :
    ∀ it ∈ p.body k, ∀ c ∈ it.keys, c < p.n := by
  intro it hit c hc
  simp only [Prog.wf, List.all_eq_true, List.mem_range, decide_eq_true_eq] at hw
  exact hw k hk it hit c hc

/-- Every answer yes is a run. -/
def Prog.Sound (p : Prog) (s : St) : Prop := ∀ k, s.known k = some true → p.Ends k

/-- The answer known for `k`, if any, is the runs'. -/
def Prog.Exact (p : Prog) (s : St) (k : Nat) : Prop := ∀ b, s.known k = some b → (b = true ↔ p.Ends k)

/-- The keys before `settled` are final. -/
def Prog.Fixed (p : Prog) (s : St) : Prop :=
  s.settled ≤ s.order.length ∧ ∀ j < s.settled, p.Exact s (s.order.getD j 0)

/-- What `rootEnds` finds between questions: every key is final. -/
def Prog.Idle (p : Prog) (s : St) : Prop :=
  s.settled = s.order.length ∧ ∀ k ∈ s.order, p.Exact s k

/-- A key read with no answer yes: known to end, or each item closed. -/
def Prog.ClosedKey (p : Prog) (s : St) (k : Nat) : Prop :=
  s.known k = some true ∨ ∀ it ∈ p.body k, ClosedItem s it

/-- The keys of the program not yet known to end. Each pass but the last
lowers it. -/
def Prog.left (p : Prog) (s : St) : Nat := (List.range p.n).countP fun k => s.known k != some true

/-- `s'` comes after `s` in a fixpoint: a key known stays known, and one known
to end stays so. -/
structure St.Grows (s s' : St) : Prop where
  keepTrue : ∀ k, s.known k = some true → s'.known k = some true
  keepSome : ∀ k b, s.known k = some b → ∃ b', s'.known k = some b'
  pre : s.order <+: s'.order
  settled : s'.settled = s.settled

theorem St.Grows.refl (s : St) : Grows s s :=
  ⟨fun _ h => h, fun _ b h => ⟨b, h⟩, List.prefix_refl _, rfl⟩

theorem St.Grows.trans {s1 s2 s3 : St} (a : Grows s1 s2) (b : Grows s2 s3) : Grows s1 s3 :=
  ⟨fun k h => b.keepTrue k (a.keepTrue k h),
    fun k v h => by obtain ⟨v', h'⟩ := a.keepSome k v h; exact b.keepSome k v' h',
    a.pre.trans b.pre, b.settled.trans a.settled⟩

theorem St.Ok.length_le {p : Prog} {s : St} (h : Ok p s) : s.order.length ≤ p.n := by
  have := List.Nodup.length_le_of_subset h.nodup
    (l₂ := List.range p.n) (fun x hx => List.mem_range.mpr (h.range x hx))
  simpa using this

theorem St.Adds.grows {s s' : St} (a : Adds s s') : Grows s s' :=
  ⟨fun k h => a.keep k true h, fun k b h => ⟨b, a.keep k b h⟩, a.pre, a.settled⟩

theorem getD_pre {l l' : List Nat} (h : l <+: l') {i d : Nat} (hi : i < l.length) :
    l'.getD i d = l.getD i d := by
  obtain ⟨t, rfl⟩ := h
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

theorem mem_getD {l : List Nat} {k : Nat} (h : k ∈ l) : ∃ i < l.length, l.getD i 0 = k := by
  obtain ⟨i, hi, e⟩ := List.mem_iff_getElem.mp h
  exact ⟨i, hi, by simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, e]⟩

theorem getD_mem {l : List Nat} {i : Nat} (hi : i < l.length) : l.getD i 0 ∈ l := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]

theorem countP_lt {q q' : Nat → Bool} :
    ∀ {l : List Nat}, (∀ x ∈ l, q' x = true → q x = true) →
      (∃ x ∈ l, q x = true ∧ q' x = false) → l.countP q' < l.countP q
  | [], _, ⟨_, hx, _⟩ => by simp at hx
  | a :: l, hm, ⟨x, hx, hq, hq'⟩ => by
    simp only [List.countP_cons]
    have hle : l.countP q' ≤ l.countP q :=
      List.countP_mono_left fun y hy => hm y (List.mem_cons_of_mem _ hy)
    rcases List.mem_cons.mp hx with rfl | hx
    · simp [hq, hq']
      have := hm x (by simp)
      omega
    · have hlt := countP_lt (l := l) (fun y hy => hm y (List.mem_cons_of_mem _ hy)) ⟨x, hx, hq, hq'⟩
      have := hm a (by simp)
      split <;> split <;> simp_all <;> omega

theorem Prog.left_le (p : Prog) (s : St) : p.left s ≤ p.n := by
  have := List.countP_le_length (p := fun k => s.known k != some true) (l := List.range p.n)
  simpa [Prog.left] using this

theorem Prog.left_grows {p : Prog} {s s' : St} (g : Grows s s') : p.left s' ≤ p.left s :=
  List.countP_mono_left fun k _ h => by
    simp only [bne_iff_ne, ne_eq] at h ⊢
    exact fun e => h (g.keepTrue k e)

theorem Prog.left_lt {p : Prog} {s s' : St} (g : Grows s s') {k : Nat} (hk : k < p.n)
    (hn : s.known k ≠ some true) (ht : s'.known k = some true) : p.left s' < p.left s :=
  countP_lt (fun x _ h => by
      simp only [bne_iff_ne, ne_eq] at h ⊢
      exact fun e => h (g.keepTrue x e))
    ⟨k, List.mem_range.mpr hk, by simpa using hn, by simpa using ht⟩

theorem Prog.ends_of_item {p : Prog} {s : St} (hs : p.Sound s) {k : Nat} {it : Item}
    (hit : it ∈ p.body k) (h : ItemEnds (fun c => s.known c = some true) it) : p.Ends k := by
  cases it with
  | call d ks =>
    rcases h with rfl | ⟨c, hc, hct⟩
    · exact .direct hit
    · exact .call hit hc (hs c hct)
  | closure ks away =>
    obtain ⟨rfl, c, hc, hct⟩ := h
    exact .closure hit hc (hs c hct)

theorem Prog.ClosedKey.adds {p : Prog} {s s' : St} (a : Adds s s') {k : Nat}
    (h : p.ClosedKey s k) : p.ClosedKey s' k := by
  rcases h with h | h
  · exact .inl (a.keep _ _ h)
  · exact .inr fun it hit => ClosedItem.adds a (h it hit)

/-- One step of a pass. A key read and found to end was not known to end
before. A key read and not found to end is closed, and the read only added
keys. -/
theorem Prog.visit_spec {p : Prog} (hw : p.wf = true) {s : St} {k : Nat} (h : Ok p s)
    (hs : p.Sound s) (hk : k ∈ s.order) :
    Ok p (p.visit s k).1 ∧ p.Sound (p.visit s k).1 ∧ Grows s (p.visit s k).1 ∧
      ((p.visit s k).2 = false → Adds s (p.visit s k).1 ∧ p.ClosedKey (p.visit s k).1 k) ∧
      ((p.visit s k).2 = true → s.known k ≠ some true ∧ (p.visit s k).1.known k = some true) := by
  unfold Prog.visit
  by_cases ht : s.known k = some true
  · simp only [ht, ↓reduceIte]
    exact ⟨h, hs, Grows.refl s, fun _ => ⟨Adds.refl s, .inl ht⟩, by simp⟩
  · simp only [ht, ↓reduceIte]
    have hkn := h.range k hk
    have h1 : Ok p { s with reads := s.reads + 1 } := ⟨h.mem, h.nodup, h.range⟩
    obtain ⟨hok, ha, hT, hF⟩ := body_spec (its := p.body k) h1 (wf_keys hw hkn)
    generalize ({ s with reads := s.reads + 1 } : St).body (p.body k) = r at hok ha hT hF ⊢
    obtain ⟨b, s2⟩ := r
    simp only at hok ha hT hF ⊢
    have ha' : Adds s s2 := ⟨ha.keep, ha.noTrue, ha.pre, ha.settled⟩
    have hs2 : p.Sound s2 := fun c hc => hs c (ha'.noTrue c hc)
    cases b with
    | true =>
      obtain ⟨it, hit, hie⟩ := hT rfl
      have hend : p.Ends k := ends_of_item hs hit hie
      simp only
      have hk2 : k ∈ s2.order := by
        obtain ⟨t, ht'⟩ := ha'.pre
        rw [← ht']; exact List.mem_append_left _ hk
      refine ⟨⟨fun c => ?_, hok.nodup, hok.range⟩, fun c hc => ?_, ⟨fun c hc => ?_, fun c b hc => ?_,
        ha'.pre, ha'.settled⟩, by simp, fun _ => ⟨ht, by simp [St.set]⟩⟩
      · by_cases e : c = k
        · subst e; simp [St.set, hk2]
        · simp [St.set, e, hok.mem c]
      · by_cases e : c = k
        · subst e; exact hend
        · simp only [St.set, e, ↓reduceIte] at hc; exact hs2 c hc
      · by_cases e : c = k
        · subst e; simp [St.set]
        · simp only [St.set, e, ↓reduceIte]; exact ha'.keep c true hc
      · by_cases e : c = k
        · subst e; simp [St.set]
        · simp only [St.set, e, ↓reduceIte]; exact ⟨b, ha'.keep c b hc⟩
    | false =>
      simp only
      exact ⟨hok, hs2, ha'.grows, fun _ => ⟨ha', .inr (hF rfl)⟩, by simp⟩

/-- The steps of a pass from position `i`, given enough fuel. -/
theorem Prog.passFrom_spec {p : Prog} (hw : p.wf = true) (s0 : St) (stop : Nat) :
    ∀ (fuel i : Nat) (s : St) (ch : Bool), Ok p s → p.Sound s → Grows s0 s →
      s0.settled ≤ i → i ≤ s.order.length → p.n < fuel + i →
      (ch = false → Adds s0 s ∧ ∀ j, s0.settled ≤ j → j < i → p.ClosedKey s (s.order.getD j 0)) →
      (ch = true → p.left s < p.left s0) →
      ∃ s' ch', p.passFrom .real stop fuel i s ch = some (s', ch') ∧ Ok p s' ∧ p.Sound s' ∧
        Grows s0 s' ∧
        (ch' = false → Adds s0 s' ∧
          ∀ j, s0.settled ≤ j → j < s'.order.length → p.ClosedKey s' (s'.order.getD j 0)) ∧
        (ch' = true → p.left s' < p.left s0) := by
  intro fuel
  induction fuel with
  | zero =>
    intro i s ch h _ _ _ hi hf
    have := h.length_le
    omega
  | succ fuel ih =>
    intro i s ch h hs g hsi hi hf hF hT
    unfold Prog.passFrom
    simp only [reduceCtorEq, ↓reduceIte]
    by_cases hlt : i < s.order.length
    · simp only [hlt, ↓reduceIte]
      have hk := getD_mem hlt
      obtain ⟨hok, hs', g', hvF, hvT⟩ := visit_spec hw h hs hk
      have hlen : s.order.length ≤ (p.visit s (s.order.getD i 0)).1.order.length :=
        g'.pre.length_le
      refine ih (i + 1) _ _ hok hs' (g.trans g') (by omega) (by omega) (by omega) ?_ ?_
      · intro hc
        simp only [Bool.or_eq_false_iff] at hc
        obtain ⟨hch, hc⟩ := hc
        obtain ⟨ha0, hcl⟩ := hF hch
        obtain ⟨ha1, hcl1⟩ := hvF hc
        refine ⟨ha0.trans ha1, fun j hj hji => ?_⟩
        rw [getD_pre g'.pre (by omega)]
        rcases Nat.lt_or_ge j i with hji' | hji'
        · exact ClosedKey.adds ha1 (hcl j hj hji')
        · have : j = i := by omega
          subst this; exact hcl1
      · intro hc
        simp only [Bool.or_eq_true] at hc
        rcases hc with hc | hc
        · exact Nat.lt_of_le_of_lt (left_grows g') (hT hc)
        · obtain ⟨hn, hy⟩ := hvT hc
          exact Nat.lt_of_lt_of_le (left_lt g' (h.range _ hk) hn hy) (left_grows g)
    · simp only [hlt, ↓reduceIte]
      refine ⟨s, ch, rfl, h, hs, g, fun hc => ?_, hT⟩
      obtain ⟨ha, hcl⟩ := hF hc
      exact ⟨ha, fun j hj hjl => hcl j hj (by omega)⟩

/-- A key the runs end is known to end, once every key is closed or final. -/
theorem Prog.final_exact {p : Prog} {s : St} (h : Ok p s) (hs : p.Sound s) (hfx : p.Fixed s)
    (hcl : ∀ j, s.settled ≤ j → j < s.order.length → p.ClosedKey s (s.order.getD j 0)) :
    ∀ k ∈ s.order, p.Exact s k := by
  -- A key known not to end is closed, or final.
  have key : ∀ k, s.known k = some false →
      ¬ p.Ends k ∨ ∀ it ∈ p.body k, ClosedItem s it := by
    intro k hk
    have hm : k ∈ s.order := (h.mem k).1 (by simp [hk])
    obtain ⟨j, hj, e⟩ := mem_getD hm
    rcases Nat.lt_or_ge j s.settled with hjs | hjs
    · left
      have := hfx.2 j hjs false
      rw [e] at this
      simpa using this hk
    · rcases hcl j hjs hj with h' | h'
      · rw [e] at h'; simp [h'] at hk
      · right; rw [e] at h'; exact h'
  have no : ∀ k, p.Ends k → s.known k = some false → False := by
    intro k he
    induction he with
    | direct hit =>
      intro hk
      rcases key _ hk with h' | h'
      · exact h' (.direct hit)
      · exact absurd (h' _ hit).1 (by simp)
    | @call k c d ks hit hc he ih =>
      intro hk
      rcases key _ hk with h' | h'
      · exact h' (.call hit hc he)
      · exact ih ((h' _ hit).2 c hc)
    | @closure k c ks hit hc he ih =>
      intro hk
      rcases key _ hk with h' | h'
      · exact h' (.closure hit hc he)
      · exact ih ((h' _ hit) rfl c hc)
  intro k _ b hb
  cases b with
  | true => exact ⟨fun _ => hs k hb, fun _ => rfl⟩
  | false => exact ⟨fun h => absurd h (by simp), fun he => (no k he hb).elim⟩

theorem Prog.fixed_grows {p : Prog} {s s' : St} (h : Ok p s) (g : Grows s s') (hs : p.Sound s')
    (hfx : p.Fixed s) : p.Fixed s' := by
  refine ⟨by rw [g.settled]; exact Nat.le_trans hfx.1 g.pre.length_le, fun j hj b hb => ?_⟩
  rw [g.settled] at hj
  have hjl : j < s.order.length := by have := hfx.1; omega
  rw [getD_pre g.pre hjl] at hb ⊢
  have hex := hfx.2 j hj
  cases b with
  | true => exact ⟨fun _ => hs _ hb, fun _ => rfl⟩
  | false =>
    refine ⟨fun h => absurd h (by simp), fun he => ?_⟩
    obtain ⟨b0, hb0⟩ := Option.isSome_iff_exists.mp ((h.mem _).2 (getD_mem hjl))
    cases b0 with
    | true => rw [g.keepTrue _ hb0] at hb; simp at hb
    | false => exact absurd ((hex false hb0).2 he) (by simp)

/-- The passes, given more fuel than keys left to turn true. -/
theorem Prog.loop_spec {p : Prog} (hw : p.wf = true) :
    ∀ (fuel : Nat) (s : St), Ok p s → p.Sound s → p.Fixed s → p.left s < fuel →
      ∃ s' np, p.loop .real fuel s = some (s', np) ∧ Ok p s' ∧ p.Sound s' ∧ p.Fixed s' ∧
        Grows s s' ∧
        ∀ j, s'.settled ≤ j → j < s'.order.length → p.ClosedKey s' (s'.order.getD j 0) := by
  intro fuel
  induction fuel with
  | zero => intro s _ _ _ hf; omega
  | succ fuel ih =>
    intro s h hs hfx hf
    obtain ⟨s1, ch, hp, hok, hs1, g, hF, hT⟩ :=
      passFrom_spec hw s s.order.length (p.n + s.order.length + 1) s.settled s false h hs
        (Grows.refl s) (Nat.le_refl _) hfx.1 (by omega) (fun _ => ⟨Adds.refl s, fun j hj hj' => by omega⟩)
        (by simp)
    have hpass : p.pass .real s = some (s1, ch) := by
      simpa [Prog.pass] using hp
    have hfx1 := fixed_grows h g hs1 hfx
    unfold Prog.loop
    rw [hpass]
    cases ch with
    | true =>
      simp only
      obtain ⟨s2, np, hl, hok2, hs2, hfx2, g2, hcl⟩ := ih s1 hok hs1 hfx1 (by have := hT rfl; omega)
      rw [hl]
      exact ⟨s2, np + 1, rfl, hok2, hs2, hfx2, g.trans g2, hcl⟩
    | false =>
      simp only
      obtain ⟨ha, hcl⟩ := hF rfl
      refine ⟨s1, 1, rfl, hok, hs1, hfx1, g, fun j hj hjl => hcl j (by rw [← g.settled]; exact hj) hjl⟩

/-- `solve` ends, and leaves every key final. -/
theorem Prog.solve_spec {p : Prog} (hw : p.wf = true) {s : St} (h : Ok p s) (hs : p.Sound s)
    (hfx : p.Fixed s) :
    ∃ s' np, p.solve .real s = some (s', np) ∧ Ok p s' ∧ p.Sound s' ∧ p.Idle s' ∧
      s.order <+: s'.order ∧ (∀ k, s.known k = some true → s'.known k = some true) := by
  obtain ⟨s1, np, hl, hok, hs1, hfx1, g, hcl⟩ :=
    loop_spec hw (p.n + s.order.length + 1) s h hs hfx (by have := left_le p s; omega)
  have hex := final_exact hok hs1 hfx1 hcl
  refine ⟨{ s1 with settled := s1.order.length }, np, by simp [Prog.solve, hl],
    ⟨hok.mem, hok.nodup, hok.range⟩, hs1, ⟨rfl, hex⟩, g.pre, g.keepTrue⟩

/-- `rootEnds` from outside a fixpoint: its answer is the runs', and every
key stays final. -/
theorem Prog.ask_spec {p : Prog} (hw : p.wf = true) {s : St} (h : Ok p s) (hs : p.Sound s)
    (hi : p.Idle s) {k : Nat} (hk : k < p.n) :
    ∃ b s', p.ask .real s k = some (b, s') ∧ (b = true ↔ p.Ends k) ∧ Ok p s' ∧ p.Sound s' ∧
      p.Idle s' := by
  unfold Prog.ask
  cases hn : s.known k with
  | some b =>
    have hm : k ∈ s.order := (h.mem k).1 (by simp [hn])
    exact ⟨b, s, rfl, hi.2 k hm b hn, h, hs, hi⟩
  | none =>
    have hnm : k ∉ s.order := fun hm => by simp [← h.mem k, hn] at hm
    have h1 := h.add hk hn
    have hs1 : p.Sound (s.add k) := by
      intro c hc
      by_cases e : c = k
      · subst e; simp [St.add] at hc
      · simp only [St.add, e, ↓reduceIte] at hc; exact hs c hc
    have hfx1 : p.Fixed (s.add k) := by
      refine ⟨by simp [St.add, hi.1], fun j hj b hb => ?_⟩
      simp only [St.add] at hj hb ⊢
      rw [hi.1] at hj
      rw [getD_pre (List.prefix_append _ _) hj] at hb ⊢
      have hm := getD_mem hj
      have e : s.order.getD j 0 ≠ k := fun e => hnm (e ▸ hm)
      simp only [e, ↓reduceIte] at hb
      exact hi.2 _ hm b hb
    obtain ⟨s', np, hsv, hok, hs', hi', hpre, _⟩ := solve_spec hw h1 hs1 hfx1
    rw [hsv]
    have hk' : k ∈ s'.order := by
      obtain ⟨t, ht⟩ := hpre
      rw [← ht]; simp [St.add]
    obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp ((hok.mem k).2 hk')
    refine ⟨b, s', by simp [hb], ?_, hok, hs', hi'⟩
    exact hi'.2 k hk' b hb

/-- Each answer is the runs' for the key it answers. -/
def Prog.Answers (p : Prog) (qs : List Nat) (bs : List Bool) : Prop :=
  bs.length = qs.length ∧ ∀ kb ∈ qs.zip bs, (kb.2 = true ↔ p.Ends kb.1)

/-- Questions asked in any order, from any state between questions. -/
theorem Prog.asks_spec {p : Prog} (hw : p.wf = true) :
    ∀ (qs : List Nat) (s : St), Ok p s → p.Sound s → p.Idle s → (∀ k ∈ qs, k < p.n) →
      ∃ bs s', p.asks .real s qs = some (bs, s') ∧
        Answers p qs bs ∧ Ok p s' ∧ p.Idle s' := by
  intro qs
  induction qs with
  | nil => intro s h _ hi _; exact ⟨[], s, rfl, ⟨rfl, by simp⟩, h, hi⟩
  | cons k qs ih =>
    intro s h hs hi hq
    obtain ⟨b, s1, ha, hb, h1, hs1, hi1⟩ := ask_spec hw h hs hi (hq k (by simp))
    obtain ⟨bs, s2, has, hbs, h2, hi2⟩ := ih s1 h1 hs1 hi1 (fun c hc => hq c (by simp [hc]))
    refine ⟨b :: bs, s2, ?_, ⟨by simp [hbs.1], ?_⟩, h2, hi2⟩
    · simp [Prog.asks, ha, has]
    · intro kb hkb
      simp only [List.zip_cons_cons, List.mem_cons] at hkb
      rcases hkb with rfl | hkb
      · exact hb
      · exact hbs.2 kb hkb

/-- The closer's answers are the runs, for every order of questions. On a
program that passes `Prog.wf`, questions about keys of the program, asked in
any order, all get an answer: yes exactly when the key has a run that ends
its root. Every key `order` holds at the end, including those a fixpoint
added while it ran, holds the runs' answer too. -/
theorem Prog.asks_exact {p : Prog} (hw : p.wf = true) {qs : List Nat} (hq : ∀ k ∈ qs, k < p.n) :
    ∃ bs s, p.asks .real St.init qs = some (bs, s) ∧
      Answers p qs bs ∧
      ∀ k ∈ s.order, ∀ b, s.known k = some b → (b = true ↔ p.Ends k) := by
  obtain ⟨bs, s, ha, hbs, _, hi⟩ := asks_spec hw qs St.init
    ⟨fun k => by simp [St.init], List.nodup_nil, by simp [St.init]⟩
    (fun k hk => by simp [St.init] at hk) ⟨rfl, by simp [St.init]⟩ hq
  exact ⟨bs, s, ha, hbs, hi.2⟩

end Txbypass.Closer
