import Txbypass.Region.Order

/-!
# `solve` ends within `Graph.bound` passes

An entry only rises: a pass sets an entry to the join of its edges, which is
at least the entry (`Graph.Inv`, kept by every pass). A pass that changes an
entry raises it, and an entry rises at most four times (`State.height`), from
`dead` to `closed false false`. So after `4 * (n - 1)` passes that change
something, the next one changes nothing. This holds for any graph: it needs no `Graph.wf`.
-/

namespace Txbypass.Region

/-- Each entry a pass reads is at most the join of its edges. -/
def Graph.Inv (g : Graph) (e : Entry) : Prop :=
  ∀ b ∈ g.rest, (e b).le (g.inState .real e b)

/-- How far the entries can still rise. -/
def Graph.measure (g : Graph) (e : Entry) : Nat := (g.rest.map fun b => 4 - (e b).height).sum

theorem Graph.mem_rest {g : Graph} {b : Nat} : b ∈ g.rest ↔ 1 ≤ b ∧ b < g.n := by
  simp only [rest, List.mem_range'_1]
  omega

theorem Graph.visit_eq (g : Graph) (acc : Entry × Bool) (b : Nat) :
    g.visit .real acc b =
      if g.inState .real acc.1 b ≠ acc.1 b then
        (fun c => if c = b then g.inState .real acc.1 b else acc.1 c, true)
      else acc := rfl

/-- A pass keeps `Inv`, and every entry it sets rises. -/
theorem Graph.visit_inv (g : Graph) {acc : Entry × Bool} (h : g.Inv acc.1) {b : Nat}
    (hb : b ∈ g.rest) :
    Entry.le acc.1 (g.visit .real acc b).1 ∧ g.Inv (g.visit .real acc b).1 := by
  rw [visit_eq]
  split
  · have hle : Entry.le acc.1 (fun c => if c = b then g.inState .real acc.1 b else acc.1 c) := by
      intro c
      by_cases hc : c = b
      · subst hc; simpa using h c hb
      · simp [hc, State.le_refl]
    refine ⟨hle, fun c hc => ?_⟩
    have hm := g.inState_mono hle c
    by_cases hcb : c = b
    · subst hcb; simpa using hm
    · simp only [hcb, ite_false]
      exact State.le_trans (h c hc) hm
  · exact ⟨fun _ => State.le_refl _, h⟩

theorem Graph.fold_inv (g : Graph) (L : List Nat) (hL : ∀ b ∈ L, b ∈ g.rest)
    {acc : Entry × Bool} (h : g.Inv acc.1) :
    Entry.le acc.1 (L.foldl (g.visit .real) acc).1 ∧ g.Inv (L.foldl (g.visit .real) acc).1 := by
  induction L generalizing acc with
  | nil => exact ⟨fun _ => State.le_refl _, h⟩
  | cons b L ih =>
    obtain ⟨h1, h2⟩ := g.visit_inv h (hL b (by simp))
    obtain ⟨h3, h4⟩ := ih (fun c hc => hL c (by simp [hc])) h2
    exact ⟨fun c => State.le_trans (h1 c) (h3 c), h4⟩

/-- A pass leaves the blocks it does not read alone. -/
theorem Graph.fold_other (g : Graph) (L : List Nat) (acc : Entry × Bool) {c : Nat} (hc : c ∉ L) :
    (L.foldl (g.visit .real) acc).1 c = acc.1 c := by
  induction L generalizing acc with
  | nil => rfl
  | cons b L ih =>
    simp only [List.mem_cons, not_or] at hc
    simp only [List.foldl_cons]
    rw [ih _ hc.2, visit_eq]
    split
    · simp [hc.1]
    · rfl

/-- A pass that says nothing changed changed nothing, and every entry it read
is the join of its edges. -/
theorem Graph.fold_false (g : Graph) (L : List Nat) (acc : Entry × Bool)
    (h : (L.foldl (g.visit .real) acc).2 = false) :
    acc.2 = false ∧ (L.foldl (g.visit .real) acc).1 = acc.1 ∧
      ∀ b ∈ L, g.inState .real acc.1 b = acc.1 b := by
  induction L generalizing acc with
  | nil => exact ⟨h, rfl, by simp⟩
  | cons b L ih =>
    simp only [List.foldl_cons] at h ⊢
    obtain ⟨h1, h2, h3⟩ := ih _ h
    by_cases hs : g.inState .real acc.1 b ≠ acc.1 b
    · have : (g.visit .real acc b).2 = true := by rw [visit_eq]; simp [hs]
      rw [this] at h1; cases h1
    · have hv : g.visit .real acc b = acc := by rw [visit_eq]; simp [hs]
      rw [hv] at h1 h2 h3 ⊢
      simp only [Decidable.not_not] at hs
      refine ⟨h1, h2, fun c hc => ?_⟩
      simp only [List.mem_cons] at hc
      rcases hc with rfl | hc
      · exact hs
      · exact h3 c hc

/-- A pass that says something changed raised some entry. -/
theorem Graph.fold_true (g : Graph) (L : List Nat) (hL : ∀ b ∈ L, b ∈ g.rest)
    {acc : Entry × Bool} (hinv : g.Inv acc.1) (h0 : acc.2 = false)
    (h : (L.foldl (g.visit .real) acc).2 = true) :
    ∃ b ∈ L, (acc.1 b).height < ((L.foldl (g.visit .real) acc).1 b).height := by
  induction L generalizing acc with
  | nil => simp_all
  | cons b L ih =>
    simp only [List.foldl_cons] at h ⊢
    have hb : b ∈ g.rest := hL b (by simp)
    obtain ⟨hle, hinv'⟩ := g.visit_inv hinv hb
    have hL' : ∀ c ∈ L, c ∈ g.rest := fun c hc => hL c (by simp [hc])
    by_cases hs : g.inState .real acc.1 b ≠ acc.1 b
    · refine ⟨b, by simp, ?_⟩
      have hup := (g.fold_inv L hL' hinv').1 b
      have hv : (g.visit .real acc b).1 b = g.inState .real acc.1 b := by
        rw [visit_eq]; simp [hs]
      rw [hv] at hup
      have hlt := State.height_lt (hinv b hb) (fun he => hs he.symm)
      have := State.height_mono hup
      omega
    · have hv : g.visit .real acc b = acc := by rw [visit_eq]; simp [hs]
      rw [hv] at h ⊢
      obtain ⟨c, hc, hlt⟩ := ih hL' hinv h0 h
      exact ⟨c, by simp [hc], hlt⟩

/-- A pass keeps the entries below any `x` whose own edges join below it. -/
theorem Graph.fold_below (g : Graph) (L : List Nat) (hL : ∀ b ∈ L, b ∈ g.rest) {x : Entry}
    (hx : ∀ b ∈ g.rest, (g.inState .real x b).le (x b))
    {acc : Entry × Bool} (h : Entry.le acc.1 x) :
    Entry.le (L.foldl (g.visit .real) acc).1 x := by
  induction L generalizing acc with
  | nil => exact h
  | cons b L ih =>
    simp only [List.foldl_cons]
    apply ih (fun c hc => hL c (by simp [hc]))
    rw [visit_eq]
    split
    · intro c
      by_cases hc : c = b
      · subst hc
        simp only [ite_true]
        exact State.le_trans (g.inState_mono h c) (hx c (hL c (by simp)))
      · simp only [hc, ite_false]; exact h c
    · exact h

theorem Graph.sum_le (L : List Nat) (f f' : Nat → Nat) (hle : ∀ b ∈ L, f' b ≤ f b) :
    (L.map f').sum ≤ (L.map f).sum := by
  induction L with
  | nil => simp
  | cons a L ih =>
    simp only [List.map_cons, List.sum_cons]
    have := hle a (by simp)
    have := ih (fun d hd => hle d (by simp [hd]))
    omega

theorem Graph.sum_lt (L : List Nat) (f f' : Nat → Nat) (hle : ∀ b ∈ L, f' b ≤ f b)
    (hlt : ∃ b ∈ L, f' b < f b) : (L.map f').sum < (L.map f).sum := by
  induction L with
  | nil => simp at hlt
  | cons a L ih =>
    simp only [List.map_cons, List.sum_cons]
    obtain ⟨b, hb, hb'⟩ := hlt
    simp only [List.mem_cons] at hb
    have ha := hle a (by simp)
    have hsum := sum_le L f f' (fun d hd => hle d (by simp [hd]))
    rcases hb with rfl | hb
    · omega
    · have := ih (fun d hd => hle d (by simp [hd])) ⟨b, hb, hb'⟩
      omega

/-- A pass that changes something lowers `measure`. -/
theorem Graph.pass_measure (g : Graph) {e : Entry} (h : g.Inv e) (hch : (g.pass .real e).2 = true) :
    g.measure (g.pass .real e).1 < g.measure e := by
  have hrest : ∀ b ∈ g.rest, b ∈ g.rest := fun _ hb => hb
  obtain ⟨b, hb, hlt⟩ := g.fold_true g.rest hrest (acc := (e, false)) h rfl hch
  have hle := (g.fold_inv g.rest hrest (acc := (e, false)) h).1
  simp only at hle hlt
  simp only [measure, pass]
  apply sum_lt
  · intro c _
    have := State.height_mono (hle c)
    omega
  · refine ⟨b, hb, ?_⟩
    have := State.height_le_four ((g.rest.foldl (g.visit .real) (e, false)).1 b)
    omega

/-- What the loop gives: the entries of its last pass, which changed nothing. -/
theorem Graph.loop_props (g : Graph) :
    ∀ (fuel : Nat) (e : Entry), g.Inv e → g.measure e < fuel →
      ∃ e' k, g.loop .real fuel e = some (e', k) ∧ k ≤ fuel ∧ g.Inv e' ∧
        (∀ b ∈ g.rest, g.inState .real e' b = e' b) ∧
        (∀ c ∉ g.rest, e' c = e c) ∧
        (∀ x : Entry, (∀ b ∈ g.rest, (g.inState .real x b).le (x b)) →
          Entry.le e x → Entry.le e' x)
  | 0, _, _, hm => absurd hm (Nat.not_lt_zero _)
  | fuel + 1, e, hinv, hm => by
    have hrest : ∀ b ∈ g.rest, b ∈ g.rest := fun _ hb => hb
    have hinv' : g.Inv (g.pass .real e).1 := (g.fold_inv g.rest hrest (acc := (e, false)) hinv).2
    have hother : ∀ c ∉ g.rest, (g.pass .real e).1 c = e c :=
      fun c hc => g.fold_other g.rest (e, false) hc
    have hbelow : ∀ x : Entry, (∀ b ∈ g.rest, (g.inState .real x b).le (x b)) →
        Entry.le e x → Entry.le (g.pass .real e).1 x :=
      fun x hx hex => g.fold_below g.rest hrest hx (acc := (e, false)) hex
    unfold loop
    cases hp : g.pass .real e with
    | mk e₁ ch =>
      cases ch with
      | true =>
        have hch : (g.pass .real e).2 = true := by rw [hp]
        have hlt := g.pass_measure hinv hch
        rw [hp] at hinv' hother hbelow hlt
        obtain ⟨e', k, hl, hk, hi, hf, ho, hb⟩ :=
          loop_props g fuel e₁ hinv' (by simp only at hlt; omega)
        refine ⟨e', k + 1, by simp only [hl]; rfl, by omega, hi, hf, fun c hc => ?_, fun x hx hex => ?_⟩
        · rw [ho c hc]; exact hother c hc
        · exact hb x hx (hbelow x hx hex)
      | false =>
        have hch : (g.pass .real e).2 = false := by rw [hp]
        obtain ⟨_, heq, hfix⟩ := g.fold_false g.rest (e, false) hch
        simp only [pass] at hp
        rw [hp] at heq
        simp only at heq
        subst heq
        refine ⟨e₁, 1, by simp only, by omega, hinv, hfix, fun _ _ => rfl, fun x _ hex => hex⟩

theorem Graph.init_inv (g : Graph) (start : State) : g.Inv (init .real start) := by
  intro b hb
  have : b ≠ 0 := by have := mem_rest.1 hb; omega
  simp [init, this, State.dead_le]

theorem Graph.init_measure (g : Graph) (start : State) :
    g.measure (init .real start) = 4 * (g.n - 1) := by
  have key : ∀ L : List Nat, (∀ b ∈ L, b ≠ 0) →
      (L.map fun b => 4 - (init .real start b).height).sum = 4 * L.length := by
    intro L hL
    induction L with
    | nil => simp
    | cons a L ih =>
      have ha : a ≠ 0 := hL a (by simp)
      simp only [List.map_cons, List.sum_cons, List.length_cons]
      rw [ih (fun b hb => hL b (by simp [hb]))]
      simp [init, ha, State.height]
      omega
  rw [measure, key g.rest (fun b hb => by have := mem_rest.1 hb; omega)]
  simp [rest]

/-- `solve` ends, for any graph and any start, within `Graph.bound` passes:
`4 * (n - 1) + 1` for `n` blocks. The port runs at most that many, so the Go
loop, which runs until a pass changes nothing, makes the same passes. -/
theorem Graph.solve_ends (g : Graph) (start : State) :
    ∃ e k, g.solve .real start = some (e, k) ∧ k ≤ g.bound := by
  obtain ⟨e, k, h, hk, _⟩ := g.loop_props g.bound (init .real start) (g.init_inv start)
    (by rw [init_measure]; simp [bound])
  exact ⟨e, k, h, hk⟩

end Txbypass.Region
