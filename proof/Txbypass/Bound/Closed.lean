import Txbypass.Bound.Ends

/-!
# What a yes from the walk has read

`Graph.valOK S x` says each referrer of `x` is one the walk accepts, with
every variable it stores `x` to in `S`. `Graph.addrOK S a` says the same of
the referrers of a variable: its loads are `valOK`, each literal that
captures it binds a free variable in `S`, and its address is never stored.
`Graph.Entered S a` says how the walk came to `a`: it is a variable of the
function, or a literal binds it to a variable in `S`.

`Graph.walk_closed`: when the walk answers `only`, every variable it read
is `addrOK` and `Entered` in the set it read, and the value asked about is
`valOK`. A
variable met again adds nothing, as Go takes it: the call that read it first
checks its referrers, and the set is closed once that call is done.
-/

namespace Txbypass.Bound

/-- A referrer of value `x` that the walk accepts, with the variables read
in `S`. -/
def Graph.refOKv (g : Graph) (S : List Nat) (x : Nat) : Instr → Prop
  | .debug _ => True
  | .call _ args => g.givenTx x args = true
  | .field _ f _ => g.storesOnly f = true
  | .store a y => y = x ∧ ∃ r, g.var a = some r ∧ r ∈ S
  | _ => False

def Graph.valOK (g : Graph) (S : List Nat) (x : Nat) : Prop := ∀ r ∈ g.refs x, g.refOKv S x r

/-- A referrer of variable `a` that the walk accepts. -/
def Graph.refOKa (g : Graph) (S : List Nat) (a : Nat) : Instr → Prop
  | .load _ y => g.valOK S y
  | .close bs => ∀ fv, freeOf bs a = some fv → fv ∈ S
  | .store _ y => y ≠ a
  | .debug _ => True
  | _ => False

def Graph.addrOK (g : Graph) (S : List Nat) (a : Nat) : Prop := ∀ r ∈ g.refs a, g.refOKa S a r

theorem Graph.valOK_mono {g : Graph} {S S' : List Nat} (h : S ⊆ S') {x : Nat} (hx : g.valOK S x) :
    g.valOK S' x := by
  intro r hr
  have := hx r hr
  cases r with
  | store a y => obtain ⟨e, r, hr, hS⟩ := this; exact ⟨e, r, hr, h hS⟩
  | _ => exact this

theorem Graph.addrOK_mono {g : Graph} {S S' : List Nat} (h : S ⊆ S') {a : Nat} (ha : g.addrOK S a) :
    g.addrOK S' a := by
  intro r hr
  have := ha r hr
  cases r with
  | load _ y => exact valOK_mono h this
  | close bs => exact fun fv hfv => h (this fv hfv)
  | _ => exact this

/-- A variable of the function, or a free variable that a literal binds to a
variable in `S`. -/
def Graph.Entered (g : Graph) (S : List Nat) (a : Nat) : Prop :=
  Instr.alloc a ∈ g.instrs ∨ ∃ bs b, Instr.close bs ∈ g.instrs ∧ b ∈ S ∧ freeOf bs b = some a

theorem Graph.Entered.mono {g : Graph} {S S' : List Nat} (h : S ⊆ S') {a : Nat} :
    g.Entered S a → g.Entered S' a
  | .inl h' => .inl h'
  | .inr ⟨bs, b, hi, hb, hf⟩ => .inr ⟨bs, b, hi, h hb, hf⟩

/-- Each variable in `S'` and not in `S` is `addrOK` and `Entered` in `S'`. -/
def Graph.New (g : Graph) (S S' : List Nat) : Prop := ∀ a ∈ S', a ∉ S → g.addrOK S' a ∧ g.Entered S' a

theorem Graph.new_trans {g : Graph} {s₀ s₁ s' : List Nat} (h₀ : g.New s₀ s₁) (hs : s₁ ⊆ s')
    (h₁ : g.New s₁ s') : g.New s₀ s' := by
  intro a ha hn
  by_cases h : a ∈ s₁
  · exact ⟨addrOK_mono hs (h₀ a h hn).1, (h₀ a h hn).2.mono hs⟩
  · exact h₁ a ha h

theorem Graph.root_alloc {g : Graph} : ∀ {n a r : Nat}, g.root n a = some r → Instr.alloc r ∈ g.instrs
  | 0, _, _, h => by simp [Graph.root] at h
  | n + 1, a, r, h => by
    simp only [Graph.root] at h
    split at h
    · cases h; assumption
    · cases hb : g.binder a with
      | none => simp [hb] at h
      | some b => simp only [hb, Option.bind_some] at h; exact root_alloc h

theorem Graph.refs_sub {g : Graph} {x : Nat} {r : Instr} (h : r ∈ g.refs x) : r ∈ g.instrs := by
  unfold refs at h
  split at h
  · simp at h
  · exact (List.mem_filter.1 h).1

theorem stuck_none {step : Option (Bool × Bool × List Nat) → Instr → Option (Bool × Bool × List Nat)}
    (h : ∀ r, step none r = none) : ∀ rs : List Instr, rs.foldl step none = none
  | [] => rfl
  | r :: rs => by rw [List.foldl_cons, h r]; exact stuck_none h rs

theorem stuck_false {step : Option (Bool × Bool × List Nat) → Instr → Option (Bool × Bool × List Nat)}
    {b : Bool} {s : List Nat} (h : ∀ r, step (some (b, false, s)) r = some (b, false, s)) :
    ∀ rs : List Instr, rs.foldl step (some (b, false, s)) = some (b, false, s)
  | [] => rfl
  | r :: rs => by rw [List.foldl_cons, h r]; exact stuck_false h rs

/-- A fold that has failed, or run out, ends with no `only`. -/
theorem Graph.valStep_stuck (g : Graph) (f x : Nat) (rs : List Instr) :
    (∀ b s, rs.foldl (g.valStep .real f x) (some (b, false, s)) = some (b, false, s)) ∧
    rs.foldl (g.valStep .real f x) none = none :=
  ⟨fun _ _ => stuck_false (fun _ => rfl) rs, stuck_none (fun _ => rfl) rs⟩

theorem Graph.varStep_stuck (g : Graph) (f a : Nat) (rs : List Instr) :
    (∀ b s, rs.foldl (g.varStep .real f a) (some (b, false, s)) = some (b, false, s)) ∧
    rs.foldl (g.varStep .real f a) none = none :=
  ⟨fun _ _ => stuck_false (fun _ => rfl) rs, stuck_none (fun _ => rfl) rs⟩

/-- The fold of `onlyBound` over `rs`, given what a call of `varBound` leaves. -/
theorem Graph.fold_val {g : Graph} {f x : Nat}
    (ihV : ∀ seen a b s', g.Entered seen a → g.varBound .real f seen a = some (b, true, s') →
      seen ⊆ s' ∧ a ∈ s' ∧ g.New seen s') :
    ∀ (rs : List Instr) (b₀ : Bool) (s₀ : List Nat) (b : Bool) (s' : List Nat),
      rs.foldl (g.valStep .real f x) (some (b₀, true, s₀)) = some (b, true, s') →
      s₀ ⊆ s' ∧ (∀ r ∈ rs, g.refOKv s' x r) ∧ g.New s₀ s'
  | [], _, _, _, _, h => by
    simp only [List.foldl_nil, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨-, -, rfl⟩ := h
    exact ⟨fun _ h => h, fun _ h => by simp at h, fun _ h h' => absurd h h'⟩
  | r :: rs, b₀, s₀, b, s', h => by
    rw [List.foldl_cons] at h
    have stuckF := (g.valStep_stuck f x rs).1
    have stuckN := (g.valStep_stuck f x rs).2
    -- a step that keeps `seen`, and the rest
    have keep : ∀ b₁, g.valStep .real f x (some (b₀, true, s₀)) r = some (b₁, true, s₀) →
        g.refOKv s' x r → s₀ ⊆ s' ∧ (∀ r' ∈ r :: rs, g.refOKv s' x r') ∧ g.New s₀ s' := by
      intro b₁ hstep hok
      rw [hstep] at h
      obtain ⟨h1, h2, h3⟩ := fold_val ihV rs b₁ s₀ b s' h
      exact ⟨h1, fun r' hr' => (List.mem_cons.1 hr').elim (fun e => e ▸ hok) (h2 r'), h3⟩
    have failed : g.valStep .real f x (some (b₀, true, s₀)) r = some (false, false, s₀) → False := by
      intro hstep; rw [hstep, stuckF] at h; simp at h
    cases r with
    | debug _ => exact keep b₀ rfl trivial
    | call fn args =>
      by_cases hg : g.givenTx x args = true
      · exact keep true (by simp [valStep, hg]) hg
      · exact (failed (by simp [valStep, hg, Variant.fail])).elim
    | field y f' i =>
      by_cases hs : g.storesOnly f' = true
      · exact keep b₀ (by simp [valStep, hs]) hs
      · exact (failed (by simp [valStep, hs, Variant.fail])).elim
    | store a y =>
      by_cases hy : y = x
      · subst hy
        match hr : g.var a with
        | none => exact (failed (by simp [valStep, hr, Variant.fail])).elim
        | some r₀ =>
          have hstep : g.valStep .real f y (some (b₀, true, s₀)) (.store a y) =
              join b₀ (g.varBound .real f s₀ r₀) := by simp [valStep, hr]
          rw [hstep] at h
          match hv : g.varBound .real f s₀ r₀, h with
          | none, h => simp [join, stuckN] at h
          | some (b₁, false, s₁), h => simp [join, stuckF] at h
          | some (b₁, true, s₁), h =>
            simp only [join, ite_true] at h
            obtain ⟨hs₀, ha, hn₀⟩ := ihV s₀ r₀ b₁ s₁ (.inl (root_alloc hr)) hv
            obtain ⟨hs₁, hrs, hn₁⟩ := fold_val ihV rs _ s₁ b s' h
            refine ⟨fun _ h => hs₁ (hs₀ h), ?_, new_trans hn₀ hs₁ hn₁⟩
            intro r' hr'
            rcases List.mem_cons.1 hr' with rfl | hr'
            · exact ⟨rfl, r₀, hr, hs₁ ha⟩
            · exact hrs r' hr'
      · exact (failed (by simp [valStep, hy, Variant.fail])).elim
    | load _ _ => exact (failed (by simp [valStep, Variant.fail])).elim
    | alloc _ => exact (failed (by simp [valStep, Variant.fail])).elim
    | close _ => exact (failed (by simp [valStep, Variant.fail])).elim
    | other _ _ => exact (failed (by simp [valStep, Variant.fail])).elim

/-- The fold of `varBound` over `rs`. -/
theorem Graph.fold_var {g : Graph} {f a : Nat}
    (ihO : ∀ seen x b s', g.onlyBound .real f seen x = some (b, true, s') →
      seen ⊆ s' ∧ g.valOK s' x ∧ g.New seen s')
    (ihV : ∀ seen a b s', g.Entered seen a → g.varBound .real f seen a = some (b, true, s') →
      seen ⊆ s' ∧ a ∈ s' ∧ g.New seen s') :
    ∀ (rs : List Instr) (b₀ : Bool) (s₀ : List Nat) (b : Bool) (s' : List Nat),
      (∀ r ∈ rs, r ∈ g.instrs) → a ∈ s₀ →
      rs.foldl (g.varStep .real f a) (some (b₀, true, s₀)) = some (b, true, s') →
      s₀ ⊆ s' ∧ (∀ r ∈ rs, g.refOKa s' a r) ∧ g.New s₀ s'
  | [], _, _, _, _, _, _, h => by
    simp only [List.foldl_nil, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨-, -, rfl⟩ := h
    exact ⟨fun _ h => h, fun _ h => by simp at h, fun _ h h' => absurd h h'⟩
  | r :: rs, b₀, s₀, b, s', hsub, ha₀, h => by
    rw [List.foldl_cons] at h
    have hsub' : ∀ r' ∈ rs, r' ∈ g.instrs := fun r' h => hsub r' (List.mem_cons_of_mem _ h)
    have stuckF := (g.varStep_stuck f a rs).1
    have stuckN := (g.varStep_stuck f a rs).2
    have keep : g.varStep .real f a (some (b₀, true, s₀)) r = some (b₀, true, s₀) →
        g.refOKa s' a r → s₀ ⊆ s' ∧ (∀ r' ∈ r :: rs, g.refOKa s' a r') ∧ g.New s₀ s' := by
      intro hstep hok
      rw [hstep] at h
      obtain ⟨h1, h2, h3⟩ := fold_var ihO ihV rs b₀ s₀ b s' hsub' ha₀ h
      exact ⟨h1, fun r' hr' => (List.mem_cons.1 hr').elim (fun e => e ▸ hok) (h2 r'), h3⟩
    have failed : g.varStep .real f a (some (b₀, true, s₀)) r = some (false, false, s₀) → False := by
      intro hstep; rw [hstep, stuckF] at h; simp at h
    -- a step through a call that answered `only`, with what it leaves
    have through : ∀ (P : List Nat → Prop) (r₁ : Option (Bool × Bool × List Nat)),
        g.varStep .real f a (some (b₀, true, s₀)) r = join b₀ r₁ →
        (∀ b₁ s₁, r₁ = some (b₁, true, s₁) → s₀ ⊆ s₁ ∧ P s₁ ∧ g.New s₀ s₁) →
        (∀ s₁ s₂, s₁ ⊆ s₂ → P s₁ → g.refOKa s₂ a r) →
        s₀ ⊆ s' ∧ (∀ r' ∈ r :: rs, g.refOKa s' a r') ∧ g.New s₀ s' := by
      intro P r₁ hstep hpost hP
      rw [hstep] at h
      match r₁, h, hpost with
      | none, h, _ => simp [join, stuckN] at h
      | some (b₁, false, s₁), h, _ => simp [join, stuckF] at h
      | some (b₁, true, s₁), h, hpost =>
        simp only [join, ite_true] at h
        obtain ⟨hs₀, hp, hn₀⟩ := hpost b₁ s₁ rfl
        obtain ⟨hs₁, hrs, hn₁⟩ := fold_var ihO ihV rs _ s₁ b s' hsub' (hs₀ ha₀) h
        refine ⟨fun _ h => hs₁ (hs₀ h), ?_, new_trans hn₀ hs₁ hn₁⟩
        intro r' hr'
        rcases List.mem_cons.1 hr' with rfl | hr'
        · exact hP s₁ s' hs₁ hp
        · exact hrs r' hr'
    cases r with
    | load p y =>
      exact through (fun s => g.valOK s y) _ (by simp [varStep])
        (fun b₁ s₁ h₁ => ihO s₀ y b₁ s₁ h₁) (fun _ _ h hp => valOK_mono h hp)
    | close bs =>
      match hf : freeOf bs a with
      | some fv =>
        exact through (fun s => fv ∈ s) _ (by simp [varStep, hf])
          (fun b₁ s₁ h₁ => ihV s₀ fv b₁ s₁
            (.inr ⟨bs, a, hsub _ List.mem_cons_self, ha₀, hf⟩) h₁)
          (fun _ _ h hp fv' hfv' => by rw [hf] at hfv'; cases hfv'; exact h hp)
      | none => exact keep (by simp [varStep, hf]) (fun fv' hfv' => by rw [hf] at hfv'; cases hfv')
    | store _ y =>
      by_cases hy : y = a
      · subst hy; exact (failed (by simp [varStep, Variant.fail])).elim
      · exact keep (by simp [varStep, hy]) hy
    | debug _ => exact keep rfl trivial
    | call _ _ => exact (failed (by simp [varStep, Variant.fail])).elim
    | field _ _ _ => exact (failed (by simp [varStep, Variant.fail])).elim
    | alloc _ => exact (failed (by simp [varStep, Variant.fail])).elim
    | other _ _ => exact (failed (by simp [varStep, Variant.fail])).elim

theorem Graph.closed_calls (g : Graph) : ∀ f : Nat,
    (∀ seen x b s', g.onlyBound .real f seen x = some (b, true, s') →
      seen ⊆ s' ∧ g.valOK s' x ∧ g.New seen s') ∧
    (∀ seen a b s', g.Entered seen a → g.varBound .real f seen a = some (b, true, s') →
      seen ⊆ s' ∧ a ∈ s' ∧ g.New seen s')
  | 0 => ⟨fun _ _ _ _ h => by simp [Graph.onlyBound] at h, fun _ _ _ _ _ h => by simp [Graph.varBound] at h⟩
  | f + 1 => by
    obtain ⟨ihO, ihV⟩ := g.closed_calls f
    constructor
    · intro seen x b s' h
      rw [g.onlyBound_succ] at h
      obtain ⟨h1, h2, h3⟩ := fold_val ihV _ false seen b s' h
      exact ⟨h1, h2, h3⟩
    · intro seen a b s' hE h
      rw [g.varBound_succ] at h
      by_cases ha : a ∈ seen
      · simp [ha] at h
        obtain ⟨-, rfl⟩ := h
        exact ⟨fun _ h => h, ha, fun _ h h' => absurd h h'⟩
      · simp only [ne_eq, reduceCtorEq, not_false_eq_true, ha, and_false, ite_false] at h
        obtain ⟨h1, h2, h3⟩ := fold_var ihO ihV _ false (a :: seen) b s'
          (fun _ hr => refs_sub hr) List.mem_cons_self h
        refine ⟨fun _ h => h1 (List.mem_cons_of_mem _ h), h1 List.mem_cons_self, ?_⟩
        intro a' ha' hn
        by_cases e : a' = a
        · subst e; exact ⟨h2, hE.mono fun _ h => h1 (List.mem_cons_of_mem _ h)⟩
        · exact h3 a' ha' (by simp [e, hn])

/-- When the walk answers `only`, the value asked about and every variable it
read pass the checks, in the set of variables it read. -/
theorem Graph.walk_closed {g : Graph} {v : Nat} {b : Bool} {S : List Nat}
    (h : g.walk .real v = some (b, true, S)) :
    g.valOK S v ∧ ∀ a ∈ S, g.addrOK S a ∧ g.Entered S a := by
  obtain ⟨-, hv, hn⟩ := (g.closed_calls g.fuel).1 [] v b S h
  exact ⟨hv, fun a ha => hn a ha (by simp)⟩

end Txbypass.Bound
