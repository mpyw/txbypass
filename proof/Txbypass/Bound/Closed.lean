import Txbypass.Bound.Ends

/-!
# What a yes from the walk has read

`Graph.valOK S x` says each referrer of `x` is one the walk accepts, with
every place it stores `x` to in `S`. `Graph.addrOK S a` says the same of
the referrers of a variable: its loads are `valOK`, each literal that
captures it binds a free variable in `S`, and its address is never stored.
`Graph.Entered S a` says how the walk came to `a`: it is a variable of the
function, or a literal binds it to a variable in `S`.

A field the walk read (#258) has `Graph.fldOK S s i`: each referrer of the
struct variable `s` is an address of another field, an address of field
`i` that is `Graph.nameOK` (read as a variable is), a copy that is
`Graph.copyOK`, a call given the transaction with `s` its receiver, a
store into `s`, or a debug reference.

`Graph.walk_closed`: when the walk answers `only`, every place it read
passes its check in the set it read, and the value asked about is `valOK`.
A place met again adds nothing, as Go takes it: the call that read it first
checks its referrers, and the set is closed once that call is done.
-/

namespace Txbypass.Bound

/-- A referrer of value `x` that the walk accepts, with the places read in
`S`. -/
def Graph.refOKv (g : Graph) (S : List Place) (x : Nat) : Instr → Prop
  | .debug _ => True
  | .call _ args => g.givenTx x args = true
  | .field _ f _ => g.storesOnly f = true
  | .store a y => y = x ∧ ((∃ r, g.var a = some r ∧ .var r ∈ S) ∨
      (g.var a = none ∧ ∃ s i, g.fieldAt a = some (s, i) ∧ .fld s i ∈ S))
  | _ => False

def Graph.valOK (g : Graph) (S : List Place) (x : Nat) : Prop := ∀ r ∈ g.refs x, g.refOKv S x r

/-- A referrer of variable `a` that the walk accepts. -/
def Graph.refOKa (g : Graph) (S : List Place) (a : Nat) : Instr → Prop
  | .load _ y => g.valOK S y
  | .close bs => ∀ fv, freeOf bs a = some fv → .var fv ∈ S
  | .store _ y => y ≠ a
  | .debug _ => True
  | _ => False

def Graph.addrOK (g : Graph) (S : List Place) (a : Nat) : Prop := ∀ r ∈ g.refs a, g.refOKa S a r

/-- A referrer of an address of a field the walk read. -/
def Graph.refOKn (g : Graph) (S : List Place) (a : Nat) : Instr → Prop
  | .load _ y => g.valOK S y
  | .store _ y => y ≠ a
  | .debug _ => True
  | _ => False

def Graph.nameOK (g : Graph) (S : List Place) (a : Nat) : Prop := ∀ r ∈ g.refs a, g.refOKn S a r

/-- A referrer of a copy `x` of a struct whose field `i` the walk read. -/
def Graph.refOKc (g : Graph) (S : List Place) (x i : Nat) : Instr → Prop
  | .ext _ f j => j = i → g.valOK S f
  | .call _ args => g.givenTx x args = true
  | .store a y => y = x ∧ Instr.alloc a ∈ g.instrs ∧ .fld a i ∈ S
  | .debug _ => True
  | _ => False

def Graph.copyOK (g : Graph) (S : List Place) (x i : Nat) : Prop := ∀ r ∈ g.refs x, g.refOKc S x i r

/-- A referrer of the struct variable `s` whose field `i` the walk read. -/
def Graph.refOKs (g : Graph) (S : List Place) (s i : Nat) : Instr → Prop
  | .field _ a j => j = i → g.nameOK S a
  | .copy _ y => g.copyOK S y i
  | .call _ args => g.givenTx s args = true
  | .store a y => a = s ∧ y ≠ s
  | .debug _ => True
  | _ => False

def Graph.fldOK (g : Graph) (S : List Place) (s i : Nat) : Prop := ∀ r ∈ g.refs s, g.refOKs S s i r

variable {g : Graph}

theorem Graph.valOK_mono {S S' : List Place} (h : S ⊆ S') {x : Nat} (hx : g.valOK S x) :
    g.valOK S' x := by
  intro r hr
  have := hx r hr
  cases r with
  | store a y =>
    obtain ⟨e, ⟨r, hr, hS⟩ | ⟨hv, s, i, hf, hS⟩⟩ := this
    · exact ⟨e, .inl ⟨r, hr, h hS⟩⟩
    · exact ⟨e, .inr ⟨hv, s, i, hf, h hS⟩⟩
  | _ => exact this

theorem Graph.addrOK_mono {S S' : List Place} (h : S ⊆ S') {a : Nat} (ha : g.addrOK S a) :
    g.addrOK S' a := by
  intro r hr
  have := ha r hr
  cases r with
  | load _ y => exact valOK_mono h this
  | close bs => exact fun fv hfv => h (this fv hfv)
  | _ => exact this

theorem Graph.nameOK_mono {S S' : List Place} (h : S ⊆ S') {a : Nat} (ha : g.nameOK S a) :
    g.nameOK S' a := by
  intro r hr
  have := ha r hr
  cases r with
  | load _ y => exact valOK_mono h this
  | _ => exact this

theorem Graph.copyOK_mono {S S' : List Place} (h : S ⊆ S') {x i : Nat} (hx : g.copyOK S x i) :
    g.copyOK S' x i := by
  intro r hr
  have := hx r hr
  cases r with
  | ext _ f j => exact fun hj => valOK_mono h (this hj)
  | store a y => exact ⟨this.1, this.2.1, h this.2.2⟩
  | _ => exact this

theorem Graph.fldOK_mono {S S' : List Place} (h : S ⊆ S') {s i : Nat} (hs : g.fldOK S s i) :
    g.fldOK S' s i := by
  intro r hr
  have := hs r hr
  cases r with
  | field _ a j => exact fun hj => nameOK_mono h (this hj)
  | copy _ y => exact copyOK_mono h this
  | _ => exact this

/-- A variable of the function, or a free variable that a literal binds to a
variable in `S`. -/
def Graph.Entered (g : Graph) (S : List Place) (a : Nat) : Prop :=
  Instr.alloc a ∈ g.instrs ∨ ∃ bs b, Instr.close bs ∈ g.instrs ∧ .var b ∈ S ∧ freeOf bs b = some a

theorem Graph.Entered.mono {S S' : List Place} (h : S ⊆ S') {a : Nat} :
    g.Entered S a → g.Entered S' a
  | .inl h' => .inl h'
  | .inr ⟨bs, b, hi, hb, hf⟩ => .inr ⟨bs, b, hi, h hb, hf⟩

/-- A place passes its check in `S`, and the walk came to it as Go does. -/
def Graph.PlaceOK (g : Graph) (S : List Place) : Place → Prop
  | .var a => g.addrOK S a ∧ g.Entered S a
  | .fld s i => g.fldOK S s i ∧ Instr.alloc s ∈ g.instrs

theorem Graph.PlaceOK.mono {S S' : List Place} (h : S ⊆ S') : ∀ {p : Place}, g.PlaceOK S p → g.PlaceOK S' p
  | .var _, ⟨ha, he⟩ => ⟨addrOK_mono h ha, he.mono h⟩
  | .fld _ _, ⟨hf, ha⟩ => ⟨fldOK_mono h hf, ha⟩

/-- Each place in `S'` and not in `S` passes its check in `S'`. -/
def Graph.New (g : Graph) (S S' : List Place) : Prop := ∀ p ∈ S', p ∉ S → g.PlaceOK S' p

theorem Graph.new_refl (S : List Place) : g.New S S := fun _ h h' => absurd h h'

theorem Graph.new_trans {s₀ s₁ s' : List Place} (h₀ : g.New s₀ s₁) (hs : s₁ ⊆ s')
    (h₁ : g.New s₁ s') : g.New s₀ s' := by
  intro p hp hn
  by_cases h : p ∈ s₁
  · exact (h₀ p h hn).mono hs
  · exact h₁ p hp h

theorem Graph.root_alloc : ∀ {n a r : Nat}, g.root n a = some r → Instr.alloc r ∈ g.instrs
  | 0, _, _, h => by simp [Graph.root] at h
  | n + 1, a, r, h => by
    simp only [Graph.root] at h
    split at h
    · cases h; assumption
    · cases hb : g.binder a with
      | none => simp [hb] at h
      | some b => simp only [hb, Option.bind_some] at h; exact root_alloc h

theorem Graph.fieldAt_some {a s i : Nat} (h : g.fieldAt a = some (s, i)) :
    Instr.field s a i ∈ g.instrs ∧ Instr.alloc s ∈ g.instrs := by
  obtain ⟨ins, hi, hf⟩ := List.exists_of_findSome?_eq_some h
  cases ins with
  | field s' f' j =>
    simp only at hf
    split at hf
    · rename_i hc
      cases hf; obtain ⟨rfl, ha⟩ := hc; exact ⟨hi, ha⟩
    · cases hf
  | _ => simp at hf

theorem Graph.refs_sub {x : Nat} {r : Instr} (h : r ∈ g.refs x) : r ∈ g.instrs := by
  unfold refs at h
  split at h
  · simp at h
  · exact (List.mem_filter.1 h).1

theorem stuck_none {step : Answer → Instr → Answer}
    (h : ∀ r, step none r = none) : ∀ rs : List Instr, rs.foldl step none = none
  | [] => rfl
  | r :: rs => by rw [List.foldl_cons, h r]; exact stuck_none h rs

theorem stuck_false {step : Answer → Instr → Answer}
    {b : Bool} {s : List Place} (h : ∀ r, step (some (b, false, s)) r = some (b, false, s)) :
    ∀ rs : List Instr, rs.foldl step (some (b, false, s)) = some (b, false, s)
  | [] => rfl
  | r :: rs => by rw [List.foldl_cons, h r]; exact stuck_false h rs

theorem join_true {b b' : Bool} {r : Answer} {s : List Place} (h : join b r = some (b', true, s)) :
    ∃ b'', r = some (b'', true, s) := by
  match r, h with
  | some (b₁, true, s₁), h => simp only [join, ite_true, Option.some.injEq, Prod.mk.injEq] at h; exact ⟨b₁, by rw [h.2.2]⟩
  | some (b₁, false, s₁), h => simp [join] at h
  | none, h => simp [join] at h

theorem fail_true {b b' : Bool} {s s' : List Place} (h : Variant.real.fail b s = some (b', true, s')) : False := by
  simp [Variant.fail] at h

/-- A fold whose steps each keep a set that grows, with what each leaves,
ends with every referrer checked. -/
theorem fold_ok {step : Answer → Instr → Answer} {P : List Place → Instr → Prop} {base : List Place}
    (hF : ∀ r b s, step (some (b, false, s)) r = some (b, false, s))
    (hN : ∀ r, step none r = none)
    (hP : ∀ {s s' : List Place} {r : Instr}, s ⊆ s' → P s r → P s' r) :
    ∀ (rs : List Instr), (∀ r ∈ rs, ∀ b₀ s₀ b₁ s₁, base ⊆ s₀ →
        step (some (b₀, true, s₀)) r = some (b₁, true, s₁) → s₀ ⊆ s₁ ∧ P s₁ r ∧ g.New s₀ s₁) →
      ∀ b₀ s₀ b s', base ⊆ s₀ → rs.foldl step (some (b₀, true, s₀)) = some (b, true, s') →
      s₀ ⊆ s' ∧ (∀ r ∈ rs, P s' r) ∧ g.New s₀ s'
  | [], _, _, s₀, _, s', _, h => by
    simp only [List.foldl_nil, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨-, -, rfl⟩ := h
    exact ⟨fun _ h => h, fun _ h => by simp at h, Graph.new_refl _⟩
  | r :: rs, hs, b₀, s₀, b, s', hb, h => by
    rw [List.foldl_cons] at h
    have stuckN : ∀ rs : List Instr, rs.foldl step none = none := stuck_none hN
    match hr : step (some (b₀, true, s₀)) r, h with
    | none, h => rw [stuckN] at h; cases h
    | some (b₁, false, s₁), h => rw [stuck_false (hF · b₁ s₁) rs] at h; simp at h
    | some (b₁, true, s₁), h =>
      obtain ⟨h1, h2, h3⟩ := hs r List.mem_cons_self b₀ s₀ b₁ s₁ hb hr
      obtain ⟨h4, h5, h6⟩ := fold_ok (P := P) hF hN hP rs (fun r' hr' => hs r' (List.mem_cons_of_mem _ hr'))
        b₁ s₁ b s' (fun _ h => h1 (hb h)) h
      refine ⟨fun _ h => h4 (h1 h), fun r' hr' => ?_, Graph.new_trans h3 h4 h6⟩
      rcases List.mem_cons.1 hr' with rfl | hr'
      · exact hP h4 h2
      · exact h5 r' hr'

/-- A step through a call that answered `only`, with what the call leaves. -/
theorem through {b₀ b₁ : Bool} {s₀ s₁ : List Place} {r : Answer} {P : List Place → Prop}
    (h : join b₀ r = some (b₁, true, s₁))
    (hpost : ∀ b s, r = some (b, true, s) → s₀ ⊆ s ∧ P s ∧ g.New s₀ s) :
    s₀ ⊆ s₁ ∧ P s₁ ∧ g.New s₀ s₁ := by
  obtain ⟨b'', rfl⟩ := join_true h
  exact hpost b'' s₁ rfl

theorem keep_ok {b₀ b₁ : Bool} {s₀ s₁ : List Place} {P : List Place → Prop}
    (h : some (b₀, true, s₀) = some (b₁, true, s₁)) (hp : P s₀) : s₀ ⊆ s₁ ∧ P s₁ ∧ g.New s₀ s₁ := by
  simp only [Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨-, -, rfl⟩ := h
  exact ⟨fun _ h => h, hp, Graph.new_refl _⟩

section
variable {f : Nat}
  (ihO : ∀ seen x b s', g.onlyBound .real f seen x = some (b, true, s') →
    seen ⊆ s' ∧ g.valOK s' x ∧ g.New seen s')
  (ihV : ∀ seen a b s', g.Entered seen a → g.varBound .real f seen a = some (b, true, s') →
    seen ⊆ s' ∧ Place.var a ∈ s' ∧ g.New seen s')
  (ihF : ∀ seen s i b s', Instr.alloc s ∈ g.instrs → g.fldBound .real f seen s i = some (b, true, s') →
    seen ⊆ s' ∧ Place.fld s i ∈ s' ∧ g.New seen s')
  (ihN : ∀ seen a b s', g.nameBound .real f seen a = some (b, true, s') →
    seen ⊆ s' ∧ g.nameOK s' a ∧ g.New seen s')
  (ihC : ∀ seen x i b s', g.copyBound .real f seen x i = some (b, true, s') →
    seen ⊆ s' ∧ g.copyOK s' x i ∧ g.New seen s')
include ihV ihF

theorem Graph.val_step {x : Nat} {r : Instr} {b₀ b₁ : Bool} {s₀ s₁ : List Place}
    (h : g.valStep .real f x (some (b₀, true, s₀)) r = some (b₁, true, s₁)) :
    s₀ ⊆ s₁ ∧ g.refOKv s₁ x r ∧ g.New s₀ s₁ := by
  cases r with
  | debug _ => exact (by apply keep_ok h; exact trivial)
  | call fn args =>
    simp only [valStep] at h
    split at h
    · rename_i hg; exact (by apply keep_ok h; exact hg)
    · exact (fail_true h).elim
  | field y f' i =>
    simp only [valStep, reduceCtorEq, decide_false, Bool.false_or] at h
    split at h
    · rename_i hs; exact (by apply keep_ok h; exact hs)
    · exact (fail_true h).elim
  | store a y =>
    simp only [valStep, reduceCtorEq, ite_false] at h
    split at h
    · rename_i hy
      subst hy
      split at h
      · rename_i r₀ hr
        exact through (P := fun s => g.refOKv s y (.store a y)) h fun b s hv => by
          obtain ⟨h1, h2, h3⟩ := ihV s₀ r₀ b s (.inl (root_alloc hr)) hv
          exact ⟨h1, ⟨rfl, .inl ⟨r₀, hr, h2⟩⟩, h3⟩
      · rename_i hr
        simp only [fieldFor, reduceCtorEq, ite_false] at h
        split at h
        · rename_i s' i hfa
          exact through (P := fun s => g.refOKv s y (.store a y)) h fun b s hv => by
            obtain ⟨h1, h2, h3⟩ := ihF s₀ s' i b s (fieldAt_some hfa).2 hv
            exact ⟨h1, ⟨rfl, .inr ⟨hr, s', i, hfa, h2⟩⟩, h3⟩
        · exact (fail_true h).elim
    · exact (fail_true h).elim
  | _ => exact (fail_true h).elim

end

section
variable {f : Nat}
  (ihO : ∀ seen x b s', g.onlyBound .real f seen x = some (b, true, s') →
    seen ⊆ s' ∧ g.valOK s' x ∧ g.New seen s')
  (ihV : ∀ seen a b s', g.Entered seen a → g.varBound .real f seen a = some (b, true, s') →
    seen ⊆ s' ∧ Place.var a ∈ s' ∧ g.New seen s')
  (ihF : ∀ seen s i b s', Instr.alloc s ∈ g.instrs → g.fldBound .real f seen s i = some (b, true, s') →
    seen ⊆ s' ∧ Place.fld s i ∈ s' ∧ g.New seen s')
  (ihN : ∀ seen a b s', g.nameBound .real f seen a = some (b, true, s') →
    seen ⊆ s' ∧ g.nameOK s' a ∧ g.New seen s')
  (ihC : ∀ seen x i b s', g.copyBound .real f seen x i = some (b, true, s') →
    seen ⊆ s' ∧ g.copyOK s' x i ∧ g.New seen s')

include ihO ihV in
theorem Graph.var_step {a : Nat} {r : Instr} {b₀ b₁ : Bool} {s₀ s₁ : List Place} (hi : r ∈ g.instrs)
    (ha : Place.var a ∈ s₀) (h : g.varStep .real f a (some (b₀, true, s₀)) r = some (b₁, true, s₁)) :
    s₀ ⊆ s₁ ∧ g.refOKa s₁ a r ∧ g.New s₀ s₁ := by
  cases r with
  | load p y =>
    exact through (P := fun s => g.valOK s y) h fun b s hv => ihO s₀ y b s hv
  | close bs =>
    simp only [varStep] at h
    split at h
    · rename_i fv hf
      exact through (P := fun s => g.refOKa s a (.close bs)) h fun b s hv => by
        obtain ⟨h1, h2, h3⟩ := ihV s₀ fv b s (.inr ⟨bs, a, hi, ha, hf⟩) hv
        exact ⟨h1, fun fv' hfv' => by rw [hf] at hfv'; cases hfv'; exact h2, h3⟩
    · rename_i hf
      exact (by apply keep_ok h; exact fun fv' hfv' => by rw [hf] at hfv'; cases hfv')
  | store _ y =>
    simp only [varStep, reduceCtorEq, false_or] at h
    split at h
    · rename_i hy; exact (by apply keep_ok h; exact hy)
    · exact (fail_true h).elim
  | debug _ => exact (by apply keep_ok h; exact trivial)
  | _ => exact (fail_true h).elim

include ihN ihC in
theorem Graph.fld_step {s i : Nat} {r : Instr} {b₀ b₁ : Bool} {s₀ s₁ : List Place}
    (h : g.fldStep .real f s i (some (b₀, true, s₀)) r = some (b₁, true, s₁)) :
    s₀ ⊆ s₁ ∧ g.refOKs s₁ s i r ∧ g.New s₀ s₁ := by
  cases r with
  | field _ a j =>
    simp only [fldStep] at h
    split at h
    · rename_i hj
      exact through (P := fun s' => g.refOKs s' s i (.field _ a j)) h fun b s' hv => by
        obtain ⟨h1, h2, h3⟩ := ihN s₀ a b s' hv
        exact ⟨h1, fun _ => h2, h3⟩
    · rename_i hj
      exact (by apply keep_ok h; exact fun e => absurd e hj)
  | copy _ y =>
    exact through (P := fun s' => g.copyOK s' y i) h fun b s' hv => ihC s₀ y i b s' hv
  | call _ args =>
    simp only [fldStep, reduceCtorEq, ite_false] at h
    split at h
    · rename_i hg; exact (by apply keep_ok h; exact hg)
    · exact (fail_true h).elim
  | store a y =>
    simp only [fldStep] at h
    split at h
    · rename_i hy; exact (by apply keep_ok h; exact hy)
    · exact (fail_true h).elim
  | debug _ => exact (by apply keep_ok h; exact trivial)
  | _ => exact (fail_true h).elim

include ihO in
theorem Graph.name_step {a : Nat} {r : Instr} {b₀ b₁ : Bool} {s₀ s₁ : List Place}
    (h : g.nameStep .real f a (some (b₀, true, s₀)) r = some (b₁, true, s₁)) :
    s₀ ⊆ s₁ ∧ g.refOKn s₁ a r ∧ g.New s₀ s₁ := by
  cases r with
  | load p y => exact through (P := fun s => g.valOK s y) h fun b s hv => ihO s₀ y b s hv
  | store _ y =>
    simp only [nameStep] at h
    split at h
    · rename_i hy; exact (by apply keep_ok h; exact hy)
    · exact (fail_true h).elim
  | debug _ => exact (by apply keep_ok h; exact trivial)
  | _ => exact (fail_true h).elim

include ihO ihF in
theorem Graph.copy_step {x i : Nat} {r : Instr} {b₀ b₁ : Bool} {s₀ s₁ : List Place}
    (h : g.copyStep .real f x i (some (b₀, true, s₀)) r = some (b₁, true, s₁)) :
    s₀ ⊆ s₁ ∧ g.refOKc s₁ x i r ∧ g.New s₀ s₁ := by
  cases r with
  | ext _ f' j =>
    simp only [copyStep] at h
    split at h
    · rename_i hj
      exact through (P := fun s => g.refOKc s x i (.ext _ f' j)) h fun b s hv => by
        obtain ⟨h1, h2, h3⟩ := ihO s₀ f' b s hv
        exact ⟨h1, fun _ => h2, h3⟩
    · rename_i hj
      exact (by apply keep_ok h; exact fun e => absurd e hj)
  | call _ args =>
    simp only [copyStep] at h
    split at h
    · rename_i hg; exact (by apply keep_ok h; exact hg)
    · exact (fail_true h).elim
  | store a y =>
    simp only [copyStep] at h
    split at h
    · rename_i hy
      exact through (P := fun s => g.refOKc s x i (.store a y)) h fun b s hv => by
        obtain ⟨h1, h2, h3⟩ := ihF s₀ a i b s hy.2 hv
        exact ⟨h1, ⟨hy.1, hy.2, h2⟩, h3⟩
    · exact (fail_true h).elim
  | debug _ => exact (by apply keep_ok h; exact trivial)
  | _ => exact (fail_true h).elim

end

theorem Graph.closed_calls (g : Graph) : ∀ f : Nat,
    (∀ seen x b s', g.onlyBound .real f seen x = some (b, true, s') →
      seen ⊆ s' ∧ g.valOK s' x ∧ g.New seen s') ∧
    (∀ seen a b s', g.Entered seen a → g.varBound .real f seen a = some (b, true, s') →
      seen ⊆ s' ∧ Place.var a ∈ s' ∧ g.New seen s') ∧
    (∀ seen s i b s', Instr.alloc s ∈ g.instrs → g.fldBound .real f seen s i = some (b, true, s') →
      seen ⊆ s' ∧ Place.fld s i ∈ s' ∧ g.New seen s') ∧
    (∀ seen a b s', g.nameBound .real f seen a = some (b, true, s') →
      seen ⊆ s' ∧ g.nameOK s' a ∧ g.New seen s') ∧
    (∀ seen x i b s', g.copyBound .real f seen x i = some (b, true, s') →
      seen ⊆ s' ∧ g.copyOK s' x i ∧ g.New seen s')
  | 0 => ⟨fun _ _ _ _ h => by simp [Graph.onlyBound] at h, fun _ _ _ _ _ h => by simp [Graph.varBound] at h,
      fun _ _ _ _ _ _ h => by simp [Graph.fldBound] at h, fun _ _ _ _ h => by simp [Graph.nameBound] at h,
      fun _ _ _ _ _ h => by simp [Graph.copyBound] at h⟩
  | f + 1 => by
    obtain ⟨ihO, ihV, ihF, ihN, ihC⟩ := g.closed_calls f
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro seen x b s' h
      rw [g.onlyBound_succ] at h
      exact fold_ok (P := fun s r => g.refOKv s x r) (base := [])
        (fun r _ _ => by cases r <;> rfl) (fun r => by cases r <;> rfl)
        (fun hs hp => by
          rename_i s s' r
          cases r with
          | store a y =>
            obtain ⟨e, ⟨r, hr, hS⟩ | ⟨hv, s₂, i, hf, hS⟩⟩ := hp
            · exact ⟨e, .inl ⟨r, hr, hs hS⟩⟩
            · exact ⟨e, .inr ⟨hv, s₂, i, hf, hs hS⟩⟩
          | _ => exact hp)
        _ (fun r _ b₀ s₀ b₁ s₁ _ hst => g.val_step ihV ihF hst) false seen b s' (fun _ h => by simp at h) h
        |> fun ⟨h1, h2, h3⟩ => ⟨h1, h2, h3⟩
    · intro seen a b s' hE h
      rw [g.varBound_succ] at h
      by_cases ha : Place.var a ∈ seen
      · simp [ha] at h
        obtain ⟨-, rfl⟩ := h
        exact ⟨fun _ h => h, ha, Graph.new_refl _⟩
      · simp only [ne_eq, reduceCtorEq, not_false_eq_true, ha, and_false, ite_false] at h
        obtain ⟨h1, h2, h3⟩ := fold_ok (P := fun s r => g.refOKa s a r) (base := [.var a])
          (fun r _ _ => by cases r <;> rfl) (fun r => by cases r <;> rfl)
          (fun hs hp => by
            rename_i s s' r
            cases r with
            | load _ y => exact valOK_mono hs hp
            | close bs => exact fun fv hfv => hs (hp fv hfv)
            | _ => exact hp)
          _ (fun r hr b₀ s₀ b₁ s₁ hb hst =>
            g.var_step ihO ihV (refs_sub hr) (hb List.mem_cons_self) hst)
          false (.var a :: seen) b s' (fun _ h => by simp at h; simp [h]) h
        refine ⟨fun _ h => h1 (List.mem_cons_of_mem _ h), h1 List.mem_cons_self, ?_⟩
        intro p hp hn
        by_cases e : p = .var a
        · subst e; exact ⟨h2, hE.mono fun _ h => h1 (List.mem_cons_of_mem _ h)⟩
        · exact h3 p hp (by simp [e, hn])
    · intro seen s i b s' hA h
      rw [g.fldBound_succ] at h
      by_cases hs : Place.fld s i ∈ seen
      · simp [hs] at h
        obtain ⟨-, rfl⟩ := h
        exact ⟨fun _ h => h, hs, Graph.new_refl _⟩
      · simp only [hs, ite_false] at h
        obtain ⟨h1, h2, h3⟩ := fold_ok (P := fun s' r => g.refOKs s' s i r) (base := [])
          (fun r _ _ => by cases r <;> rfl) (fun r => by cases r <;> rfl)
          (fun hs hp => by
            rename_i s₁ s₂ r
            cases r with
            | field _ a j => exact fun hj => nameOK_mono hs (hp hj)
            | copy _ y => exact copyOK_mono hs hp
            | _ => exact hp)
          _ (fun r _ b₀ s₀ b₁ s₁ _ hst => g.fld_step ihN ihC hst)
          false (.fld s i :: seen) b s' (fun _ h => by simp at h) h
        refine ⟨fun _ h => h1 (List.mem_cons_of_mem _ h), h1 List.mem_cons_self, ?_⟩
        intro p hp hn
        by_cases e : p = .fld s i
        · subst e; exact ⟨h2, hA⟩
        · exact h3 p hp (by simp [e, hn])
    · intro seen a b s' h
      rw [g.nameBound_succ] at h
      exact fold_ok (P := fun s r => g.refOKn s a r) (base := [])
        (fun r _ _ => by cases r <;> rfl) (fun r => by cases r <;> rfl)
        (fun hs hp => by
          rename_i s s' r
          cases r with
          | load _ y => exact valOK_mono hs hp
          | _ => exact hp)
        _ (fun r _ b₀ s₀ b₁ s₁ _ hst => g.name_step ihO hst) false seen b s' (fun _ h => by simp at h) h
    · intro seen x i b s' h
      rw [g.copyBound_succ] at h
      exact fold_ok (P := fun s r => g.refOKc s x i r) (base := [])
        (fun r _ _ => by cases r <;> rfl) (fun r => by cases r <;> rfl)
        (fun hs hp => by
          rename_i s s' r
          cases r with
          | ext _ f' j => exact fun hj => valOK_mono hs (hp hj)
          | store a y => exact ⟨hp.1, hp.2.1, hs hp.2.2⟩
          | _ => exact hp)
        _ (fun r _ b₀ s₀ b₁ s₁ _ hst => g.copy_step ihO ihF hst) false seen b s' (fun _ h => by simp at h) h

/-- When the walk answers `only`, the value asked about and every place it
read pass the checks, in the set of places it read. -/
theorem Graph.walk_closed {v : Nat} {b : Bool} {S : List Place}
    (h : g.walk .real v = some (b, true, S)) :
    g.valOK S v ∧ ∀ p ∈ S, g.PlaceOK S p := by
  obtain ⟨-, hv, hn⟩ := (g.closed_calls g.fuel).1 [] v b S h
  exact ⟨hv, fun p hp => hn p hp (by simp)⟩

end Txbypass.Bound
