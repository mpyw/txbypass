import Txbypass.Handle.Rule
import Txbypass.Handle.Wf

/-!
# `Of` is sound

A handle means every run gives that root: `Graph.of_sound`, on every graph.
The statement is for the answer of `of` for any way `W`, since the answer for
a φ-node is read from the answers for its edges with the φ-node on the way.
A run that reaches a value of the way is the run of an outer φ-node or
variable, whose answer the outer value is checking. It may end there with no
field when that value is in `near`, put on the way since the innermost field
selection: an edge came back to it, and going around adds nothing. With
`W = []` it cannot end there, and `of_sound` follows.

A run of a φ-node may come back to it any number of times, each time with
fields, before it leaves the loop. `Run.unroll` takes it one pass at a time.
-/

namespace Txbypass.Handle

/-- The values on the way are φ-nodes and variables. -/
def WayOK (g : Graph) (W : List Nat) : Prop :=
  ∀ q ∈ W, (∃ es, g.node q = .phi es) ∨ (∃ x, g.node q = .var x)

theorem WayOK.cons {g : Graph} {W : List Nat} {v : Nat} (h : WayOK g W)
    (hv : (∃ es, g.node v = .phi es) ∨ (∃ x, g.node v = .var x)) : WayOK g (v :: W) := by
  intro q hq
  rcases List.mem_cons.mp hq with rfl | hq
  · exact hv
  · exact h q hq

theorem Run.of_mem {g : Graph} {W : List Nat} {v r : Nat} {gs : List Nat}
    (h : Run g W v r gs) (hv : v ∈ W) (hk : g.node v ≠ .root) : r = v ∧ gs = [] := by
  cases h with
  | cut => exact ⟨rfl, rfl⟩
  | root hn => exact absurd hn hk
  | copy hv' => exact absurd hv hv'
  | field hv' => exact absurd hv hv'
  | var hv' => exact absurd hv hv'
  | phi hv' => exact absurd hv hv'

theorem Res.self {g : Graph} {W : List Nat} {v r : Nat} {gs : List Nat}
    (h : Run g W v r gs) : Res g W ⟨v, []⟩ r gs := ⟨gs, h, by simp⟩

/-- The first time a run of the way `W` reaches `v`, it is a run of an edge of
`v` that stops at `v`. A field selected on the way back would be a field
selected on a cycle, which `Graph.fieldFree` leaves out. -/
theorem Run.collapse_gen {g : Graph} (hf : g.fieldFree = true) {W : List Nat} {v : Nat}
    (hv : v ∉ W) (hk : (∃ es, g.node v = .phi es) ∨ (∃ x, g.node v = .var x)) :
    ∀ {x r : Nat} {gs : List Nat}, Run g W x r gs → Reach g v x →
      (Run g (v :: W) x r gs ∧ r ≠ v) ∨
      ((∃ y ∈ g.succs v, Run g (v :: W) y r gs ∧ r ≠ v) ∧ Reach g x v) := by
  have hnr : g.node v ≠ .root := by
    rcases hk with ⟨es, h⟩ | ⟨x, h⟩ <;> simp [h]
  intro x r gs h
  induction h with
  | @cut x hx =>
    intro _
    refine .inl ⟨.cut (List.mem_cons_of_mem _ hx), ?_⟩
    rintro rfl
    exact hv hx
  | @root x hn =>
    intro _
    refine .inl ⟨.root hn, ?_⟩
    rintro rfl
    exact hnr hn
  | @copy x y r gs hx hn h ih =>
    intro hr
    have hxv : x ≠ v := by rintro rfl; exact hnr (by rcases hk with ⟨es, h⟩ | ⟨z, h⟩ <;> simp_all)
    have hy : y ∈ g.succs x := by simp [Graph.succs, hn, Node.ops]
    rcases ih (.tail hr hy) with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact .inl ⟨.copy (by simp [hx, hxv]) hn h1, h2⟩
    · exact .inr ⟨h1, Reach.head hy h2⟩
  | @field x y i r gs hx hn h ih =>
    intro hr
    have hy : y ∈ g.succs x := by simp [Graph.succs, hn, Node.ops]
    have hxv : x ≠ v := by rintro rfl; exact hnr (by rcases hk with ⟨es, h⟩ | ⟨z, h⟩ <;> simp_all)
    rcases ih (.tail hr hy) with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact .inl ⟨.field (by simp [hx, hxv]) hn h1, h2⟩
    · exact absurd ⟨y, hy, Reach.trans h2 hr⟩ (Graph.fieldFree_spec hf hn)
  | @var x y r gs hx hn h ih =>
    intro hr
    have hy : y ∈ g.succs x := by simp [Graph.succs, hn, Node.ops]
    rcases ih (.tail hr hy) with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · by_cases hxv : x = v
      · subst hxv
        exact .inr ⟨⟨y, hy, h1, h2⟩, .refl _⟩
      · exact .inl ⟨.var (by simp [hx, hxv]) hn h1, h2⟩
    · exact .inr ⟨h1, Reach.head hy h2⟩
  | @phi x e r es gs hx hn he h ih =>
    intro hr
    have hy : e ∈ g.succs x := by simp [Graph.succs, hn, Node.ops, he]
    rcases ih (.tail hr hy) with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · by_cases hxv : x = v
      · subst hxv
        exact .inr ⟨⟨e, hy, h1, h2⟩, .refl _⟩
      · exact .inl ⟨.phi (by simp [hx, hxv]) hn he h1, h2⟩
    · exact .inr ⟨h1, Reach.head hy h2⟩

theorem Run.collapse {g : Graph} (hf : g.fieldFree = true) {W : List Nat} {v r : Nat}
    {gs : List Nat} (hv : v ∉ W)
    (hk : (∃ es, g.node v = .phi es) ∨ (∃ x, g.node v = .var x))
    (h : Run g W v r gs) : ∃ y ∈ g.succs v, Run g (v :: W) y r gs ∧ r ≠ v := by
  have hnr : g.node v ≠ .root := by
    rcases hk with ⟨es, h⟩ | ⟨x, h⟩ <;> simp [h]
  rcases Run.collapse_gen hf hv hk h (.refl _) with ⟨h1, h2⟩ | ⟨h1, _⟩
  · exact absurd (Run.of_mem h1 (List.mem_cons_self) hnr).1 h2
  · exact h1

/-! ### What the loop of `samePhi` leaves -/

theorem Variant.scanStep_fst {var : Variant} {g : Graph} {way near : List Nat} {v : Nat}
    {s s1 : Scan} {q : Path} (h : var.scanStep g way near v s q = some s1) :
    (∀ p0, s.1 = some p0 → s1.1 = some p0) ∧ (var.skipped g near v q = false → s1.1 = some q) := by
  obtain ⟨p, back⟩ := s
  unfold Variant.scanStep at h
  by_cases hk : var.skipped g near v q = true
  · simp only [hk] at h
    refine ⟨?_, fun hf => by simp [hk] at hf⟩
    cases back with
    | none => simp at h; subst h; intro p0 hp; exact hp
    | some b =>
      simp only at h
      by_cases hb : way.idxOf b.base < way.idxOf q.base
      · simp only [hb, ↓reduceIte] at h; simp at h; subst h; intro p0 hp; exact hp
      · simp only [hb, ↓reduceIte] at h; simp at h; subst h; intro p0 hp; exact hp
  · simp only [hk, ↓reduceIte] at h
    cases p with
    | none =>
      simp at h; subst h
      exact ⟨fun p0 hp => by simp at hp, fun _ => rfl⟩
    | some p =>
      simp only at h
      by_cases hp : p = q
      · simp only [hp, ↓reduceIte] at h; simp at h; subst h
        refine ⟨fun p0 hp0 => ?_, fun _ => rfl⟩
        simp at hp0; simp [← hp0, hp]
      · simp only [hp, ↓reduceIte] at h; simp at h

theorem Variant.scan_keeps {var : Variant} {g : Graph} {way near : List Nat} {v : Nat} :
    ∀ {qs : List Path} {s s' : Scan} {p0 : Path},
      var.scan g way near v s qs = some s' → s.1 = some p0 → s'.1 = some p0 := by
  intro qs
  induction qs with
  | nil => intro s s' p0 h hp; simp [Variant.scan] at h; subst h; exact hp
  | cons q qs ih =>
    intro s s' p0 h hp
    simp only [Variant.scan] at h
    cases hs : var.scanStep g way near v s q with
    | none => simp [hs] at h
    | some s1 =>
      simp only [hs] at h
      exact ih h ((Variant.scanStep_fst hs).1 p0 hp)

/-- Every handle an edge gave is the one the edges agree on, or came back. -/
theorem Variant.scan_each {var : Variant} {g : Graph} {way near : List Nat} {v : Nat} :
    ∀ {qs : List Path} {s s' : Scan},
      var.scan g way near v s qs = some s' →
        ∀ q ∈ qs, var.skipped g near v q = true ∨ s'.1 = some q := by
  intro qs
  induction qs with
  | nil => intro s s' h q hq; simp at hq
  | cons q0 qs ih =>
    intro s s' h q hq
    simp only [Variant.scan] at h
    cases hs : var.scanStep g way near v s q0 with
    | none => simp [hs] at h
    | some s1 =>
      simp only [hs] at h
      rcases List.mem_cons.mp hq with rfl | hq
      · cases hk : var.skipped g near v q
        · exact .inr (Variant.scan_keeps h ((Variant.scanStep_fst hs).2 hk))
        · exact .inl rfl
      · exact ih h q hq

theorem Variant.samePhi_each {var : Variant} {g : Graph} {way near : List Nat} {v : Nat}
    {qs : List Path} {P : Path} (h : var.samePhi g way near v qs = some P) :
    ∀ q ∈ qs, var.skipped g near v q = true ∨ q = P := by
  unfold Variant.samePhi at h
  cases hs : var.scan g way near v (none, none) qs with
  | none => simp [hs] at h
  | some s' =>
    obtain ⟨p, back⟩ := s'
    simp only [hs] at h
    have each := Variant.scan_each hs
    intro q hq
    rcases each q hq with hk | hk
    · exact .inl hk
    · cases p with
      | none => simp at hk
      | some p0 =>
        simp only at h hk
        simp at h hk
        exact .inr (by rw [← hk, ← h])
    
/-! ### Unrolling a run that comes back -/

/-- A run of `a` that stops at `v` and ends there, followed by a run of `v`,
is a run of `a`. -/
theorem Run.compose {g : Graph} {W : List Nat} {v a t r : Nat} {gs1 gs0 : List Nat}
    (h1 : Run g (v :: W) a t gs1) (ht : t = v) (h0 : Run g W v r gs0) :
    Run g W a r (gs0 ++ gs1) := by
  induction h1 with
  | cut _ => subst ht; simpa using h0
  | root _ => subst ht; simpa using h0
  | copy hx hn _ ih =>
    exact .copy (fun h => hx (List.mem_cons_of_mem _ h)) hn (ih ht)
  | field hx hn _ ih =>
    have := Run.field (fun h => hx (List.mem_cons_of_mem _ h)) hn (ih ht)
    simpa using this
  | var hx hn _ ih =>
    exact .var (fun h => hx (List.mem_cons_of_mem _ h)) hn (ih ht)
  | phi hx hn he _ ih =>
    exact .phi (fun h => hx (List.mem_cons_of_mem _ h)) hn he (ih ht)

/-- A run of a φ-node or a variable `v` goes around the loops through `v`
any number of times, and may select fields each time. Given what each pass
through an edge gives, `T` holds of the whole run: `step` for the last pass,
which does not come back to `v`, and `back` for a pass that comes back to
`v` before the rest of the run. -/
theorem Run.unroll {g : Graph} {W : List Nat} {v : Nat} (hv : v ∉ W)
    (hk : (∃ es, g.node v = .phi es) ∨ (∃ x, g.node v = .var x))
    (T : Nat → List Nat → Prop)
    (step : ∀ y ∈ g.succs v, ∀ {r gs}, Run g (v :: W) y r gs → r ≠ v → T r gs)
    (back : ∀ y ∈ g.succs v, ∀ {r gs1 gs0}, Run g (v :: W) y v gs1 → Run g W v r gs0 →
      T r gs0 → T r (gs0 ++ gs1))
    {r : Nat} {gs : List Nat} (h : Run g W v r gs) : T r gs := by
  have hnr : g.node v ≠ .root := by
    rcases hk with ⟨es, h⟩ | ⟨x, h⟩ <;> simp [h]
  have key : ∀ {x r gs}, Run g W x r gs →
      (Run g (v :: W) x r gs ∧ r ≠ v) ∨
      (∃ gs0 gs1, Run g (v :: W) x v gs1 ∧ Run g W v r gs0 ∧ T r gs0 ∧ gs = gs0 ++ gs1) := by
    intro x' r' gs' hrun
    induction hrun with
    | @cut x hx =>
      refine .inl ⟨.cut (List.mem_cons_of_mem _ hx), ?_⟩
      rintro rfl; exact hv hx
    | @root x hn =>
      refine .inl ⟨.root hn, ?_⟩
      rintro rfl; exact hnr hn
    | @copy x y r gs hx hn hsub ih =>
      have hxv : x ≠ v := by rintro rfl; rcases hk with ⟨_, h⟩ | ⟨_, h⟩ <;> simp [h] at hn
      have hx' : x ∉ v :: W := by simp [hx, hxv]
      rcases ih with ⟨h1, h2⟩ | ⟨gs0, gs1, h1, h0, hT, rfl⟩
      · exact .inl ⟨.copy hx' hn h1, h2⟩
      · exact .inr ⟨gs0, gs1, .copy hx' hn h1, h0, hT, rfl⟩
    | @field x y i r gs hx hn hsub ih =>
      have hxv : x ≠ v := by rintro rfl; rcases hk with ⟨_, h⟩ | ⟨_, h⟩ <;> simp [h] at hn
      have hx' : x ∉ v :: W := by simp [hx, hxv]
      rcases ih with ⟨h1, h2⟩ | ⟨gs0, gs1, h1, h0, hT, rfl⟩
      · exact .inl ⟨.field hx' hn h1, h2⟩
      · exact .inr ⟨gs0, gs1 ++ [i], .field hx' hn h1, h0, hT, by simp⟩
    | @var x y r gs hx hn hsub ih =>
      have hy : y ∈ g.succs x := by simp [Graph.succs, hn, Node.ops]
      by_cases hxv : x = v
      · subst hxv
        have hrun : Run g W x r gs := .var hx hn hsub
        rcases ih with ⟨h1, h2⟩ | ⟨gs0, gs1, h1, h0, hT, rfl⟩
        · exact .inr ⟨gs, [], .cut List.mem_cons_self, hrun, step y hy h1 h2, by simp⟩
        · exact .inr ⟨gs0 ++ gs1, [], .cut List.mem_cons_self, hrun, back y hy h1 h0 hT, by simp⟩
      · have hx' : x ∉ v :: W := by simp [hx, hxv]
        rcases ih with ⟨h1, h2⟩ | ⟨gs0, gs1, h1, h0, hT, rfl⟩
        · exact .inl ⟨.var hx' hn h1, h2⟩
        · exact .inr ⟨gs0, gs1, .var hx' hn h1, h0, hT, rfl⟩
    | @phi x e r es gs hx hn he hsub ih =>
      have hy : e ∈ g.succs x := by simp [Graph.succs, hn, Node.ops, he]
      by_cases hxv : x = v
      · subst hxv
        have hrun : Run g W x r gs := .phi hx hn he hsub
        rcases ih with ⟨h1, h2⟩ | ⟨gs0, gs1, h1, h0, hT, rfl⟩
        · exact .inr ⟨gs, [], .cut List.mem_cons_self, hrun, step e hy h1 h2, by simp⟩
        · exact .inr ⟨gs0 ++ gs1, [], .cut List.mem_cons_self, hrun, back e hy h1 h0 hT, by simp⟩
      · have hx' : x ∉ v :: W := by simp [hx, hxv]
        rcases ih with ⟨h1, h2⟩ | ⟨gs0, gs1, h1, h0, hT, rfl⟩
        · exact .inl ⟨.phi hx' hn he h1, h2⟩
        · exact .inr ⟨gs0, gs1, .phi hx' hn he h1, h0, hT, rfl⟩
  rcases key h with ⟨h1, h2⟩ | ⟨gs0, gs1, h1, _, hT, rfl⟩
  · exact absurd (Run.of_mem h1 List.mem_cons_self hnr).1 h2
  · rw [(Run.of_mem h1 List.mem_cons_self hnr).2]
    simpa using hT

/-- What `of_sound` says of `ofF` for the way `W`: a run is a run of the
answer, or ends at a value of `near` with no field. -/
def Sound (g : Graph) (W N : List Nat) (P : Path) (r : Nat) (gs : List Nat) : Prop :=
  Res g W P r gs ∨ (r ∈ N ∧ gs = [])

/-- One pass through an edge of `v` whose answer `q` came back to a value of
`near`, or is the answer `P` of `v`, gives what `Run.unroll` asks. -/
theorem Sound.edge {g : Graph} {W N : List Nat} {v y : Nat} {q P : Path}
    (hW : WayOK g (v :: W)) (hN : ∀ x ∈ N, x ∈ W)
    (hq : (q.fields = [] ∧ q.base ∈ v :: N) ∨ q = P)
    (hy : ∀ {r gs}, Run g (v :: W) y r gs → Sound g (v :: W) (v :: N) q r gs) :
    (∀ {r gs}, Run g (v :: W) y r gs → r ≠ v → Sound g W N P r gs) ∧
    (∀ {r gs1 gs0}, Run g (v :: W) y v gs1 → Run g W v r gs0 →
      Sound g W N P r gs0 → Sound g W N P r (gs0 ++ gs1)) := by
  have hnr : ∀ x ∈ v :: W, g.node x ≠ .root := by
    intro x hx
    rcases hW x hx with ⟨es, h⟩ | ⟨z, h⟩ <;> simp [h]
  have hNW : ∀ x ∈ v :: N, x ∈ v :: W := by
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (hN x hx)
  -- an edge that came back ends where its answer is, with no field
  have came : q.fields = [] → q.base ∈ v :: N → ∀ {r gs}, Res g (v :: W) q r gs →
      r = q.base ∧ gs = [] := by
    intro hf hb r gs ⟨gs', h, he⟩
    have := Run.of_mem h (hNW _ hb) (hnr _ (hNW _ hb))
    exact ⟨this.1, by rw [he, this.2, hf]; rfl⟩
  refine ⟨fun {r gs} h hr => ?_, fun {r gs1 gs0} h1 h0 hT => ?_⟩
  · rcases hy h with hres | ⟨hm, rfl⟩
    · rcases hq with ⟨hf, hb⟩ | rfl
      · obtain ⟨rfl, rfl⟩ := came hf hb hres
        exact .inr ⟨(List.mem_cons.mp hb).resolve_left hr, rfl⟩
      · obtain ⟨gs', h', he⟩ := hres
        exact .inl ⟨gs', Run.mono h' hr, he⟩
    · exact .inr ⟨(List.mem_cons.mp hm).resolve_left hr, rfl⟩
  · rcases hy h1 with hres | ⟨_, rfl⟩
    · rcases hq with ⟨hf, hb⟩ | rfl
      · obtain ⟨_, rfl⟩ := came hf hb hres
        simpa using hT
      · obtain ⟨g1, h', he⟩ := hres
        exact .inl ⟨gs0 ++ g1, Run.compose h' rfl h0, by simp [he]⟩
    · simpa using hT

/-- `of` is sound: a run of `v` that stops at the way `W` is a run of the
root the answer names, followed by the fields it names, or ends at a value
of `near` with no field. It holds on every graph, with fields selected
inside loops too. -/
theorem Graph.ofF_sound {g : Graph} :
    ∀ (f : Nat) (W N : List Nat) (v : Nat), WayOK g W → (∀ x ∈ N, x ∈ W) →
      ∀ {r : Nat} {gs : List Nat}, Run g W v r gs → Sound g W N (g.ofF .real f W N v) r gs := by
  intro f
  induction f with
  | zero => intro W N v _ _ r gs h; exact .inl (by simpa [Graph.ofF] using Res.self h)
  | succ f ih =>
    intro W N v hW hN r gs h
    simp only [Graph.ofF]
    cases hn : g.node v with
    | root => exact .inl (Res.self h)
    | copy x =>
      cases h with
      | cut hv => rcases hW _ hv with ⟨_, h⟩ | ⟨_, h⟩ <;> simp [hn] at h
      | root hn' => simp [hn] at hn'
      | copy hv hn' h' =>
        simp [hn] at hn'; subst hn'
        exact ih W N _ hW hN h'
      | field _ hn' => simp [hn] at hn'
      | var _ hn' => simp [hn] at hn'
      | phi _ hn' => simp [hn] at hn'
    | field x i =>
      cases h with
      | cut hv => rcases hW _ hv with ⟨_, h⟩ | ⟨_, h⟩ <;> simp [hn] at h
      | root hn' => simp [hn] at hn'
      | copy _ hn' => simp [hn] at hn'
      | @field _ x' _ _ gs0 hv hn' h' =>
        simp [hn] at hn'; obtain ⟨rfl, rfl⟩ := hn'
        simp only [Variant.across, reduceCtorEq, ↓reduceIte]
        rcases ih W [] x hW (by simp) h' with ⟨gs', hr, he⟩ | ⟨hr, _⟩
        · exact .inl ⟨gs', hr, by simp [Path.with, he]⟩
        · simp at hr
      | var _ hn' => simp [hn] at hn'
      | phi _ hn' => simp [hn] at hn'
    | var x =>
      by_cases hv : v ∈ W
      · simp only [hv, ↓reduceIte]; exact .inl (Res.self h)
      · simp only [hv, ↓reduceIte]
        have hW' := hW.cons (.inr ⟨x, hn⟩)
        have hN' : ∀ y ∈ v :: N, y ∈ v :: W := by
          intro y hy
          rcases List.mem_cons.mp hy with rfl | hy
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (hN y hy)
        have e := Sound.edge (y := x) hW' hN (Or.inr rfl)
          (fun h => ih (v :: W) (v :: N) x hW' hN' h)
        refine Run.unroll hv (.inr ⟨x, hn⟩) _ (fun y hy => ?_) (fun y hy => ?_) h
        · simp [Graph.succs, hn, Node.ops] at hy; subst hy; exact e.1
        · simp [Graph.succs, hn, Node.ops] at hy; subst hy; exact e.2
    | phi es =>
      by_cases hv : v ∈ W
      · simp only [hv, ↓reduceIte]; exact .inl (Res.self h)
      · simp only [hv, ↓reduceIte]
        cases hs : (Variant.real).samePhi g (v :: W) (v :: N) v
            (es.map (g.ofF .real f (v :: W) (v :: N))) with
        | none => exact .inl (by simpa using Res.self h)
        | some P =>
          simp only [Option.getD_some]
          have hW' := hW.cons (.inl ⟨es, hn⟩)
          have hN' : ∀ y ∈ v :: N, y ∈ v :: W := by
            intro y hy
            rcases List.mem_cons.mp hy with rfl | hy
            · exact List.mem_cons_self
            · exact List.mem_cons_of_mem _ (hN y hy)
          have e : ∀ y ∈ g.succs v, _ := fun y hy => by
            simp [Graph.succs, hn, Node.ops] at hy
            have hq : ((g.ofF .real f (v :: W) (v :: N) y).fields = [] ∧
                (g.ofF .real f (v :: W) (v :: N) y).base ∈ v :: N) ∨
                g.ofF .real f (v :: W) (v :: N) y = P := by
              rcases Variant.samePhi_each hs _ (List.mem_map_of_mem hy) with hk | hk
              · simp only [Variant.skipped, Bool.and_eq_true, decide_eq_true_eq,
                  List.isEmpty_iff] at hk
                exact .inl ⟨hk.1.2, hk.2⟩
              · exact .inr hk
            exact Sound.edge (y := y) hW' hN hq (fun h => ih (v :: W) (v :: N) y hW' hN' h)
          exact Run.unroll hv (.inl ⟨es, hn⟩) _ (fun y hy => (e y hy).1)
            (fun y hy => (e y hy).2) h

/-- `of_sound`: on every graph, a run of the program is a run of the root
`of` names, followed by the fields it names. -/
theorem Graph.of_sound {g : Graph} {v r : Nat} {gs : List Nat}
    (h : Run g [] v r gs) : Res g [] (g.of v) r gs := by
  rcases Graph.ofF_sound g.fuel [] [] v (by simp [WayOK]) (by simp) h with h' | ⟨h', _⟩
  · exact h'
  · simp at h'

/-- A handle whose root is a value `of` gives as itself is what every run
gives. -/
theorem Graph.handle_sound {g : Graph} {v : Nat}
    (hroot : g.node (g.of v).base = .root) {r : Nat} {gs : List Nat}
    (h : Run g [] v r gs) : r = (g.of v).base ∧ gs = (g.of v).fields := by
  obtain ⟨gs', h', rfl⟩ := Graph.of_sound h
  cases h' with
  | cut hv => simp at hv
  | root => simp
  | copy _ hn => simp [hroot] at hn
  | field _ hn => simp [hroot] at hn
  | var _ hn => simp [hroot] at hn
  | phi _ hn => simp [hroot] at hn

end Txbypass.Handle
