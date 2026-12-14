import Txbypass.Handle.Rule
import Txbypass.Handle.Wf

/-!
# `Of` is sound

A handle means every run gives that root: `Graph.of_sound`. The statement is
for the answer of `of` for any way `W`, since the answer for a φ-node is
read from the answers for its edges with the φ-node on the way. A run that
reaches a φ-node of the way is the run of an outer φ-node, whose answer the
outer φ-node is checking, so it may end there (`r ∈ W`). With `W = []` it
cannot, and `of_sound` follows.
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

theorem Variant.scanStep_fst {var : Variant} {g : Graph} {way : List Nat} {v : Nat}
    {s s1 : Scan} {q : Path} (h : var.scanStep g way v s q = some s1) :
    (∀ p0, s.1 = some p0 → s1.1 = some p0) ∧ (var.skipped g way v q = false → s1.1 = some q) := by
  obtain ⟨p, back⟩ := s
  unfold Variant.scanStep at h
  by_cases hk : var.skipped g way v q = true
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

theorem Variant.scan_keeps {var : Variant} {g : Graph} {way : List Nat} {v : Nat} :
    ∀ {qs : List Path} {s s' : Scan} {p0 : Path},
      var.scan g way v s qs = some s' → s.1 = some p0 → s'.1 = some p0 := by
  intro qs
  induction qs with
  | nil => intro s s' p0 h hp; simp [Variant.scan] at h; subst h; exact hp
  | cons q qs ih =>
    intro s s' p0 h hp
    simp only [Variant.scan] at h
    cases hs : var.scanStep g way v s q with
    | none => simp [hs] at h
    | some s1 =>
      simp only [hs] at h
      exact ih h ((Variant.scanStep_fst hs).1 p0 hp)

/-- Every handle an edge gave is the one the edges agree on, or came back. -/
theorem Variant.scan_each {var : Variant} {g : Graph} {way : List Nat} {v : Nat} :
    ∀ {qs : List Path} {s s' : Scan},
      var.scan g way v s qs = some s' →
        ∀ q ∈ qs, var.skipped g way v q = true ∨ s'.1 = some q := by
  intro qs
  induction qs with
  | nil => intro s s' h q hq; simp at hq
  | cons q0 qs ih =>
    intro s s' h q hq
    simp only [Variant.scan] at h
    cases hs : var.scanStep g way v s q0 with
    | none => simp [hs] at h
    | some s1 =>
      simp only [hs] at h
      rcases List.mem_cons.mp hq with rfl | hq
      · cases hk : var.skipped g way v q
        · exact .inr (Variant.scan_keeps h ((Variant.scanStep_fst hs).2 hk))
        · exact .inl rfl
      · exact ih h q hq

theorem Variant.samePhi_each {var : Variant} {g : Graph} {way : List Nat} {v : Nat}
    {qs : List Path} {P : Path} (h : var.samePhi g way v qs = some P) :
    ∀ q ∈ qs, var.skipped g way v q = true ∨ q = P := by
  unfold Variant.samePhi at h
  cases hs : var.scan g way v (none, none) qs with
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
    
/-- `of` is sound: every run of `v` that does not stop at a value of the way
is a run of the root the answer names, followed by the fields it names. -/
theorem Graph.ofF_sound {g : Graph} (hf : g.fieldFree = true) :
    ∀ (f : Nat) (W : List Nat) (v : Nat), WayOK g W → ∀ {r : Nat} {gs : List Nat},
      Run g W v r gs → Res g W (g.ofF .real f W v) r gs ∨ r ∈ W := by
  intro f
  induction f with
  | zero => intro W v _ r gs h; exact .inl (by simpa [Graph.ofF] using Res.self h)
  | succ f ih =>
    intro W v hW r gs h
    simp only [Graph.ofF]
    cases hn : g.node v with
    | root => exact .inl (Res.self h)
    | copy x =>
      cases h with
      | cut hv => rcases hW _ hv with ⟨_, h⟩ | ⟨_, h⟩ <;> simp [hn] at h
      | root hn' => simp [hn] at hn'
      | copy hv hn' h' =>
        simp [hn] at hn'; subst hn'
        exact ih W _ hW h'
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
        rcases ih W x hW h' with ⟨gs', hr, he⟩ | hr
        · exact .inl ⟨gs', hr, by simp [Path.with, he]⟩
        · exact .inr hr
      | var _ hn' => simp [hn] at hn'
      | phi _ hn' => simp [hn] at hn'
    | var x =>
      by_cases hv : v ∈ W
      · simp only [hv, ↓reduceIte]; exact .inl (Res.self h)
      · simp only [hv, ↓reduceIte]
        obtain ⟨y, hy, h1, h2⟩ := Run.collapse hf hv (.inr ⟨x, hn⟩) h
        simp [Graph.succs, hn, Node.ops] at hy; subst hy
        have hW' := hW.cons (.inr ⟨y, hn⟩)
        rcases ih (v :: W) y hW' h1 with ⟨gs', hr, he⟩ | hr
        · exact .inl ⟨gs', Run.mono hr h2, he⟩
        · rcases List.mem_cons.mp hr with rfl | hr
          · exact absurd rfl h2
          · exact .inr hr
    | phi es =>
      by_cases hv : v ∈ W
      · simp only [hv, ↓reduceIte]; exact .inl (Res.self h)
      · simp only [hv, ↓reduceIte]
        cases hs : (Variant.real).samePhi g (v :: W) v (es.map (g.ofF .real f (v :: W))) with
        | none => exact .inl (by simpa using Res.self h)
        | some P =>
          simp only [Option.getD_some]
          obtain ⟨e, he, h1, h2⟩ := Run.collapse hf hv (.inl ⟨es, hn⟩) h
          simp [Graph.succs, hn, Node.ops] at he
          have hW' := hW.cons (.inl ⟨es, hn⟩)
          rcases ih (v :: W) e hW' h1 with hr | hr
          · rcases Variant.samePhi_each hs _ (List.mem_map_of_mem he) with hk | hk
            · -- the edge came back: its answer is a value of the way
              obtain ⟨gs', hr', _⟩ := hr
              simp only [Variant.skipped, Bool.and_eq_true, decide_eq_true_eq] at hk
              obtain ⟨⟨hphi, _⟩, hmem⟩ := hk
              have hnr : g.node (g.ofF .real f (v :: W) e).base ≠ .root := by
                intro hb
                simp [Graph.isPhi, hb] at hphi
              have := Run.of_mem hr' hmem hnr
              rw [this.1]
              exact .inr ((List.mem_cons.mp hmem).resolve_left (this.1 ▸ h2))
            · rw [← hk] at *
              obtain ⟨gs', hr', he'⟩ := hr
              exact .inl ⟨gs', Run.mono hr' h2, he'⟩
          · rcases List.mem_cons.mp hr with rfl | hr
            · exact absurd rfl h2
            · exact .inr hr

/-- `of_sound`: a run of the program is a run of the root `of` names,
followed by the fields it names. -/
theorem Graph.of_sound {g : Graph} (hf : g.fieldFree = true) {v r : Nat} {gs : List Nat}
    (h : Run g [] v r gs) : Res g [] (g.of v) r gs := by
  rcases Graph.ofF_sound hf g.fuel [] v (by simp [WayOK]) h with h' | h'
  · exact h'
  · simp at h'

/-- A handle whose root is a value `of` gives as itself is what every run
gives. -/
theorem Graph.handle_sound {g : Graph} (hf : g.fieldFree = true) {v : Nat}
    (hroot : g.node (g.of v).base = .root) {r : Nat} {gs : List Nat}
    (h : Run g [] v r gs) : r = (g.of v).base ∧ gs = (g.of v).fields := by
  obtain ⟨gs', h', rfl⟩ := Graph.of_sound hf h
  cases h' with
  | cut hv => simp at hv
  | root => simp
  | copy _ hn => simp [hroot] at hn
  | field _ hn => simp [hroot] at hn
  | var _ hn => simp [hroot] at hn
  | phi _ hn => simp [hroot] at hn

end Txbypass.Handle
