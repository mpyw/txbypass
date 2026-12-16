import Txbypass.Closer.MayHold

/-!
# What `mayHold` finds

`mayHold_two_begins`: a φ-node with edges from two begins may hold the
transaction of either (#112). `mayHold_field_of_two_begins`: so may a field
of it, as pop's `tx.TX` (#252).

`mayHold_complete`: `seen` loses nothing. Go shares `seen` across the edges of
a φ-node, so an edge may stop at a φ-node that another edge read already.
Still, `mayHold` answers yes for every value whose handle is stored where the
transaction is and that it can read on to: from a value whose handle is a
φ-node, with fields or not, to that φ-node's edges (`Reads`). It is stated for
transactions whose handles have no field, as the result of a begin: then the
fields an edge is read with do not change the answer, and `seen` need not
keep them.
-/

namespace Txbypass.Closer

open Txbypass.Handle

theorem isPhi_lt {g : Graph} {v : Nat} {es : List Nat} (h : g.node v = .phi es) : v < g.n := by
  rcases Nat.lt_or_ge v g.n with h' | h'
  · exact h'
  · simp [Graph.node, List.getD_eq_getElem?_getD, List.getElem?_eq_none h'] at h

theorem fuel_succ (g : Graph) : ∃ f, g.fuel = f + 1 := ⟨_, rfl⟩

theorem of_root {g : Graph} {v : Nat} (h : g.node v = .root) : g.of v = ⟨v, []⟩ := by
  obtain ⟨f, hf⟩ := fuel_succ g
  simp [Graph.of, hf, Graph.ofF, h]

theorem ofF_root {g : Graph} {f : Nat} {W N : List Nat} {v : Nat} (h : g.node v = .root) :
    g.ofF .real (f + 1) W N v = ⟨v, []⟩ := by
  simp [Graph.ofF, h]

theorem foldl_keep {g : Graph} {var : HoldVariant} {txs : List Path} {f : Nat} {fs : List Nat} :
    ∀ (es : List Nat) (acc : Bool × List Nat), acc.1 = true →
      es.foldl (fun acc e => if acc.1 then acc else mayHoldF g var txs f acc.2 fs e) acc = acc := by
  intro es
  induction es with
  | nil => intro acc _; rfl
  | cons e es ih => intro acc h; simp only [List.foldl_cons, h, ↓reduceIte]; exact ih acc h

theorem foldl_hit {g : Graph} {var : HoldVariant} {txs : List Path} {f : Nat} {fs : List Nat}
    {e : Nat} (he : ∀ S, (mayHoldF g var txs f S fs e).1 = true) :
    ∀ (es : List Nat) (acc : Bool × List Nat), e ∈ es →
      (es.foldl (fun acc e => if acc.1 then acc else mayHoldF g var txs f acc.2 fs e) acc).1 = true := by
  intro es
  induction es with
  | nil => intro acc h; simp at h
  | cons e' es ih =>
    intro acc h
    simp only [List.foldl_cons]
    rcases List.mem_cons.mp h with rfl | h
    · by_cases ha : acc.1 = true
      · simp only [ha, ↓reduceIte]; rw [foldl_keep es acc ha]; exact ha
      · simp only [ha, Bool.false_eq_true, ↓reduceIte]
        rw [foldl_keep es _ (he acc.2)]; exact he acc.2
    · exact ih _ h

/-! ### `seen` loses nothing -/

/-- With a transaction whose handle has no field, the fields after a handle
do not change whether it is stored where the transaction is. -/
theorem any_stored_fields {txs : List Path} (htf : ∀ t ∈ txs, t.fields = []) (b : Nat)
    (X Y : List Nat) : txs.any (stored ⟨b, X⟩) = txs.any (stored ⟨b, Y⟩) := by
  induction txs with
  | nil => rfl
  | cons t ts ih =>
    have ht : t.fields = [] := htf t (by simp)
    simp only [List.any_cons]
    rw [ih (fun t' h' => htf t' (by simp [h']))]
    simp [stored, ht]

/-- `mayHold` reads on from `v` to `e`: the handle of `v` is a φ-node, with
fields or not, and `e` is one of its edges. -/
def Next (g : Graph) (v e : Nat) : Prop :=
  ∃ es, g.node (g.of v).base = .phi es ∧ e ∈ es

/-- The values `mayHold` can read on to from `v`. -/
inductive Reads (g : Graph) : Nat → Nat → Prop where
  | refl (v : Nat) : Reads g v v
  | step {v e w : Nat} : Next g v e → Reads g e w → Reads g v w

/-- `x` holds none of `txs`, and when its handle is a φ-node, that φ-node is
in `S`. -/
def Done (g : Graph) (txs : List Path) (S : List Nat) (x : Nat) : Prop :=
  txs.any (stored (g.of x)) = false ∧
    ∀ es, g.node (g.of x).base = .phi es → (g.of x).base ∈ S

/-- Each φ-node of `S` that `A` does not hold has every edge `Done`. -/
def Closed (g : Graph) (txs : List Path) (S A : List Nat) : Prop :=
  ∀ P ∈ S, P ∉ A → ∀ es, g.node P = .phi es → ∀ e ∈ es, Done g txs S e

/-- `seen` as Go keeps it: φ-nodes, each once. -/
def Phis (g : Graph) (S : List Nat) : Prop := S.Nodup ∧ ∀ P ∈ S, ∃ es, g.node P = .phi es

theorem Phis.length_le {g : Graph} {S : List Nat} (h : Phis g S) : S.length ≤ g.n := by
  have := List.Nodup.length_le_of_subset h.1 (l₂ := List.range g.n) (fun x hx => by
    obtain ⟨es, he⟩ := h.2 x hx
    exact List.mem_range.mpr (isPhi_lt he))
  simpa using this

theorem Done.mono {g : Graph} {txs : List Path} {S S' : List Nat} (hs : S ⊆ S') {x : Nat}
    (h : Done g txs S x) : Done g txs S' x :=
  ⟨h.1, fun es hn => hs (h.2 es hn)⟩

/-- A read that answers no leaves the value `Done`, and every φ-node it added
to `seen` closed. -/
theorem mayHoldF_false {g : Graph} {txs : List Path} (htf : ∀ t ∈ txs, t.fields = []) :
    ∀ (f : Nat) (S fs : List Nat) (v : Nat) (S' : List Nat),
      mayHoldF g .real txs f S fs v = (false, S') → Phis g S → g.n + 1 ≤ f + S.length →
      S ⊆ S' ∧ Phis g S' ∧ Done g txs S' v ∧ Closed g txs S' S := by
  intro f
  induction f with
  | zero => intro S fs v S' _ hp hf; have := hp.length_le; omega
  | succ f ih =>
    intro S fs v S' h hp hf
    rw [mayHoldF] at h
    by_cases hit : txs.any (stored ⟨(g.of v).base, (g.of v).fields ++ fs⟩) = true
    · simp [hit] at h
    · have hit0 : txs.any (stored ⟨(g.of v).base, (g.of v).fields ++ fs⟩) = false := by
        simpa using hit
      have hit' : txs.any (stored (g.of v)) = false := by
        rw [← hit0, any_stored_fields htf]
      simp only [hit0, Bool.false_eq_true, ↓reduceIte, reduceCtorEq] at h
      have vacuous : Closed g txs S S := fun P hP hn => absurd hP hn
      cases hn : g.node (g.of v).base with
      | phi es =>
        simp only [hn, decide_false, Bool.false_and, Bool.false_or] at h
        by_cases hbS : (g.of v).base ∈ S
        · simp only [hbS, decide_true, ↓reduceIte, Prod.mk.injEq] at h
          obtain ⟨-, rfl⟩ := h
          exact ⟨fun _ h => h, hp, ⟨hit', fun _ _ => hbS⟩, vacuous⟩
        · simp only [hbS, decide_false, Bool.false_eq_true, ↓reduceIte] at h
          -- the edges, one after another, as the loop over them
          have edges : ∀ (es' : List Nat) (A : List Nat) (R : Bool × List Nat),
              es'.foldl (fun acc e => if acc.1 then acc else
                  mayHoldF g .real txs f acc.2 ((g.of v).fields ++ fs) e)
                (false, A) = R → R.1 = false → Phis g A → g.n + 1 ≤ f + A.length →
              A ⊆ R.2 ∧ Phis g R.2 ∧ (∀ e ∈ es', Done g txs R.2 e) ∧ Closed g txs R.2 A := by
            intro es'
            induction es' with
            | nil =>
              intro A R hR _ hA _
              subst hR
              exact ⟨fun _ h => h, hA, by simp, fun P hP hn => absurd hP hn⟩
            | cons e es' ihe =>
              intro A R hR hR1 hA hfA
              simp only [List.foldl_cons, Bool.false_eq_true, ↓reduceIte] at hR
              cases hr : mayHoldF g .real txs f A ((g.of v).fields ++ fs) e with
              | mk b A1 =>
                rw [hr] at hR
                cases b with
                | true =>
                  rw [foldl_keep es' _ rfl] at hR
                  subst hR; simp at hR1
                | false =>
                  obtain ⟨hs1, hp1, hd1, hc1⟩ := ih A _ e A1 hr hA hfA
                  have hl : A.length ≤ A1.length := List.Nodup.length_le_of_subset hA.1 hs1
                  obtain ⟨hs2, hp2, hd2, hc2⟩ := ihe A1 R hR hR1 hp1 (by omega)
                  refine ⟨fun x hx => hs2 (hs1 hx), hp2, fun x hx => ?_, fun P hP hnA => ?_⟩
                  · rcases List.mem_cons.mp hx with rfl | hx
                    · exact Done.mono hs2 hd1
                    · exact hd2 x hx
                  · by_cases h1 : P ∈ A1
                    · intro es'' hn'' e' he'
                      exact Done.mono hs2 (hc1 P h1 hnA es'' hn'' e' he')
                    · exact hc2 P hP h1
          have hpA : Phis g ((g.of v).base :: S) :=
            ⟨List.nodup_cons.mpr ⟨hbS, hp.1⟩, fun P hP => by
              rcases List.mem_cons.mp hP with rfl | hP
              · exact ⟨es, hn⟩
              · exact hp.2 P hP⟩
          obtain ⟨hs, hp', hd, hcl⟩ := edges es _ _ h rfl hpA (by simp; omega)
          refine ⟨fun x hx => hs (List.mem_cons_of_mem _ hx), hp', ⟨hit', fun _ _ =>
            hs (List.mem_cons_self)⟩, fun P hP hnS => ?_⟩
          by_cases hb : P = (g.of v).base
          · subst hb
            intro es' hn' e he
            rw [hn] at hn'
            injection hn' with hn'
            subst hn'
            exact hd e he
          · exact hcl P hP (by simp [hb, hnS])
      | root =>
        simp only [hn, Prod.mk.injEq] at h
        obtain ⟨-, rfl⟩ := h
        exact ⟨fun _ h => h, hp, ⟨hit', fun es' h' => by simp [hn] at h'⟩, vacuous⟩
      | copy _ =>
        simp only [hn, Prod.mk.injEq] at h
        obtain ⟨-, rfl⟩ := h
        exact ⟨fun _ h => h, hp, ⟨hit', fun es' h' => by simp [hn] at h'⟩, vacuous⟩
      | field _ _ =>
        simp only [hn, Prod.mk.injEq] at h
        obtain ⟨-, rfl⟩ := h
        exact ⟨fun _ h => h, hp, ⟨hit', fun es' h' => by simp [hn] at h'⟩, vacuous⟩
      | var _ =>
        simp only [hn, Prod.mk.injEq] at h
        obtain ⟨-, rfl⟩ := h
        exact ⟨fun _ h => h, hp, ⟨hit', fun es' h' => by simp [hn] at h'⟩, vacuous⟩

/-- `seen` loses nothing: `mayHold` answers yes for `v` when it can read on
from `v` to a value whose handle is stored where a transaction is, for
transactions whose handles have no field. With `mayHold_sound`, its answer is
exactly that, and that is a run of `v`. -/
theorem mayHold_complete {g : Graph} {txs : List Path} (htf : ∀ t ∈ txs, t.fields = [])
    {v w : Nat} (hr : Reads g v w) (hw : txs.any (stored (g.of w)) = true) :
    mayHold g .real txs v = true := by
  unfold mayHold
  cases h : mayHoldF g .real txs (g.n + 1) [] [] v with
  | mk b T =>
    cases b with
    | true => rfl
    | false =>
      exfalso
      obtain ⟨-, -, hd, hcl⟩ :=
        mayHoldF_false htf _ [] [] v T h ⟨List.nodup_nil, by simp⟩ (by simp)
      have all : ∀ a x, Reads g a x → Done g txs T a → Done g txs T x := by
        intro a x hx
        induction hx with
        | refl => exact id
        | step hn _ ih =>
          intro ha
          obtain ⟨es, hph, he⟩ := hn
          exact ih (hcl _ (ha.2 es hph) (by simp) es hph _ he)
      have := (all v w hr hd).1
      rw [hw] at this
      simp at this

/-! ### A φ-node of two begins, and a field of it -/

/-- `of` gives a φ-node with edges from two begins as itself: the edges
differ. -/
theorem ofF_two_begins {g : Graph} {v b1 b2 : Nat} {es : List Nat}
    (hv : g.node v = .phi es) (h1 : b1 ∈ es) (h2 : b2 ∈ es) (hne : b1 ≠ b2)
    (hr1 : g.node b1 = .root) (hr2 : g.node b2 = .root) (f : Nat) :
    g.ofF .real (f + 2) [] [] v = ⟨v, []⟩ := by
  have e : g.ofF .real (f + 2) [] [] v =
      (Variant.real.samePhi g [v] [v] v (es.map (g.ofF .real (f + 1) [v] [v]))).getD ⟨v, []⟩ := by
    rw [Graph.ofF]; simp only [hv, List.not_mem_nil, ↓reduceIte]
  rw [e]
  cases hs : Variant.real.samePhi g [v] [v] v (es.map (g.ofF .real (f + 1) [v] [v])) with
  | none => simp
  | some P =>
    exfalso
    unfold Variant.samePhi at hs
    cases hsc : Variant.real.scan g [v] [v] v (none, none) (es.map (g.ofF .real (f + 1) [v] [v])) with
    | none => simp [hsc] at hs
    | some s' =>
      have each := Variant.scan_each hsc
      have k1 := each _ (List.mem_map_of_mem h1)
      have k2 := each _ (List.mem_map_of_mem h2)
      rw [ofF_root hr1] at k1
      rw [ofF_root hr2] at k2
      simp [Variant.skipped, Graph.isPhiOrVar, hr1, hr2] at k1 k2
      rw [k1] at k2
      simp at k2
      exact hne k2

/-- A φ-node with edges from two begins may hold either transaction: a
commit on `tx` after `tx, err = db.Begin()` in a loop ends the transaction of
the first begin (#112). -/
theorem mayHold_two_begins {g : Graph} {v b1 b2 t : Nat} {es : List Nat}
    (hv : g.node v = .phi es) (h1 : b1 ∈ es) (h2 : b2 ∈ es) (hne : b1 ≠ b2)
    (hr1 : g.node b1 = .root) (hr2 : g.node b2 = .root) (ht : t = b1 ∨ t = b2) :
    mayHold g .real [⟨t, []⟩] v = true := by
  have hof : g.of v = ⟨v, []⟩ := by
    obtain ⟨f, hf⟩ : ∃ f, g.fuel = f + 2 := ⟨g.n * (g.n + 1) + g.n - 1, by
      have := isPhi_lt hv; simp [Graph.fuel]; omega⟩
    rw [Graph.of, hf, ofF_two_begins hv h1 h2 hne hr1 hr2]
  have htr : g.node t = .root := by rcases ht with rfl | rfl <;> assumption
  refine mayHold_complete (by simp) (w := t) (.step ⟨es, by rw [hof]; exact hv, ?_⟩ (.refl t)) ?_
  · rcases ht with rfl | rfl <;> assumption
  · simp [of_root htr, stored]

/-- A field of a φ-node with edges from two begins may hold either
transaction: a commit on pop's `tx.TX` after `tx, err = c.NewTransaction()`
in a loop ends the transaction of the first begin (#252). -/
theorem mayHold_field_of_two_begins {g : Graph} {w v i b1 b2 t : Nat} {es : List Nat}
    (hw : g.node w = .field v i)
    (hv : g.node v = .phi es) (h1 : b1 ∈ es) (h2 : b2 ∈ es) (hne : b1 ≠ b2)
    (hr1 : g.node b1 = .root) (hr2 : g.node b2 = .root) (ht : t = b1 ∨ t = b2) :
    mayHold g .real [⟨t, []⟩] w = true := by
  have hof : g.of w = ⟨v, [i]⟩ := by
    obtain ⟨f, hf⟩ : ∃ f, g.fuel = f + 3 := ⟨g.n * (g.n + 1) + g.n - 2, by
      have := isPhi_lt hv; simp [Graph.fuel]
      rcases Nat.lt_or_ge g.n 2 with h | h
      · have : g.n = 1 := by omega
        rw [this]
      · have : g.n ≤ g.n * (g.n + 1) := Nat.le_mul_of_pos_right _ (by omega)
        omega⟩
    rw [Graph.of, hf, Graph.ofF]
    simp only [hw, Variant.across, ite_self, ofF_two_begins hv h1 h2 hne hr1 hr2, Path.with, List.nil_append]
  have htr : g.node t = .root := by rcases ht with rfl | rfl <;> assumption
  refine mayHold_complete (by simp) (w := t) (.step ⟨es, by rw [hof]; exact hv, ?_⟩ (.refl t)) ?_
  · rcases ht with rfl | rfl <;> assumption
  · simp [of_root htr, stored]

end Txbypass.Closer
