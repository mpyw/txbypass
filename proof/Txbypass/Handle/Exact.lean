import Txbypass.Handle.Spec

/-!
# `Graph.ofF_spec`

The proof of completeness, by induction on the fuel, with the way growing as the
walk enters a φ-node or a variable. The fuel it asks for is
`(n - |W|) * (n + 1) + v + 1`, which `Graph.fuel` covers.
-/

namespace Txbypass.Handle

theorem Graph.ofF_spec {g : Graph} (hb : g.before = true) (hr : g.inRange = true)
    (hf : g.fieldFree = true) (hvf : g.varFree = true) (hl : g.live = true) :
    ∀ (f : Nat) (W N : List Nat) (v : Nat), Inv g W N v → v < g.n →
      (g.n - W.length) * (g.n + 1) + v + 1 ≤ f → Spec g f W N v := by
  intro f
  induction f with
  | zero => intro W N v _ _ h; omega
  | succ f ih =>
    intro W N v hI hvn hbd
    by_cases hvW : v ∈ W
    · -- the value is on the way: a φ-node, since a variable is not met again
      have hk := hI.1 v hvW
      have hphi : ∃ es, g.node v = .phi es := by
        rcases hk with hk | ⟨x, hx⟩
        · exact hk
        · obtain ⟨y, hy, hry⟩ := hI.2.2.2.1 v hvW
          exact absurd ⟨y, hy, hry⟩ (Graph.varFree_spec hvf hx)
      obtain ⟨es, hn⟩ := hphi
      have hnr : g.node v ≠ .root := by simp [hn]
      have hout : g.ofF .real (f + 1) W N v = ⟨v, []⟩ := by simp [Graph.ofF, hn, hvW]
      refine ⟨?_, ?_⟩
      · rintro x _ ⟨r, gs, hr', h⟩
        exact absurd (Run.of_mem h hvW hnr).1 (fun e => hr' (e ▸ hvW))
      · intro _ _
        have hvN : v ∈ N := Classical.byContradiction fun hvN =>
          hI.2.2.2.2.2 v hvW hvN (.refl v)
        refine ⟨v, hvN, Graph.isPhi_iff.mpr ⟨es, hn⟩, hout, .cut hvW, ?_⟩
        intro q' gs' h
        rw [(Run.of_mem h hvW hnr).1]
        exact Nat.le_refl _
    · cases hn : g.node v with
      | root =>
        have hout : g.ofF .real (f + 1) W N v = ⟨v, []⟩ := by simp [Graph.ofF, hn]
        refine ⟨?_, ?_⟩
        · intro x hx _
          have := hx v [] hvW (.root hn)
          rw [hout]; cases x; simp_all
        · intro hno _
          exact absurd ⟨v, [], hvW, .root hn⟩ hno
      | copy x =>
        have hxv := Graph.before_copy hb hn
        have hsucc : x ∈ g.succs v := by simp [Graph.succs, hn, Node.ops]
        have := ih W N x (hI.step hsucc) (by omega) (by omega)
        have hout : g.ofF .real (f + 1) W N v = g.ofF .real f W N x := by simp [Graph.ofF, hn]
        unfold Spec at this ⊢
        rw [hout]
        simp only [Run.copy_iff hn hvW]
        exact this
      | field x i =>
        have hxv := Graph.before_field hb hn
        have hsucc : x ∈ g.succs v := by simp [Graph.succs, hn, Node.ops]
        have ihx := ih W [] x (hI.across hf hn) (by omega) (by omega)
        have hout : g.ofF .real (f + 1) W N v = (g.ofF .real f W [] x).with i := by
          simp [Graph.ofF, hn, Variant.across]
        unfold Spec
        rw [hout]
        refine ⟨?_, ?_⟩
        · rintro x0 hx0 ⟨r1, gs1, hr1, h1⟩
          obtain ⟨gs01, h01, rfl⟩ := (Run.field_iff hn hvW).mp h1
          have e1 := hx0 r1 (gs01 ++ [i]) hr1 h1
          have := ihx.1 ⟨r1, gs01⟩ (by
            intro r gs hr h
            have e2 := hx0 r (gs ++ [i]) hr ((Run.field_iff hn hvW).mpr ⟨gs, h, rfl⟩)
            refine ⟨e2.1.trans e1.1.symm, ?_⟩
            have := e2.2.trans e1.2.symm
            exact List.append_cancel_right this) ⟨r1, gs01, hr1, h01⟩
          rw [this]
          cases x0
          simp_all [Path.with]
        · rintro hno ⟨r, gs, h⟩
          exfalso
          obtain ⟨gs0, h0, rfl⟩ := (Run.field_iff hn hvW).mp h
          have hrW : r ∈ W := by
            by_cases hrW : r ∈ W
            · exact hrW
            · exact absurd ⟨r, _, hrW, h⟩ hno
          obtain ⟨y, hy, hry⟩ := hI.2.2.2.1 r hrW
          have := Run.nil_of_reach hf h (Reach.head hy hry)
          simp at this
      | var x =>
        have hsucc : x ∈ g.succs v := by simp [Graph.succs, hn, Node.ops]
        have hxn : x < g.n := Graph.inRange_succ hr hvn hsucc
        have hlen := hI.length_lt hvW hvn
        have hI' := hI.push hsucc (.inr ⟨x, hn⟩) hvW hvn
        have ihx := ih (v :: W) (v :: N) x hI' hxn (by
          show (g.n - (W.length + 1)) * (g.n + 1) + x + 1 ≤ f
          exact bound_push hlen hxn hbd)
        have hout : g.ofF .real (f + 1) W N v = g.ofF .real f (v :: W) (v :: N) x := by
          simp [Graph.ofF, hn, hvW]
        have hnv : ∀ gs, ¬ Run g (v :: W) x v gs := fun gs h =>
          Graph.varFree_spec hvf hn ⟨x, hsucc, h.reach⟩
        have hnotW' : ∀ {r gs}, Run g (v :: W) x r gs → r ∉ W → r ∉ v :: W := by
          intro r gs h hr hm
          rcases List.mem_cons.mp hm with rfl | hm
          · exact hnv _ h
          · exact hr hm
        unfold Spec at ihx ⊢
        rw [hout]
        simp only [Run.var_iff hf hvf hn hvW]
        refine ⟨?_, ?_⟩
        · rintro x0 hx0 ⟨r, gs, hr, h⟩
          exact ihx.1 x0
            (fun r' gs' hr' h' => hx0 r' gs' (fun hm => hr' (List.mem_cons_of_mem _ hm)) h')
            ⟨r, gs, hnotW' h hr, h⟩
        · rintro hno ⟨r, gs, h⟩
          obtain ⟨q, hqW', hphi, hof, hrun, hmax⟩ := ihx.2
            (by
              rintro ⟨r', gs', hr', h'⟩
              exact hno ⟨r', gs', fun hm => hr' (List.mem_cons_of_mem _ hm), h'⟩)
            ⟨r, gs, h⟩
          have hqv : q ≠ v := by rintro rfl; exact hnv _ hrun
          have hqW : q ∈ N := (List.mem_cons.mp hqW').resolve_left hqv
          refine ⟨q, hqW, hphi, hof, hrun, ?_⟩
          intro q' gs' h'
          have hq'v : q' ≠ v := by rintro rfl; exact hnv _ h'
          have := hmax q' gs' h'
          rw [List.idxOf_cons_ne' hq'v, List.idxOf_cons_ne' hqv] at this
          omega
      | phi es =>
        have hlen := hI.length_lt hvW hvn
        have hk : (∃ es', g.node v = .phi es') ∨ (∃ x, g.node v = .var x) := .inl ⟨es, hn⟩
        have edge : ∀ e ∈ es, Spec g f (v :: W) (v :: N) e ∧ (∃ r gs, Run g (v :: W) e r gs) := by
          intro e he
          have hsucc : e ∈ g.succs v := by simp [Graph.succs, hn, Node.ops, he]
          have hen := Graph.inRange_succ hr hvn hsucc
          refine ⟨ih (v :: W) (v :: N) e (hI.push hsucc hk hvW hvn) hen (by
            show (g.n - (W.length + 1)) * (g.n + 1) + e + 1 ≤ f
            exact bound_push hlen hen hbd), ?_⟩
          obtain ⟨r, gs, h⟩ := Graph.live_run hl hen
          obtain ⟨r', gs', h'⟩ := Run.stop (v :: W) h
          exact ⟨r', gs', h'⟩
        have iff : ∀ {r gs}, Run g W v r gs ↔ ∃ e ∈ es, Run g (v :: W) e r gs ∧ r ≠ v :=
          fun {_ _} => Run.phi_iff hf hn hvW
        have hout : g.ofF .real (f + 1) W N v =
            ((Variant.real).samePhi g (v :: W) (v :: N) v
              (es.map (g.ofF .real f (v :: W) (v :: N)))).getD ⟨v, []⟩ := by
          simp [Graph.ofF, hn, hvW]
        have hnotv : ∀ {e r gs}, e ∈ es → Run g (v :: W) e r gs → r ∉ v :: W → r ≠ v ∧ r ∉ W :=
          fun _ _ hr => ⟨fun e => hr (e ▸ List.mem_cons_self),
            fun hm => hr (List.mem_cons_of_mem _ hm)⟩
        unfold Spec
        rw [hout]
        refine ⟨?_, ?_⟩
        · rintro x0 hx0 ⟨r0, gs0, hr0, h0⟩
          obtain ⟨e0, he0, h0', hne0⟩ := iff.mp h0
          have hx0b := hx0 r0 gs0 hr0 h0
          have hr0root : g.node r0 = .root := by
            rcases h0.end_kind with h | h
            · exact absurd h hr0
            · exact h
          have hskx : (Variant.real).skipped g (v :: N) v x0 = false := by
            have : g.isPhi x0.base = false := by simp [Graph.isPhi, ← hx0b.1, hr0root]
            simp [Variant.skipped, this]
          have hC : ∀ e ∈ es, (∃ r gs, r ∉ v :: W ∧ Run g (v :: W) e r gs) →
              g.ofF .real f (v :: W) (v :: N) e = x0 := by
            intro e he hCe
            apply (edge e he).1.1 x0 _ hCe
            intro r gs hr h
            have := hnotv he h hr
            exact hx0 r gs this.2 (iff.mpr ⟨e, he, h, this.1⟩)
          have hall : ∀ q ∈ es.map (g.ofF .real f (v :: W) (v :: N)),
              (Variant.real).skipped g (v :: N) v q = true ∨ q = x0 := by
            intro q hq
            obtain ⟨e, he, rfl⟩ := List.mem_map.mp hq
            by_cases hCe : ∃ r gs, r ∉ v :: W ∧ Run g (v :: W) e r gs
            · exact .inr (hC e he hCe)
            · obtain ⟨q', hq'W, hq'phi, hq'eq, _⟩ := (edge e he).1.2 hCe (edge e he).2
              rw [hq'eq]
              simp [Variant.skipped, hq'phi, hq'W]
          have hmem : x0 ∈ es.map (g.ofF .real f (v :: W) (v :: N)) :=
            List.mem_map.mpr ⟨e0, he0, hC e0 he0 ⟨r0, gs0, fun hm => by
              rcases List.mem_cons.mp hm with rfl | hm
              · exact hne0 rfl
              · exact hr0 hm, h0'⟩⟩
          obtain ⟨⟨p, back⟩, hscan, hs'⟩ :=
            Variant.scan_uniform (way := v :: W) hskx _ (none, none) (Or.inl rfl) hall
          have hp : p = some x0 := hs' (Or.inl hmem)
          subst hp
          simp [Variant.samePhi, hscan]
        · rintro hno ⟨r1, gs1, h1⟩
          have hnoe : ∀ e ∈ es, ¬ ∃ r gs, r ∉ v :: W ∧ Run g (v :: W) e r gs := by
            rintro e he ⟨r, gs, hr, h⟩
            have := hnotv he h hr
            exact hno ⟨r, gs, this.2, iff.mpr ⟨e, he, h, this.1⟩⟩
          have hedge : ∀ e ∈ es, ∃ q ∈ v :: N, g.isPhi q = true ∧
              g.ofF .real f (v :: W) (v :: N) e = ⟨q, []⟩ ∧ Run g (v :: W) e q [] ∧
              ∀ q' gs', Run g (v :: W) e q' gs' → (v :: W).idxOf q' ≤ (v :: W).idxOf q :=
            fun e he => (edge e he).1.2 (hnoe e he) (edge e he).2
          have hall : ∀ q ∈ es.map (g.ofF .real f (v :: W) (v :: N)),
              (Variant.real).skipped g (v :: N) v q = true := by
            intro q hq
            obtain ⟨e, he, rfl⟩ := List.mem_map.mp hq
            obtain ⟨q', hq'W, hq'phi, hq'eq, _⟩ := hedge e he
            rw [hq'eq]
            simp [Variant.skipped, hq'phi, hq'W]
          obtain ⟨⟨p, back⟩, hscan, hfst, hall2, _, hsrc⟩ :=
            Variant.scan_back (var := .real) (g := g) (way := v :: W) (near := v :: N) (v := v)
              (es.map (g.ofF .real f (v :: W) (v :: N))) (none, none) hall
          have hp : p = none := hfst
          subst hp
          -- the run of v ends at a value of the way
          obtain ⟨e1, he1, h1', hne1⟩ := iff.mp h1
          have hr1W : r1 ∈ W := by
            by_cases hrW : r1 ∈ W
            · exact hrW
            · exact absurd ⟨r1, _, hrW, h1⟩ hno
          obtain ⟨q1, hq1W', hq1phi, hq1eq, _, hq1max⟩ := hedge e1 he1
          have hidx1 := hq1max r1 gs1 h1'
          rw [List.idxOf_cons_ne' hne1] at hidx1
          obtain ⟨b, hb, hle1⟩ := hall2 (g.ofF .real f (v :: W) (v :: N) e1) (List.mem_map_of_mem he1)
          rw [hq1eq] at hle1
          simp only at hb hle1
          obtain ⟨eb, heb, hbeq⟩ : ∃ eb ∈ es, g.ofF .real f (v :: W) (v :: N) eb = b := by
            rcases hsrc b hb with h | h
            · exact List.mem_map.mp h
            · simp at h
          obtain ⟨qb, hqbW', hqbphi, hqbeq, hqbrun, _⟩ := hedge eb heb
          rw [hbeq] at hqbeq
          subst hqbeq
          have hqbv : qb ≠ v := by
            rintro rfl
            simp at hle1
            omega
          have hqbW : qb ∈ N := (List.mem_cons.mp hqbW').resolve_left hqbv
          have hres : ((Variant.real).samePhi g (v :: W) (v :: N) v
              (es.map (g.ofF .real f (v :: W) (v :: N)))).getD ⟨v, []⟩ = ⟨qb, []⟩ := by
            simp [Variant.samePhi, hscan, hb, hqbv]
          refine ⟨qb, hqbW, hqbphi, hres, iff.mpr ⟨eb, heb, hqbrun, hqbv⟩, ?_⟩
          intro q' gs' h'
          obtain ⟨e', he', h'', hne'⟩ := iff.mp h'
          obtain ⟨q2, _, _, hq2eq, _, hq2max⟩ := hedge e' he'
          have hm := hq2max q' gs' h''
          obtain ⟨b', hb', hle'⟩ := hall2 (g.ofF .real f (v :: W) (v :: N) e') (List.mem_map_of_mem he')
          rw [hq2eq] at hle'
          simp only at hb' hle'
          rw [hb] at hb'
          simp at hb'
          subst hb'
          simp only at hle'
          rw [List.idxOf_cons_ne' hne', List.idxOf_cons_ne' hqbv] at *
          omega

end Txbypass.Handle
