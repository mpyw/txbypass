import Txbypass.Handle.Walk
import Txbypass.Handle.Complete

/-!
# The walk without its memory is the rule

`Graph.walk_none`: on a graph that passes `Graph.before`, the walk that
reuses no answer gives what `Graph.of` gives. The way, the scan of the edges
and its early return, and the answer of a φ-node whose every edge comes back
are then the rule of step 2, so what the walk at `main` adds to the rule is
what it reuses.
-/

namespace Txbypass.Handle

/-- The fuel `ofF` needs for `v` on the way `W`. -/
def Graph.fuelFor (g : Graph) (W : List Nat) (v : Nat) : Nat :=
  (g.n - W.length) * (g.n + 1) + min v g.n + 1

/-- The way holds values of the graph, each once. -/
def WayIn (g : Graph) (W : List Nat) : Prop := W.Nodup ∧ ∀ q ∈ W, q < g.n

theorem WayIn.push {g : Graph} {W : List Nat} {v : Nat} (h : WayIn g W) (hv : v ∉ W)
    (hn : v < g.n) : WayIn g (v :: W) :=
  ⟨List.nodup_cons.mpr ⟨hv, h.1⟩, fun q hq => by
    rcases List.mem_cons.mp hq with rfl | hq
    · exact hn
    · exact h.2 q hq⟩

theorem WayIn.length_lt {g : Graph} {W : List Nat} {v : Nat} (h : WayIn g W) (hv : v ∉ W)
    (hn : v < g.n) : W.length < g.n := by
  have hnd := (h.push hv hn).1
  have hsub : (v :: W) ⊆ List.range g.n := by
    intro q hq
    simpa using (h.push hv hn).2 q hq
  have := hnd.length_le_of_subset hsub
  simp at this
  omega

theorem Graph.fuelFor_push {g : Graph} {W : List Nat} {v x f : Nat} (h : WayIn g W) (hv : v ∉ W)
    (hn : v < g.n) (hf : g.fuelFor W v ≤ f + 1) : g.fuelFor (v :: W) x ≤ f := by
  have hw := h.length_lt hv hn
  unfold Graph.fuelFor at *
  have : min x g.n ≤ g.n := Nat.min_le_right _ _
  have hk : g.n - W.length = (g.n - (W.length + 1)) + 1 := by omega
  simp only [List.length_cons]
  rw [hk, Nat.add_mul, Nat.one_mul] at hf
  omega

theorem Graph.fuelFor_read {g : Graph} {W : List Nat} {v x f : Nat} (hx : x < v) (hn : v < g.n)
    (hf : g.fuelFor W v ≤ f + 1) : g.fuelFor W x ≤ f := by
  unfold Graph.fuelFor at *
  have : min v g.n = v := Nat.min_eq_left (Nat.le_of_lt hn)
  have : min x g.n ≤ x := Nat.min_le_left _ _
  omega

theorem finish_eq_samePhi (g : Graph) (way near : List Nat) (v : Nat) (qs : List Path) :
    finish v (Variant.real.scan g way near v (none, none) qs) =
      Variant.real.samePhi g way near v qs := by
  unfold Variant.samePhi
  cases Variant.real.scan g way near v (none, none) qs with
  | none => rfl
  | some s =>
    obtain ⟨p, back⟩ := s
    cases p <;> cases back <;> simp [finish]

theorem Graph.walk_none_gen {g : Graph} (hb : g.before = true) :
    ∀ k,
      (∀ W N v h m f, WayIn g W → g.fuelFor W v ≤ f →
        (g.walkOf .none k W N v h m).1 = g.ofF .real f W N v) ∧
      (∀ W N v es h s m f, WayIn g W → (∀ e ∈ es, g.fuelFor W e ≤ f) →
        (g.walkEdges .none k W N v es h s m).1 =
          Variant.real.scan g W N v s (es.map (g.ofF .real f W N))) := by
  intro k
  induction k with
  | zero =>
    exact ⟨fun _ _ _ h => absurd h (Nat.not_lt_zero _),
      fun _ _ _ _ h => absurd h (Nat.not_lt_zero _)⟩
  | succ k ih =>
    obtain ⟨ihOf, ihEdges⟩ := ih
    refine ⟨?_, ?_⟩
    · intro W N v h m f hW hf
      obtain ⟨f, rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by unfold Graph.fuelFor at hf; omega⟩
      unfold Graph.walkOf
      simp only [Graph.ofF]
      split
      · rename_i hn; simp [hn]
      · rename_i x hn
        have hvn : v < g.n := g.node_lt (by simp [hn])
        have hx := g.before_copy hb hn
        simp only [hn, hx, ↓reduceDIte]
        exact ihOf _ _ _ _ _ _ hW (g.fuelFor_read hx hvn hf)
      · rename_i x i hn
        have hvn : v < g.n := g.node_lt (by simp [hn])
        have hx := g.before_field hb hn
        simp only [hn, hx, ↓reduceDIte, Variant.across, reduceCtorEq, ↓reduceIte]
        rw [ihOf _ _ _ _ _ _ hW (g.fuelFor_read hx hvn hf)]
      · rename_i x hn
        have hvn : v < g.n := g.node_lt (by simp [hn])
        simp only [hn]
        by_cases hv : v ∈ W
        · simp [hv]
        · simp only [hv, ↓reduceDIte, ↓reduceIte]
          exact ihOf _ _ _ _ _ _ (hW.push hv hvn) (g.fuelFor_push hW hv hvn hf)
      · rename_i es hn
        have hvn : v < g.n := g.node_lt (by simp [hn])
        simp only [hn]
        by_cases hv : v ∈ W
        · simp [hv]
        · simp only [hv, ↓reduceDIte, ↓reduceIte, or_true]
          have hE := fun h => ihEdges (v :: W) (v :: N) v es h (none, none) { m with low := none, holds := Span.any } f
            (hW.push hv hvn) (fun e _ => g.fuelFor_push hW hv hvn hf)
          split <;> simp only [hE, finish_eq_samePhi]
    · intro W N v es h s m f hW hf
      cases es with
      | nil => simp [Graph.walkEdges, Variant.scan]
      | cons e es =>
        unfold Graph.walkEdges
        have hOf := fun h m => ihOf W N e h m f hW (hf e List.mem_cons_self)
        simp only [List.map_cons, Variant.scan, hOf]
        cases hs : Variant.real.scanStep g W N v s (g.ofF .real f W N e) with
        | none => rfl
        | some s' =>
          exact ihEdges W N v es _ s' _ f hW (fun e' he' => hf e' (List.mem_cons_of_mem _ he'))

/-- `walk_none`: the walk that reuses no answer is the rule, for every value of
a graph that passes `Graph.before`, the hypothesis of the SSA form that a copy
or a field reads a value defined before it. -/
theorem Graph.walk_none {g : Graph} (hb : g.before = true) (v : Nat) :
    g.walkWith .none v = g.of v := by
  unfold Graph.walkWith Graph.of
  apply ((Graph.walk_none_gen hb _).1 [] [] v _ _ _ ⟨List.nodup_nil, by simp⟩)
  unfold Graph.fuelFor Graph.fuel
  have : min v g.n ≤ g.n := Nat.min_le_right _ _
  simp only [List.length_nil, Nat.sub_zero]
  omega

end Txbypass.Handle
