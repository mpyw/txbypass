import Txbypass.Handle.Cache

/-! # The walk preserves the cache and finds a common point -/
namespace Txbypass.Handle

variable {g : Graph} {v e k : Nat} {W N es : List Nat} {p : Path} {s s' : Scan}

theorem ReadEdges.more {r : Option Scan} (h : ReadEdges g W N k v es s' r)
    (hs : Variant.real.scanStep g W N v s p = some s') (hp : Point g W k e p) :
    ReadEdges g W N k v (e :: es) s r := by
  obtain ⟨qs, scan, one, all⟩ := h
  refine ⟨p :: qs, by simp [Variant.scan, hs, scan], ?_, ?_⟩
  · intro q hq
    rcases List.mem_cons.mp hq with rfl | hq
    · exact ⟨_, List.mem_cons_self, hp⟩
    obtain ⟨x, hx, h⟩ := one _ hq
    exact ⟨_, List.mem_cons_of_mem _ hx, h⟩
  · intro ok x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ⟨_, List.mem_cons_self, hp⟩
    obtain ⟨q, hq, h⟩ := all ok _ hx
    exact ⟨_, List.mem_cons_of_mem _ hq, h⟩

theorem ReadEdges.stop (hs : Variant.real.scanStep g W N v s p = none)
    (hp : Point g W k e p) : ReadEdges g W N k v (e :: es) s none := by
  refine ⟨[p], by simp [Variant.scan, hs], ?_, by simp⟩
  intro q hq
  simp at hq
  subst q
  exact ⟨_, List.mem_cons_self, hp⟩

/-- The mutual induction follows the two recursive calls in Walk.
The edge case carries the cutoff back through the scan, so an earlier
answer need not be valid with a higher cutoff than the final lowlink
permits. The phi case saves only what that bound justifies. -/
theorem Graph.walk_point_gen (hex : g.exact = true) (mv : Memo)
    (mode : mv = .real ∨ mv = .ownOnly ∨ mv = .none) :
    ∀ n,
      (∀ W N v h m, Inv g W N v → v < g.n → Valid g m →
        let r := g.walkOf mv n W N v h m
        Post g W m r.2 (fun k => Point g W k v r.1)) ∧
      (∀ W N v es h s m, (∀ e ∈ es, Inv g W N e ∧ e < g.n) → Valid g m →
        let r := g.walkEdges mv n W N v es h s m
        Post g W m r.2 (fun k => ReadEdges g W N k v es s r.1)) := by
  obtain ⟨hb, hr, hf, hl⟩ := g.exact_parts hex
  have noKeep : mv ≠ .keepLeaning := by rcases mode with rfl | rfl | rfl <;> decide
  have noOld : mv ≠ .cachedNoLow := by rcases mode with rfl | rfl | rfl <;> decide
  have noDepth : mv ≠ .depthOnly := by rcases mode with rfl | rfl | rfl <;> decide
  intro n
  induction n with
  | zero => exact ⟨fun _ _ _ h => absurd h (Nat.not_lt_zero _),
      fun _ _ _ _ h => absurd h (Nat.not_lt_zero _)⟩
  | succ n ih =>
    obtain ⟨ofIH, edgesIH⟩ := ih
    constructor
    · intro W N v h m hi hv hm
      unfold Graph.walkOf
      split
      · rename_i hn
        refine ⟨hm, fun k _ ha => ⟨ha, ?_⟩⟩
        have off : v ∉ W := by
          intro hw
          rcases hi.1 _ hw with ⟨_, he⟩ | ⟨_, he⟩ <;> simp [hn] at he
        refine ⟨⟨_, .root hn, by simp [here]⟩, fun hw => absurd hw off,
          fun _ h => .inl h.head, fun t ht => .inl ?_⟩
        exact (List.mem_singleton.mp (ht.pass _ (.root hn))).symm
      · rename_i x hn
        have lt := Graph.before_copy hb hn
        have he : g.succs v = [x] := by simp [Graph.succs, hn, Node.ops]
        simp only [lt, ↓reduceDIte]
        have hh := ofIH W N x (g.measure_read lt hv h) m (hi.step (by simp [he])) (by omega) hm
        refine ⟨hh.valid, fun k hk ha => ?_⟩
        obtain ⟨a, b⟩ := hh.result k hk ha
        exact ⟨a, by simpa [Graph.label, hn, Path.extend] using b.read he hf hl hr hv⟩
      · rename_i x i hn
        have lt := Graph.before_field hb hn
        have he : g.succs v = [x] := by simp [Graph.succs, hn, Node.ops]
        simp only [lt, ↓reduceDIte]
        have hh := ofIH W [] x (g.measure_read lt hv h) {m with holds := Span.any}
          (hi.across hf hn) (by omega) ⟨hm.own, hm.lean⟩
        refine ⟨⟨hh.valid.own, hh.valid.lean⟩, fun k hk ha => ?_⟩
        obtain ⟨a, b⟩ := hh.result k hk ha
        exact ⟨a, by simpa [Graph.label, hn, Path.extend, Path.with] using b.read he hf hl hr hv⟩
      · rename_i x hn
        split
        · rename_i hw; exact Post.hit hm hw hl hv
        rename_i off
        have he : g.succs v = [x] := by simp [Graph.succs, hn, Node.ops]
        have hx : x ∈ g.succs v := by simp [he]
        have hh := ofIH (v :: W) (v :: N) x (g.measure_push off hv h x).1
          {m with low := none, holds := Span.any} (hi.push hx (.inr ⟨_, hn⟩) off hv)
          (Graph.inRange_succ hr hv hx) ⟨hm.own, hm.lean⟩
        refine ⟨⟨hh.valid.own, hh.valid.lean⟩, fun k hk ha => ?_⟩
        obtain ⟨a, b⟩ := above_leave (m := m) (r := (g.walkOf mv n (v :: W) (v :: N) x
          (g.measure_push off hv h x).1 {m with low := none, holds := Span.any}).2) ha hk
        have hp := (hh.result k (by simp; omega) b).2
        refine ⟨a, (Point.join hf hl hr hv (by simp [hn]) (by simp [Graph.label, hn])
          ⟨_, hx, hp⟩ ?_).2⟩
        intro e hmem
        simp [he] at hmem
        subst e
        exact ⟨_, hp, .inl rfl⟩
      · rename_i es hn
        split
        · rename_i p hcache
          split at hcache
          · contradiction
          simp only [ne_eq, noOld, not_false_eq_true, true_and]
          exact Post.cached hm hcache
        split
        · rename_i hw; exact Post.hit hm hw hl hv
        rename_i off
        split
        · rename_i l hlean
          simp only [noDepth, decide_false] at hlean
          split at hlean
          · contradiction
          split at hlean
          · rename_i bad; rcases mode with rfl | rfl | rfl <;> contradiction
          exact Post.leaned hm hlean
        have bound : g.measureEdges (v :: W) es < n := by
          simpa [hn, Node.ops] using (g.measure_push off hv h 0).2
        let m0 := {m with low := none, holds := Span.any}
        let r := g.walkEdges mv n (v :: W) (v :: N) v es bound (none, none) m0
        have hh := edgesIH (v :: W) (v :: N) v es bound (none, none) m0 (by
          intro e he
          have hx : e ∈ g.succs v := by simp [Graph.succs, hn, Node.ops, he]
          exact ⟨hi.push hx (.inl ⟨_, hn⟩) off hv, Graph.inRange_succ hr hv hx⟩) ⟨hm.own, hm.lean⟩
        have save := Post.save (W := W) (m := m) (v := v) (r := r.2)
          (p := (finish v r.1).getD (here v)) hh.valid (by
            intro k hk ha
            exact Point.phi hf hl hr hv off hi hn (hh.result k (by simp; omega) ha).2)
        simp only [noKeep, or_false]
        dsimp only at save
        split at save <;> rename_i own <;> simp only [r, m0, here] at own save <;>
          simpa only [own, Bool.false_eq_true, ↓reduceIte] using save
    · intro W N v es h s m he hm
      cases es with
      | nil =>
        simp only [Graph.walkEdges]
        exact ⟨hm, fun _ _ ha => ⟨ha, ⟨[], by simp [Variant.scan]⟩⟩⟩
      | cons e es =>
        have hi := he e List.mem_cons_self
        let r := g.walkOf mv n W N e (g.measure_edge h).1 m
        have hh := ofIH W N e (g.measure_edge h).1 m hi.1 hi.2 hm
        let m' := if g.isPhiOrVar r.1.base ∧ r.1.fields = [] ∧ r.1.base ∈ W then
            {r.2 with holds := r.2.holds.note (depth W r.1.base) (W.length - N.length)}
          else r.2
        have vm : Valid g m' := by
          unfold m'
          split <;> exact ⟨hh.valid.own, hh.valid.lean⟩
        have low : m'.low = r.2.low := by unfold m';split <;> rfl
        unfold Graph.walkEdges
        dsimp only
        cases step : Variant.real.scanStep g W N v s (g.walkOf mv n W N e (g.measure_edge h).1 m).1 with
        | none =>
          refine ⟨vm, fun k hk ha => ?_⟩
          change Above m'.low k at ha
          rw [low] at ha
          obtain ⟨a, b⟩ := hh.result _ hk ha
          exact ⟨a, ReadEdges.stop step b⟩
        | some s' =>
          have tail := edgesIH W N v es (g.measure_edge h).2 s' m'
            (fun x hx => he x (List.mem_cons_of_mem _ hx)) vm
          refine ⟨tail.valid, fun k hk ha => ?_⟩
          obtain ⟨a, b⟩ := tail.result _ hk ha
          rw [low] at a
          obtain ⟨c, d⟩ := hh.result _ hk a
          exact ⟨c, b.more step d⟩

end Txbypass.Handle
