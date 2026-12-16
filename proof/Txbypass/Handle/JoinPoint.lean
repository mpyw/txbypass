import Txbypass.Handle.LiftPoint
import Txbypass.Handle.WalkRule

namespace Txbypass.Handle

variable {g : Graph} {v e k : Nat} {p : Path} {W N : List Nat}

/-- A variable has one operand. A successful phi scan picks one
operand’s answer. All other answers agree with it or return to an
ancestor at least as deep. The last exit from v rules out a scan
that returns only to v. -/
theorem Point.join (hf : g.fieldFree = true) (hl : g.live = true)
    (hr : g.inRange = true) (hv : v < g.n)
    (hn : g.node v ≠ .root) (lab : g.label v = [])
    (one : ∃ e ∈ g.succs v, Point g (v :: W) k e p)
    (all : ∀ e ∈ g.succs v, ∃ q, Point g (v :: W) k e q ∧
      (q = p ∨ (q.base ∈ v :: W ∧ depth (v :: W) p.base ≤ depth (v :: W) q.base))) :
    p.base ≠ v ∧ Point g W k v p := by
  obtain ⟨e, he, hp⟩ := one
  have exit : ∀ xs, Route g v xs →
      (p ∈ xs ∧ p.base ≠ v) ∨ ∃ a ∈ xs, k < depth W a.base ∧
        depth (v :: W) p.base ≤ depth W a.base := by
    intro xs hx
    obtain ⟨x, hx, ys, hy, no, hm⟩ := hx.exit hf hn
    simp only [lab, Path.extend, List.append_nil] at hm
    obtain ⟨q, hq, hsel⟩ := all _ hx
    have lift : ∀ a ∈ ys, k < depth (v :: W) a.base →
        depth (v :: W) p.base ≤ depth (v :: W) a.base →
        ∃ b ∈ xs, k < depth W b.base ∧ depth (v :: W) p.base ≤ depth W b.base := by
      intro a ha h1 h2
      rw [depth_push (no a ha)] at h1 h2
      exact ⟨a, hm a ha, h1, h2⟩
    rcases hsel with rfl | ⟨hw, hd⟩
    · rcases hq.cover _ hy with h | ⟨a, ha, hk, hd⟩
      · exact .inl ⟨hm _ h, no _ h⟩
      · exact .inr (lift _ ha hk hd)
    · obtain ⟨a, ha, hk, hq'⟩ := hq.back hw hy
      exact .inr (lift _ ha hk (Nat.le_trans hd hq'))
  have ne : p.base ≠ v := by
    intro eq
    obtain ⟨xs, hx⟩ := Route.exists hl hv
    rcases exit xs hx with h | ⟨a, _, _, d⟩
    · exact h.2 eq
    rw [eq, depth_top] at d
    have := depth_le W a.base
    omega
  have hs := hp.reached he
  simp only [lab, Path.extend, List.append_nil] at hs
  refine ⟨ne, point_make hf hs ?_ ?_ ?_⟩
  · intro hw
    have := hp.active (List.mem_cons_of_mem _ hw)
    rwa [depth_push ne] at this
  · intro xs hx
    rcases exit xs hx with h | ⟨a, ha, hk, hd⟩
    · exact .inl h.1
    · rw [depth_push ne] at hd
      exact .inr ⟨a, ha, hk, hd⟩
  · intro t ht hne
    exact (hp.solve _ (ht.down hne he hl hr hv lab)).imp_right
      (fun h => (List.mem_cons.mp h).resolve_left ne)

/-- The scan may stop early. Each answer it read came from an edge,
and if the scan succeeded every edge contributed an answer. -/
def ReadEdges (g : Graph) (W N : List Nat) (k v : Nat) (es : List Nat) (s : Scan)
    (r : Option Scan) : Prop :=
  ∃ qs, Variant.real.scan g W N v s qs = r ∧
    (∀ q ∈ qs, ∃ e ∈ es, Point g W k e q) ∧
    (r ≠ none → ∀ e ∈ es, ∃ q ∈ qs, Point g W k e q)

theorem Point.phi (hf : g.fieldFree = true) (hl : g.live = true)
    (hr : g.inRange = true) (hv : v < g.n) (out : v ∉ W) (hi : Inv g W N v)
    {es : List Nat} (hn : g.node v = .phi es) {r : Option Scan}
    (read : ReadEdges g (v :: W) (v :: N) k v es (none, none) r) :
    Point g W k v ((finish v r).getD (here v)) := by
  have ops : g.succs v = es := by simp [Graph.succs, hn, Node.ops]
  have lab : g.label v = [] := by simp [Graph.label, hn]
  have nr : g.node v ≠ .root := by simp [hn]
  obtain ⟨qs, hs, one, all⟩ := read
  have skip : ∀ q ∈ qs, Variant.real.skipped g (v :: N) v q = true ↔ q.base ∈ v :: W := by
    intro q hq
    obtain ⟨e, he, hp⟩ := one q hq
    exact hp.skip hf (hi.push (ops ▸ he : e ∈ g.succs v) (.inl ⟨_, hn⟩) out hv) _
  have choose : ∀ p ∈ qs, r ≠ none →
      (∀ q ∈ qs, q = p ∨ (q.base ∈ v :: W ∧ depth (v :: W) p.base ≤ depth (v :: W) q.base)) →
      p.base ≠ v ∧ Point g W k v p := by
    intro p hp ok agree
    apply Point.join hf hl hr hv nr lab
    · rw [ops]; exact one p hp
    · rw [ops]
      intro e he
      obtain ⟨q, hq, h⟩ := all ok _ he
      exact ⟨q, h, agree q hq⟩
  by_cases has : ∃ q ∈ qs, q.base ∉ v :: W
  · obtain ⟨p, hp, off⟩ := has
    have sk : Variant.real.skipped g (v :: N) v p = false :=
      Bool.eq_false_iff.mpr (mt (skip p hp).mp off)
    cases r with
    | none =>
      change Point g W k v (here v)
      obtain ⟨xs, hx⟩ := Route.exists hl hv
      refine point_make hf ⟨_, hx, hx.head⟩ (fun hw => absurd hw out)
        (fun _ h => .inl h.head) ?_
      intro t ht ne
      have agree : ∀ q ∈ qs, q = t ∨ q.base ∈ v :: W := by
        intro q hq
        obtain ⟨e, he, h⟩ := one _ hq
        exact h.solve _ (ht.down ne (by rwa [ops]) hl hr hv lab)
      have eq := (agree p hp).resolve_right off
      subst t
      obtain ⟨s, hs', _⟩ := Variant.scan_uniform (way := v :: W) sk qs (none, none) (.inl rfl)
        (fun q hq => ((agree q hq).imp_right (skip q hq).mpr).symm)
      rw [hs] at hs'; contradiction
    | some s =>
      have eq := (Variant.scan_each hs _ hp).resolve_left (by simp [sk])
      have h := choose p hp (by simp) (by
        intro q hq
        rcases Variant.scan_each hs q hq with h | h
        · exact .inr ⟨(skip q hq).mp h, by rw [depth_out off]; omega⟩
        · exact .inl (Option.some.inj (h.symm.trans eq)))
      obtain ⟨a, b⟩ := s
      change a = some p at eq
      subst a
      exact h.2
  · have back : ∀ q ∈ qs, Variant.real.skipped g (v :: N) v q = true :=
      fun q hq => (skip q hq).mpr (Classical.byContradiction fun h => has ⟨q, hq, h⟩)
    obtain ⟨⟨a, b⟩, hscan, ha, hmax, _, hmem⟩ := Variant.scan_back (way := v :: W) qs (none, none) back
    rw [hs] at hscan
    clear hs
    subst r
    change a = none at ha
    subst a
    obtain ⟨xs, hx⟩ := Route.exists hl hv
    obtain ⟨e, he, _⟩ := hx.exit hf nr
    rw [ops] at he
    obtain ⟨q, hq, _⟩ := all (by simp) _ he
    obtain ⟨p, hb, _⟩ := hmax _ hq
    have hp := (hmem p hb).resolve_right (by simp)
    change b = some p at hb
    subst b
    obtain ⟨ne, h⟩ := choose p hp (by simp) (by
      intro q hq
      obtain ⟨b, eq, hle⟩ := hmax _ hq
      change some p = some b at eq
      cases eq
      exact .inr ⟨(skip q hq).mp (back q hq), Nat.sub_le_sub_left hle _⟩)
    simpa [finish, ne] using h

end Txbypass.Handle
