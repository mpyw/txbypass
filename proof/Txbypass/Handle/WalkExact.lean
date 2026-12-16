import Txbypass.Handle.WalkPoint

/-!
# The walk gives the rule, including the identity of a mixed join

Every finite route through a value passes a last common point. A walk
started with an empty way has no ancestor left to return instead of
that point. This holds for all three policies, including the walk that
reads every edge afresh, which is the rule by `Graph.walk_none`.
-/
namespace Txbypass.Handle

variable {g : Graph} {v : Nat}

theorem Graph.walk_target (hex : g.exact = true) (hv : v < g.n)
    (mv : Memo) (mode : mv = .real ∨ mv = .ownOnly ∨ mv = .none)
    {p : Path} (hp : Pass g v p) (hr : Rigid g p.base) :
    g.walkWith mv v = p := by
  have hi : Inv g [] [] v := by simp [Inv, WayOK]
  have hm : Valid g Mem.empty := ⟨by simp [Mem.empty], by simp [Mem.empty]⟩
  have post := (Graph.walk_point_gen hex mv mode (g.measureOf [] v + 1)).1
    [] [] v (Nat.lt_succ_self _) Mem.empty hi hv hm
  have point := (post.result 0 (Nat.le_refl _) (by simp [Above])).2
  exact (point.solve p ⟨hp, hr, by simp [depth]⟩).resolve_right (by simp)

theorem Graph.walkWith_eq (hex : g.exact = true) (mv : Memo)
    (mode : mv = .real ∨ mv = .ownOnly) (v : Nat) :
    g.walkWith mv v = g.of v := by
  obtain ⟨hb, _, _, hl⟩ := Graph.exact_parts hex
  rw [← Graph.walk_none hb]
  by_cases hv : v < g.n
  · obtain ⟨p, hp, hr⟩ := rigid_exists hl hv
    exact (Graph.walk_target hex hv mv (mode.imp_right Or.inl) hp hr).trans
      (Graph.walk_target hex hv .none (.inr (.inr rfl)) hp hr).symm
  · have hn : g.node v = .root := Classical.byContradiction fun h => hv (Graph.node_lt h)
    have ans (m : Memo) : g.walkWith m v = here v := by
      unfold Graph.walkWith Graph.walkOf
      split <;> first | rfl | rename_i h; rw [hn] at h; contradiction
    exact (ans mv).trans (ans .none).symm

theorem Graph.walk_own (hex : g.exact = true) (v : Nat) :
    g.walkWith .ownOnly v = g.of v :=
  Graph.walkWith_eq hex _ (.inr rfl) v

theorem Graph.walk_eq (hex : g.exact = true) (v : Nat) : g.walk v = g.of v :=
  Graph.walkWith_eq hex _ (.inl rfl) v

end Txbypass.Handle
