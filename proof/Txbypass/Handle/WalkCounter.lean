import Txbypass.Handle.Walk
import Txbypass.Handle.Counter

/-!
# The graphs where the walk's memory changes the answer

`Graph.walk` is `Of` at `main`, with its memory. On each graph here, a way of
reusing what the walk remembers gives an answer other than the rule's,
`Graph.of`, which `Graph.of_complete` and `Graph.of_sound` tie to the runs.
Each graph passes `Graph.exact`.

| Graph | Memory | What it answers |
| --- | --- | --- |
| `leanDeep` | `depthOnly`, as `main` before #241 | φ-node 1 for φ-node 5, so 1 and 5 are one handle, where the rule keeps them apart |
| `loopBack` | `keepLeaning`, as #113 | φ-node 1 is a root of its own, though every run gives `db` |
| `loopBack` | `anyWay` | the same |

On `leanDeep`, the walk at `main`, which reuses a leaning answer only on the
way it was read on, gives the rule's answer, and so does the walk that reuses
only own answers (`ownOnly`).
-/

namespace Txbypass.Handle

/-! ### An answer kept while a deeper φ-node was on the way (#241) -/

/-- Node 0 is `db`, node 2 `db.a`. Read from φ-node 5, the walk reaches
φ-node 3 through 1 and 4, with 5, 1 and 4 on the way. Both edges of 3 come
back, to 5 and to 4, so its answer is 5, kept as leaning on 5, the outermost
it met. Reached again from 5's second edge, with only 5 on the way, 3 reuses
that answer. Read again, as the rule reads it, its edge to 4 no longer comes
back, and it gives φ-node 4, which differs from 1. -/
def leanDeep : Graph := ⟨[.root, .phi [2, 4, 2], .field 0 0, .phi [5, 4], .phi [1, 0, 3], .phi [1, 3]]⟩

theorem leanDeep_exact : leanDeep.exact = true := by decide

/-- Reusing a leaning answer while the value it leans on is at its depth
makes φ-nodes 1 and 5 one handle, and the rule two. Neither is a handle: two
runs of 5 give `db` and `db.a`. The walk at `main` gives the rule's answer,
and so does the walk that reuses only own answers. -/
theorem depthOnly_off_rule :
    leanDeep.walkWith .depthOnly 5 = ⟨1, []⟩ ∧ leanDeep.walk 1 = ⟨1, []⟩ ∧
    leanDeep.walk 5 = ⟨5, []⟩ ∧
    leanDeep.of 5 = ⟨5, []⟩ ∧ leanDeep.of 1 = ⟨1, []⟩ ∧
    leanDeep.walkWith .ownOnly 5 = ⟨5, []⟩ ∧
    Run leanDeep [] 5 0 [] ∧ Run leanDeep [] 5 0 [0] := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, ?_, ?_⟩
  · have h4 : Run leanDeep [] 4 0 [] := .phi (e := 0) (by simp) rfl (by decide) (.root rfl)
    have h1 : Run leanDeep [] 1 0 [] := .phi (e := 4) (by simp) rfl (by decide) h4
    exact .phi (e := 1) (by simp) rfl (by decide) h1
  · have h2 : Run leanDeep [] 2 0 ([] ++ [0]) := .field (by simp) rfl (.root rfl)
    have h1 : Run leanDeep [] 1 0 [0] := .phi (e := 2) (by simp) rfl (by decide) h2
    exact .phi (e := 1) (by simp) rfl (by decide) h1

/-! ### Memory used wrongly -/

/-- A loop: φ-node 2 joins `db` and 3, φ-node 3 reads 2 back, and φ-node 1
joins 2 and 3. Read from 1, φ-node 3 comes back to 2, so its answer, φ-node
2, leans on 2, as in #113. -/
def loopBack : Graph := ⟨[.root, .phi [2, 3], .phi [0, 3], .phi [2]]⟩

theorem loopBack_exact : loopBack.exact = true := by decide

/-- Kept as its own, or reused once 2 is no longer on the way, the answer of
φ-node 3 makes 1 see `db` and φ-node 2, so 1 is a root of its own. Every run
of 1 gives `db`, which the walk at `main` finds. -/
theorem keepLeaning_incomplete :
    loopBack.walk 1 = ⟨0, []⟩ ∧ loopBack.walkWith .keepLeaning 1 = ⟨1, []⟩ ∧
    loopBack.walkWith .anyWay 1 = ⟨1, []⟩ ∧
    ∀ r gs, Run loopBack [] 1 r gs → r = 0 ∧ gs = [] := by
  have h : loopBack.of 1 = ⟨0, []⟩ := by decide
  refine ⟨by decide, by decide, by decide, fun r gs hr => ?_⟩
  have := Graph.handle_sound (g := loopBack) (v := 1) (by rw [h]; decide) hr
  rw [h] at this
  exact this

/-- The first edge of 5 caches 3 for 2. On the second edge 4 skips
that answer while reading 3. The third edge must read 4 afresh (#269). -/
def cachedBack : Graph := ⟨[.root, .root, .phi [3], .phi [4, 1], .phi [2, 0], .phi [2, 3, 4]]⟩

def cachedBackEntry (mv : Memo) : Option Path :=
  (cachedBack.walkOf mv (cachedBack.measureOf [] 5 + 1) [] [] 5
    (Nat.lt_succ_self _) Mem.empty).2.phis.lookup 4

theorem cachedBack_wrong :
    cachedBack.exact = true ∧ cachedBack.of 4 = ⟨4, []⟩ ∧
    cachedBackEntry .cachedNoLow = some ⟨0, []⟩ ∧
    cachedBackEntry .ownOnly = some ⟨4, []⟩ ∧ cachedBackEntry .real = some ⟨4, []⟩ := by
  decide

end Txbypass.Handle
