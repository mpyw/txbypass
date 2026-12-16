import Txbypass.Handle.Theorems

/-!
# The graphs where a rejected rule fails

Each theorem here names a graph from the history of `handle.Of`, the rule that
the history rejected, and what that rule answered. `Graph.of` answers the
handle that every run gives, which `Graph.of_sound` proves.

| Graph | Issue | The rejected rule |
| --- | --- | --- |
| `nested` | #97 | an edge comes back only when it leads to the φ-node itself |
| `twoRebinds` | #113 | a φ-node whose every edge comes back is a root of its own |
| `dag` | #85 | a φ-node read stays marked, so a second arrival is a loop |
| `fieldLoop` | #236 | an edge comes back to a φ-node on the way across a field |
| `varLoop` | #237 | only an edge back to a φ-node comes back, not one back to a variable |
-/

namespace Txbypass.Handle

/-! ### #97: a φ-node entered inside nested loops -/

/-- `q := db.Debug(); for … { for … { q = q.Where(…) } }`. Node 2 is the φ-node
of the outer loop, node 3 the φ-node of the inner loop. -/
def nested : Graph := ⟨[.root, .copy 0, .phi [1, 3], .phi [2, 4], .copy 3]⟩

theorem nested_exact : nested.exact = true := by decide

/-- Read from the inner φ-node, the rule of #97 gives the outer φ-node, a root
of its own, though every run gives `db`. -/
theorem selfOnly_incomplete :
    nested.of 3 = ⟨0, []⟩ ∧
    nested.ofF .selfOnly nested.fuel [] [] 3 = ⟨2, []⟩ ∧
    ∀ r gs, Run nested [] 3 r gs → r = 0 ∧ gs = [] := by
  have h : nested.of 3 = ⟨0, []⟩ := by decide
  refine ⟨h, by decide, fun r gs hr => ?_⟩
  have := Graph.handle_sound (g := nested) (v := 3) (by rw [h]; decide) hr
  rw [h] at this
  exact this

/-! ### #113: two conditional rebinds in one loop -/

/-- `q := db; for … { if … { q = q.Where(…) }; if … { q = q.Where(…) } }`.
Node 1 is the φ-node of the loop, node 3 and node 5 the φ-nodes of the two
`if`s. -/
def twoRebinds : Graph := ⟨[.root, .phi [0, 5], .copy 1, .phi [1, 2], .copy 3, .phi [3, 4]]⟩

theorem twoRebinds_exact : twoRebinds.exact = true := by decide

/-- The rule of #113 makes the first `if`'s φ-node a root of its own, so the
φ-node of the loop sees `db` and that root, and gives no handle. -/
theorem noBack_incomplete :
    twoRebinds.of 1 = ⟨0, []⟩ ∧
    twoRebinds.ofF .noBack twoRebinds.fuel [] [] 1 = ⟨1, []⟩ ∧
    ∀ r gs, Run twoRebinds [] 1 r gs → r = 0 ∧ gs = [] := by
  have h : twoRebinds.of 1 = ⟨0, []⟩ := by decide
  refine ⟨h, by decide, fun r gs hr => ?_⟩
  have := Graph.handle_sound (g := twoRebinds) (v := 1) (by rw [h]; decide) hr
  rw [h] at this
  exact this

/-! ### #85: a φ-node reached again through a DAG -/

/-- The rule of #85. A φ-node, once read, stays marked: `seen` is never popped.
It is read with the rule of #97. -/
def Graph.ofSeen (g : Graph) : Nat → List Nat → Nat → Path × List Nat
  | 0, seen, v => (⟨v, []⟩, seen)
  | f + 1, seen, v =>
    match g.node v with
    | .root => (⟨v, []⟩, seen)
    | .copy x => g.ofSeen f seen x
    | .field x i => ((g.ofSeen f seen x).1.with i, (g.ofSeen f seen x).2)
    | .var x => if v ∈ seen then (⟨v, []⟩, seen) else g.ofSeen f (v :: seen) x
    | .phi es =>
      if v ∈ seen then (⟨v, []⟩, seen)
      else
        let r := es.foldl (fun (acc : List Path × List Nat) e =>
          ((acc.1 ++ [(g.ofSeen f acc.2 e).1]), (g.ofSeen f acc.2 e).2)) ([], v :: seen)
        ((Variant.selfOnly.samePhi g r.2 r.2 v r.1).getD ⟨v, []⟩, r.2)

/-- `q := db.Where("1"); if … { q = q.Where("a") }; if … { q = q.Where("b") }`.
Node 3 is the φ-node of the first `if`, node 5 that of the second. -/
def dag : Graph := ⟨[.root, .copy 0, .copy 1, .phi [1, 2], .copy 3, .phi [3, 4]]⟩

theorem dag_exact : dag.exact = true := by decide

/-- The first `if`'s φ-node, met a second time through `q.Where("b")`, is taken
for a loop. The second `if`'s φ-node is then a root of its own. -/
theorem seen_incomplete :
    dag.of 5 = ⟨0, []⟩ ∧
    (dag.ofSeen dag.fuel [] 5).1 = ⟨5, []⟩ ∧
    ∀ r gs, Run dag [] 5 r gs → r = 0 ∧ gs = [] := by
  have h : dag.of 5 = ⟨0, []⟩ := by decide
  refine ⟨h, by decide, fun r gs hr => ?_⟩
  have := Graph.handle_sound (g := dag) (v := 5) (by rw [h]; decide) hr
  rw [h] at this
  exact this

/-! ### #236: a field selected inside a loop -/

/-- `n := c.next; for … { m := c; if … { m = n }; n = m.next }`, where `next` has
the type of `c`. Node 2 is the φ-node of `n`, node 3 that of `m`, node 5
`m.next`. Field 7 stands for `next`. -/
def fieldLoop : Graph := ⟨[.root, .field 0 7, .phi [1, 5], .phi [0, 2], .copy 2, .field 3 7]⟩

theorem fieldLoop_wf : fieldLoop.fieldFree = false := by decide

/-- Before #236 was fixed, the edge of `m` that comes back to `n` added
nothing, though `next` is selected on the way from `n` to it. That rule
answers `c.next` for `n`, and a run goes around the loop once and gives
`c.next.next`. The rule makes `n` a root of its own, as `Graph.of_sound`
asks: runs give `c.next` and `c.next.next`. -/
theorem field_loop_unsound :
    fieldLoop.ofF .acrossField fieldLoop.fuel [] [] 2 = ⟨0, [7]⟩ ∧ fieldLoop.of 2 = ⟨2, []⟩ ∧
    Run fieldLoop [] 2 0 [7] ∧ Run fieldLoop [] 2 0 [7, 7] := by
  have h1 : Run fieldLoop [] 1 0 ([] ++ [7]) := .field (by simp) rfl (.root rfl)
  have h2 : Run fieldLoop [] 2 0 [7] := .phi (e := 1) (by simp) rfl (by decide) h1
  have h3 : Run fieldLoop [] 3 0 [7] := .phi (e := 2) (by simp) rfl (by decide) h2
  have h5 : Run fieldLoop [] 5 0 ([7] ++ [7]) := .field (by simp) rfl h3
  exact ⟨by decide, by decide, h2, .phi (e := 5) (by simp) rfl (by decide) h5⟩

/-! ### A variable read back through a φ-node -/

/-- `for … { var x; if … { x = q.Where(…) } else { x = db }; q = x }`, with `q`
a variable that a literal captures. Node 1 is the variable `q`, stored the
φ-node 3, node 2 its load, node 4 `q.Where(…)`, node 5 the φ-node read. -/
def varLoop : Graph := ⟨[.root, .var 3, .copy 1, .phi [0, 4], .copy 2, .phi [0, 2]]⟩

theorem varLoop_exact : varLoop.exact = true := by decide

theorem varLoop_runs {x r : Nat} {gs : List Nat} (h : Run varLoop [] x r gs) :
    x < 6 → r = 0 ∧ gs = [] := by
  induction h with
  | cut hv => simp at hv
  | @root v hn =>
    intro hv
    rcases (by omega : v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 ∨ v = 4 ∨ v = 5) with
      rfl | rfl | rfl | rfl | rfl | rfl <;> simp_all [varLoop, Graph.node]
  | @copy v y r gs hv hn h ih =>
    intro hx
    rcases (by omega : v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 ∨ v = 4 ∨ v = 5) with
      rfl | rfl | rfl | rfl | rfl | rfl <;> simp [varLoop, Graph.node] at hn <;>
      (subst hn; exact ih (by decide))
  | @field v y i r gs hv hn h ih =>
    intro hx
    rcases (by omega : v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 ∨ v = 4 ∨ v = 5) with
      rfl | rfl | rfl | rfl | rfl | rfl <;> simp [varLoop, Graph.node] at hn
  | @var v y r gs hv hn h ih =>
    intro hx
    rcases (by omega : v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 ∨ v = 4 ∨ v = 5) with
      rfl | rfl | rfl | rfl | rfl | rfl <;> simp [varLoop, Graph.node] at hn <;>
      (subst hn; exact ih (by decide))
  | @phi v e r es gs hv hn he h ih =>
    intro hx
    rcases (by omega : v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 ∨ v = 4 ∨ v = 5) with
      rfl | rfl | rfl | rfl | rfl | rfl <;> simp [varLoop, Graph.node] at hn <;>
      (subst hn; simp at he; rcases he with rfl | rfl <;> exact ih (by decide))

/-- Every run of node 5 gives `db`. Read from 5, φ-node 3 meets the variable 1
again through 4. Taken for an edge that does not come back, as before #237,
it makes 3, and so 5, a root of its own. The rule skips it, as an edge back
to a φ-node, and gives `db`. -/
theorem var_loop_incomplete :
    varLoop.ofF .phiOnly varLoop.fuel [] [] 5 = ⟨5, []⟩ ∧ varLoop.of 5 = ⟨0, []⟩ ∧
    ∀ r gs, Run varLoop [] 5 r gs → r = 0 ∧ gs = [] :=
  ⟨by decide, by decide, fun _ _ h => varLoop_runs h (by decide)⟩

end Txbypass.Handle
