import Txbypass.Bound.Holds

/-!
# Where the walk without each guard is wrong, and where `Graph.plain` is
needed

Each graph is a function the issue named, in the model's terms. Value `0`
is the one asked about.

* `noSeen_never_ends` (#208): without `seen`, a pointer copied back and
  forth between two captured variables never ends, whatever the fuel. The
  rule at `main` answers on it, and the answer holds (`metFails_rejects`).
* `anyCall_unsound` (#209): the rule of #203 binds `m` once one call takes
  the transaction, and `m.Exists(name)` runs on the handle.
* `fieldAny_unsound`: taking any field address for a build misses
  `m.DB.Exec(…)`.
* `metFails_rejects`: failing a variable met again rejects the #208 shape,
  which no run uses but through the transaction.
* `literal_bound` (#202): a literal built on the handle, kept in a variable
  and given the transaction, is bound, and no run uses it.
* `field_alias` (#251) and `global_alias` (#250): following a store to a
  field or a package-level variable, as #210 did (`Variant.storeAny`), binds
  the value, and a run uses it. The rule at `main` follows a store only into
  a variable (`Graph.isVar`), and does not bind it.
* `pointer_alias` and `captured_alias` (#251): the rule at `main` binds the
  value, a run uses it, and only `Graph.plain` fails.
-/

namespace Txbypass.Bound

/-- A call handed `obj` is a use, unless it is given the transaction with
`obj` its receiver. -/
theorem Graph.uses_call {g : Graph} {m : Mach} {y fn : Nat} {args : List Nat} (hy : m.reg y = .obj)
    (hm : y ∈ fn :: args)
    (hn : ¬ (args.head?.map m.reg = some .obj ∧ args.tail.any (fun y => decide (y ∈ g.txs)) = true)) :
    g.Uses m (.call fn args) :=
  ⟨⟨y, hm, hy ▸ .obj⟩, hn⟩

/-- #208: `m := &Manager{DB: db}; orig := m; defer func() { m = orig }();
m = orig; m.CreateWithTx(tx)`. `1` and `2` are `m` and `orig`, `5` and `6`
their free variables, `8` the transaction. -/
def c208 : Graph :=
  ⟨[.alloc 1, .alloc 2, .store 1 0, .load 1 3, .store 2 3, .load 2 4, .store 1 4,
    .load 1 9, .call 10 [9, 8], .close [(1, 5), (2, 6)], .load 6 7, .store 5 7], [8], []⟩

theorem noSeen_loop : ∀ f s, c208.onlyBound .noSeen f s 3 = none ∧ c208.onlyBound .noSeen f s 4 = none ∧
    c208.varBound .noSeen f s 1 = none ∧ c208.varBound .noSeen f s 2 = none
  | 0, _ => ⟨rfl, rfl, rfl, rfl⟩
  | f + 1, s => by
    have ih := noSeen_loop f s
    have r3 : c208.refs 3 = [.store 2 3] := rfl
    have r4 : c208.refs 4 = [.store 1 4] := rfl
    have r1 : c208.refs 1 = [.store 1 0, .load 1 3, .store 1 4, .load 1 9, .close [(1, 5), (2, 6)]] := rfl
    have r2 : c208.refs 2 = [.store 2 3, .load 2 4, .close [(1, 5), (2, 6)]] := rfl
    have v1 : c208.isVar 1 = true := by decide
    have v2 : c208.isVar 2 = true := by decide
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [c208.onlyBound_succ, r3]
      simp [Graph.valStep, ih.2.2.2, join, v2]
    · rw [c208.onlyBound_succ, r4]
      simp [Graph.valStep, ih.2.2.1, join, v1]
    · rw [c208.varBound_succ, r1]
      simp [Graph.varStep, ih.1, join]
    · rw [c208.varBound_succ, r2]
      simp [Graph.varStep, ih.2.1, join]

/-- Without `seen`, the walk of #208 never answers, whatever the fuel. -/
theorem noSeen_never_ends (f : Nat) : c208.onlyBound .noSeen f [] 0 = none := by
  cases f with
  | zero => rfl
  | succ f =>
    have r0 : c208.refs 0 = [.store 1 0] := rfl
    have v1 : c208.isVar 1 = true := by decide
    rw [c208.onlyBound_succ, r0]
    simp [Graph.valStep, (noSeen_loop f []).2.2.1, join, v1]

/-- #209: `m := &Manager{DB: db}; m.Exists(name); m.CreateWithTx(tx, name)`.
`4` is the transaction. -/
def c209 : Graph := ⟨[.field 0 1 0, .store 1 2, .call 10 [0, 3], .call 11 [0, 4, 3]], [4], []⟩

theorem anyCall_unsound :
    c209.wf 0 = true ∧ c209.valueBound .anyCall 0 = some true ∧
    c209.Uses (c209.exec 0 []) (.call 10 [0, 3]) ∧ c209.valueBound .real 0 = some false :=
  ⟨by decide, by decide, c209.uses_call (y := 0) rfl (by decide) (by decide), by decide⟩

/-- `m := &Manager{DB: db}; m.DB.Exec(…); m.CreateWithTx(tx)`. -/
def cField : Graph := ⟨[.field 0 1 0, .load 1 2, .call 10 [2, 3], .call 11 [0, 4]], [4], []⟩

theorem fieldAny_unsound :
    cField.wf 0 = true ∧ cField.valueBound .fieldAny 0 = some true ∧
    cField.Uses (cField.exec 0 [(0, 0)]) (.load 1 2) ∧ cField.valueBound .real 0 = some false :=
  ⟨by decide, by decide, .inr ⟨.objf 0, rfl, rfl⟩, by decide⟩

theorem metFails_rejects :
    c208.valueBound .metFails 0 = some false ∧ c208.valueBound .real 0 = some true ∧
    ∀ t, ∀ ins ∈ c208.instrs, ¬ c208.Uses (c208.exec 0 t) ins :=
  ⟨by decide, by decide, fun t ins hi => Graph.bound_sound (by decide) (by decide) (by decide) t ins hi⟩

/-- #202: `m := &Manager{DB: db}`, kept in a captured variable `5`, and
given the transaction `4`. -/
def c202 : Graph := ⟨[.field 0 1 0, .store 1 2, .alloc 5, .store 5 0, .load 5 6, .call 11 [6, 4, 3]], [4], []⟩

theorem literal_bound :
    c202.valueBound .real 0 = some true ∧ ∀ t, ∀ ins ∈ c202.instrs, ¬ c202.Uses (c202.exec 0 t) ins :=
  ⟨by decide, fun t ins hi => Graph.bound_sound (by decide) (by decide) (by decide) t ins hi⟩

/-- #251: `var h holder; h.m = m; h.m.Exists(name); m.CreateWithTx(tx,
name)`. `2` and `3` are two addresses of the field. -/
def cAliasField : Graph :=
  ⟨[.alloc 1, .field 1 2 0, .store 2 0, .field 1 3 0, .load 3 4, .call 10 [4, 5], .call 11 [0, 6, 5]], [6], []⟩

theorem field_alias :
    cAliasField.wf 0 = true ∧ cAliasField.valueBound .storeAny 0 = some true ∧
    cAliasField.Uses (cAliasField.exec 0 [(0, 0), (1, 0), (2, 0), (3, 0), (4, 0)]) (.call 10 [4, 5]) ∧
    cAliasField.valueBound .real 0 = some false :=
  ⟨by decide, by decide, cAliasField.uses_call (y := 4) rfl (by decide) (by decide), by decide⟩

/-- #251: `p := &m`, with `p` in memory, then `(*p).Exists(name)`. -/
def cAliasPointer : Graph :=
  ⟨[.alloc 1, .store 1 0, .alloc 2, .store 2 1, .load 2 3, .load 3 4, .call 10 [4, 5], .load 1 6,
    .call 11 [6, 7, 5]], [7], []⟩

theorem pointer_alias :
    cAliasPointer.wf 0 = true ∧ cAliasPointer.valueBound .real 0 = some true ∧ cAliasPointer.plain 0 = false ∧
    cAliasPointer.Uses (cAliasPointer.exec 0 [(0, 0), (1, 0), (2, 0), (3, 0), (4, 0), (5, 0)])
      (.call 10 [4, 5]) :=
  ⟨by decide, by decide, by decide, cAliasPointer.uses_call (y := 4) rfl (by decide) (by decide)⟩

/-- #251: a literal stores `m` to its free variable `2` and gives it the
transaction; the function reads `m` through its variable `1`. -/
def cAliasCaptured : Graph :=
  ⟨[.alloc 1, .close [(1, 2)], .store 2 0, .load 2 3, .call 11 [3, 4, 5], .load 1 6, .call 10 [6, 5]], [4], []⟩

theorem captured_alias :
    cAliasCaptured.wf 0 = true ∧ cAliasCaptured.valueBound .real 0 = some true ∧
    cAliasCaptured.plain 0 = false ∧
    cAliasCaptured.Uses (cAliasCaptured.exec 0 [(0, 0), (1, 0), (2, 0), (5, 0)]) (.call 10 [6, 5]) :=
  ⟨by decide, by decide, by decide, cAliasCaptured.uses_call (y := 6) rfl (by decide) (by decide)⟩

/-- #250: `global = m; global.Exists(name); m.CreateWithTx(tx, name)`, with
`global` the package-level variable `1`. -/
def cAliasGlobal : Graph := ⟨[.store 1 0, .load 1 2, .call 10 [2, 5], .call 11 [0, 6, 5]], [6], [1]⟩

theorem global_alias :
    cAliasGlobal.wf 0 = true ∧ cAliasGlobal.valueBound .storeAny 0 = some true ∧
    cAliasGlobal.Uses (cAliasGlobal.exec 0 [(0, 0), (1, 0)]) (.call 10 [2, 5]) ∧
    cAliasGlobal.valueBound .real 0 = some false :=
  ⟨by decide, by decide, cAliasGlobal.uses_call (y := 2) rfl (by decide) (by decide), by decide⟩

end Txbypass.Bound
