import Txbypass.Bound.Holds

/-!
# Where the walk without each guard is wrong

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
* `field_bound` (#258): the same, kept in a field of a struct literal whose
  copy is given the transaction, as `Service{m: m}.Run(tx)`.
* `structAny_unsound`: taking a struct the value is kept in for bound as the
  receiver of any call misses `svc.Count()`.
* `fieldOfAny_unsound`: following a store into a field of any value, as of
  a struct a package-level pointer points to, misses a read of the field
  through another load of the pointer.
* `field_alias`, `pointer_alias`, `captured_alias` (#251) and
  `global_alias` (#250): the rule of #210 (`Variant.asOf210`) binds the
  value, and a run uses it. It reads a field, a package-level variable or
  the variable a literal captures through the one address stored to, and
  takes a store of the variable's address for no use. The rule at `main`
  does not bind it.
-/

namespace Txbypass.Bound

/-- A call handed a value that leads to `obj`, and not given the
transaction, is a use. -/
theorem Graph.uses_reach {g : Graph} {m : Mach} {y fn : Nat} {args : List Nat} (hy : m.Reaches (m.reg y))
    (hm : y ∈ fn :: args) (hn : args.tail.any (fun y => decide (y ∈ g.txs)) = false) :
    g.Uses m (.call fn args) :=
  ⟨⟨y, hm, hy⟩, fun ⟨_, h⟩ => by rw [hn] at h; cases h⟩

/-- A call handed `obj`, and not given the transaction, is a use. -/
theorem Graph.uses_call {g : Graph} {m : Mach} {y fn : Nat} {args : List Nat} (hy : m.reg y = .obj)
    (hm : y ∈ fn :: args) (hn : args.tail.any (fun y => decide (y ∈ g.txs)) = false) :
    g.Uses m (.call fn args) :=
  g.uses_reach (hy ▸ .obj) hm hn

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
    have v1 : c208.var 1 = some 1 := by decide
    have v2 : c208.var 2 = some 2 := by decide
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
    have v1 : c208.var 1 = some 1 := by decide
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
  ⟨by decide, by decide, fun t ins hi => Graph.bound_sound (by decide) (by decide) t ins hi⟩

/-- #202: `m := &Manager{DB: db}`, kept in a captured variable `5`, and
given the transaction `4`. -/
def c202 : Graph := ⟨[.field 0 1 0, .store 1 2, .alloc 5, .store 5 0, .load 5 6, .call 11 [6, 4, 3]], [4], []⟩

theorem literal_bound :
    c202.valueBound .real 0 = some true ∧ ∀ t, ∀ ins ∈ c202.instrs, ¬ c202.Uses (c202.exec 0 t) ins :=
  ⟨by decide, fun t ins hi => Graph.bound_sound (by decide) (by decide) t ins hi⟩

/-- #251: `var h holder; h.m = m; h.m.Exists(name); m.CreateWithTx(tx,
name)`. `2` and `3` are two addresses of the field. -/
def cAliasField : Graph :=
  ⟨[.alloc 1, .field 1 2 0, .store 2 0, .field 1 3 0, .load 3 4, .call 10 [4, 5], .call 11 [0, 6, 5]], [6], []⟩

theorem field_alias :
    cAliasField.wf 0 = true ∧ cAliasField.valueBound .asOf210 0 = some true ∧
    cAliasField.Uses (cAliasField.exec 0 [(0, 0), (1, 0), (2, 0), (3, 0), (4, 0)]) (.call 10 [4, 5]) ∧
    cAliasField.valueBound .real 0 = some false :=
  ⟨by decide, by decide, cAliasField.uses_call (y := 4) rfl (by decide) (by decide), by decide⟩

/-- #251: `p := &m`, with `p` in memory, then `(*p).Exists(name)`. -/
def cAliasPointer : Graph :=
  ⟨[.alloc 1, .store 1 0, .alloc 2, .store 2 1, .load 2 3, .load 3 4, .call 10 [4, 5], .load 1 6,
    .call 11 [6, 7, 5]], [7], []⟩

theorem pointer_alias :
    cAliasPointer.wf 0 = true ∧ cAliasPointer.valueBound .asOf210 0 = some true ∧
    cAliasPointer.Uses (cAliasPointer.exec 0 [(0, 0), (1, 0), (2, 0), (3, 0), (4, 0), (5, 0)])
      (.call 10 [4, 5]) ∧
    cAliasPointer.valueBound .real 0 = some false :=
  ⟨by decide, by decide, cAliasPointer.uses_call (y := 4) rfl (by decide) (by decide), by decide⟩

/-- #251: a literal stores `m` to its free variable `2` and gives it the
transaction; the function reads `m` through its variable `1`. -/
def cAliasCaptured : Graph :=
  ⟨[.alloc 1, .close [(1, 2)], .store 2 0, .load 2 3, .call 11 [3, 4, 5], .load 1 6, .call 10 [6, 5]], [4], []⟩

theorem captured_alias :
    cAliasCaptured.wf 0 = true ∧ cAliasCaptured.valueBound .asOf210 0 = some true ∧
    cAliasCaptured.Uses (cAliasCaptured.exec 0 [(0, 0), (1, 0), (2, 0), (5, 0)]) (.call 10 [6, 5]) ∧
    cAliasCaptured.valueBound .real 0 = some false :=
  ⟨by decide, by decide, cAliasCaptured.uses_call (y := 6) rfl (by decide) (by decide), by decide⟩

/-- #250: `global = m; global.Exists(name); m.CreateWithTx(tx, name)`, with
`global` the package-level variable `1`. -/
def cAliasGlobal : Graph := ⟨[.store 1 0, .load 1 2, .call 10 [2, 5], .call 11 [0, 6, 5]], [6], [1]⟩

theorem global_alias :
    cAliasGlobal.wf 0 = true ∧ cAliasGlobal.valueBound .asOf210 0 = some true ∧
    cAliasGlobal.Uses (cAliasGlobal.exec 0 [(0, 0), (1, 0)]) (.call 10 [2, 5]) ∧
    cAliasGlobal.valueBound .real 0 = some false :=
  ⟨by decide, by decide, cAliasGlobal.uses_call (y := 2) rfl (by decide) (by decide), by decide⟩

/-- #258: `svc := Service{m: m}; svc.Run(tx)`, with `1` the literal, `3`
its copy and `4` the transaction. -/
def cService : Graph := ⟨[.alloc 1, .field 1 2 0, .store 2 0, .copy 1 3, .call 20 [3, 4]], [4], []⟩

theorem field_bound :
    cService.valueBound .real 0 = some true ∧ ∀ t, ∀ ins ∈ cService.instrs, ¬ cService.Uses (cService.exec 0 t) ins :=
  ⟨by decide, fun t ins hi => Graph.bound_sound (by decide) (by decide) t ins hi⟩

/-- `svc := &PService{m: m}; svc.Count(); m.CreateWithTx(tx)`. -/
def cStruct : Graph := ⟨[.alloc 1, .field 1 2 0, .store 2 0, .call 10 [1, 5], .call 11 [0, 6]], [6], []⟩

theorem structAny_unsound :
    cStruct.wf 0 = true ∧ cStruct.valueBound .structAny 0 = some true ∧
    cStruct.Uses (cStruct.exec 0 [(0, 0), (1, 0), (2, 0)]) (.call 10 [1, 5]) ∧
    cStruct.valueBound .real 0 = some false :=
  ⟨by decide, by decide, cStruct.uses_reach (y := 1) (.fld (i := 0) (by exact .obj)) (by decide) (by decide),
    by decide⟩

/-- `global.m = m; global.m.Exists(name); m.CreateWithTx(tx)`, with `global`
the package-level pointer `1` to the struct `9`. -/
def cFieldOfAny : Graph :=
  ⟨[.alloc 9, .store 1 9, .load 1 2, .field 2 3 0, .store 3 0, .load 1 4, .field 4 5 0, .load 5 6,
    .call 10 [6, 7], .call 11 [0, 8]], [8], [1]⟩

theorem fieldOfAny_unsound :
    cFieldOfAny.wf 0 = true ∧ cFieldOfAny.valueBound .fieldOfAny 0 = some true ∧
    cFieldOfAny.Uses (cFieldOfAny.exec 0 [(0, 0), (1, 0), (2, 0), (3, 0), (4, 0), (5, 0), (6, 0), (7, 0)])
      (.call 10 [6, 7]) ∧
    cFieldOfAny.valueBound .real 0 = some false :=
  ⟨by decide, by decide, cFieldOfAny.uses_call (y := 6) rfl (by decide) (by decide), by decide⟩

end Txbypass.Bound
