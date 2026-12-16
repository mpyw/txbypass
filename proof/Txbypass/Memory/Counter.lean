import Txbypass.Memory.Exact

/-!
# The graphs where `Stored` without a guard is wrong

Each guard of `Stored` and `LastStored` has a graph here where the rule
without it is wrong. `Graph.stored_iff` says what is true of each graph.
Value 100 is the begin's error, the one value the test accepts.

| Graph | The guard left out | What goes wrong |
| --- | --- | --- |
| `branchBeforeLoad` | the walk goes on to the predecessors (`Variant.ownBlock`, #26) | the begin's error is missed after a branch |
| `storedOnOnePath` | a block with no predecessor holds nothing (`Variant.entryHolds`, #45) | a variable stored on one path is taken for the begin's error |
| `loopAfterStore` | a block met again holds (`Variant.blockMetFails`) | the begin's error is missed in a loop |
| `storedBackInLoop` | a load met again holds (`Variant.loadMetFails`) | the begin's error is missed when a loop stores it back |
-/

namespace Txbypass.Memory

/-- `err = begin(); if c() { step() }; if err != nil`. Block 2 loads `err`
(address 0) as value 5. -/
def branchBeforeLoad : Graph :=
  ⟨[⟨[.store 0 100, .other], [1, 2], []⟩,
    ⟨[.other], [2], [0]⟩,
    ⟨[.load 0 5, .other], [], [0, 1]⟩], [100]⟩

theorem branchBeforeLoad_wf : branchBeforeLoad.wf = true := by decide

/-- Reading the load's own block only misses the begin's error, which every
run stored. -/
theorem ownBlock_incomplete :
    branchBeforeLoad.stored .ownBlock 5 = some false ∧ branchBeforeLoad.Holds 5 :=
  ⟨by decide, (Graph.stored_iff branchBeforeLoad_wf 5).1 (by decide)⟩

/-- `if c() { last = err }; if last != nil`: the variable is stored on one
path only. -/
def storedOnOnePath : Graph :=
  ⟨[⟨[.other], [1, 2], []⟩,
    ⟨[.store 0 100], [2], [0]⟩,
    ⟨[.load 0 5, .other], [], [0, 1]⟩], [100]⟩

theorem storedOnOnePath_wf : storedOnOnePath.wf = true := by decide

/-- Taking the entry to hold the value says the load is the begin's error,
though a run reaches it with nothing stored. -/
theorem entryHolds_unsound :
    storedOnOnePath.stored .entryHolds 5 = some true ∧ ¬ storedOnOnePath.Holds 5 :=
  ⟨by decide, fun h => absurd ((Graph.stored_iff storedOnOnePath_wf 5).2 h) (by decide)⟩

/-- `err = begin(); for c() { if err != nil { ... } }`. Block 1 is the loop. -/
def loopAfterStore : Graph :=
  ⟨[⟨[.store 0 100], [1], []⟩,
    ⟨[.load 0 5, .other], [2, 3], [0, 2]⟩,
    ⟨[.other], [1], [1]⟩,
    ⟨[.other], [], [1]⟩], [100]⟩

theorem loopAfterStore_wf : loopAfterStore.wf = true := by decide

/-- A block met again that answers no misses the begin's error in a loop. -/
theorem blockMetFails_incomplete :
    loopAfterStore.stored .blockMetFails 5 = some false ∧ loopAfterStore.Holds 5 :=
  ⟨by decide, (Graph.stored_iff loopAfterStore_wf 5).1 (by decide)⟩

/-- `err = begin(); for c() { err = err }; if err != nil`. Block 1 loads `err`
as 5 and stores it back. Block 2 loads it as 6. -/
def storedBackInLoop : Graph :=
  ⟨[⟨[.store 0 100], [1], []⟩,
    ⟨[.load 0 5, .store 0 5, .other], [1, 2], [0, 1]⟩,
    ⟨[.load 0 6, .other], [], [1]⟩], [100]⟩

theorem storedBackInLoop_wf : storedBackInLoop.wf = true := by decide

/-- A load met again that answers no misses the begin's error that a loop
stores back. -/
theorem loadMetFails_incomplete :
    storedBackInLoop.stored .loadMetFails 6 = some false ∧ storedBackInLoop.Holds 6 :=
  ⟨by decide, (Graph.stored_iff storedBackInLoop_wf 6).1 (by decide)⟩

end Txbypass.Memory
