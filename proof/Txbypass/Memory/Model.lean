/-!
# The blocks that `program.LastStored` reads

`region.Stored` (`internal/region/region.go`) asks whether a value is one
that a test accepts, such as the begin's error, or a load of a variable in
memory that last stored such a value on every path. It walks back from the
load with `program.LastStored` (`internal/program/program.go`). This file
is the data those two read: each block's stores and loads, and its edges.

A value is a number. `Graph.acc` lists the values the test accepts (`is` in
Go). A load defines the value it names. Any other value, such as a call's
result, is neither.

## What is a hypothesis

go/ssa builds the blocks. This project does not prove that builder (roadmap
#235, out of scope). `Graph.wf` is the decidable check of what the model
takes from it, and every theorem assumes it:

* every edge names a block that exists, and `preds` and `succs` say the same
  edges (`Graph.dual`), as `sanity.go` of go/ssa checks.
* every block is reached from a block with no predecessor. Those are the
  entry and `Recover`, where a run starts. The builder deletes the others.
* a value is defined by one load at most: SSA.
* a load whose value is stored comes before the store on every path. It is
  in the same block, before it, or its block dominates the store's block.
  This is SSA too: a definition dominates its uses. The check also asks for
  a path from the load's block to the store's that does not pass the load's
  block again. Both are given as sets that the check only verifies, so no
  proof has to show that the search behind them ends.
-/

namespace Txbypass.Memory

/-- An instruction, as `LastStored` and `Stored` tell them apart.

* `store a v` stores value `v` to address `a` (`*ssa.Store`).
* `load a v` loads address `a` and defines value `v` (`*ssa.UnOp` with
  `token.MUL`).
* `other` is any other instruction. -/
inductive Instr where
  | store (a v : Nat)
  | load (a v : Nat)
  | other
  deriving DecidableEq, Repr, Inhabited

/-- A block of the SSA function. `preds` and `succs` are `ssa.BasicBlock`'s, by
index. -/
structure Block where
  instrs : List Instr
  succs : List Nat
  preds : List Nat
  deriving DecidableEq, Repr, Inhabited

/-- A function: its blocks, in `fn.Blocks` order, and the values the test
accepts. -/
structure Graph where
  blocks : List Block
  acc : List Nat
  deriving DecidableEq, Repr

/-- The last store to `a` in a list of instructions, and the value it stores. -/
def lastStoreIn (a : Nat) (l : List Instr) : Option Nat :=
  l.foldl (fun r i => match i with
    | .store a' v => if a' = a then some v else r
    | _ => r) none


def Graph.n (g : Graph) : Nat := g.blocks.length

/-- Block `b`, or an empty block for an index out of range. -/
def Graph.blk (g : Graph) (b : Nat) : Block := g.blocks.getD b default

/-- Instruction `i` of block `b`, or `other` out of range. -/
def Graph.instrAt (g : Graph) (b i : Nat) : Instr := (g.blk b).instrs.getD i .other

/-- Every instruction's place, as block and index. -/
def Graph.points (g : Graph) : List (Nat × Nat) :=
  (List.range g.n).flatMap fun b => (List.range (g.blk b).instrs.length).map fun i => (b, i)

/-- The load that defines `x`: its block, its index, and its address. -/
def Graph.loadOf (g : Graph) (x : Nat) : Option (Nat × Nat × Nat) :=
  g.points.findSome? fun p => match g.instrAt p.1 p.2 with
    | .load a v => if v = x then some (p.1, p.2, a) else none
    | _ => none

def Graph.isLoad (g : Graph) (x : Nat) : Bool := (g.loadOf x).isSome

/-- The last store to `a` before instruction `i` of block `b`: the loop at the
top of `LastStored`. -/
def Graph.lastStore (g : Graph) (b i a : Nat) : Option Nat := lastStoreIn a ((g.blk b).instrs.take i)

/-- The edges name blocks that exist, and `preds` and `succs` say the same
edges. -/
def Graph.dual (g : Graph) : Bool :=
  (List.range g.n).all fun p =>
    (g.blk p).succs.all (fun q => decide (q < g.n) && decide (p ∈ (g.blk q).preds)) &&
    (g.blk p).preds.all (fun q => decide (q < g.n) && decide (p ∈ (g.blk q).succs))

/-- One round of a search forward: `r` and the successors of its blocks, but
never `avoid`. -/
def Graph.fwdStep (g : Graph) (avoid : Option Nat) (r : List Nat) : List Nat :=
  let next := r.flatMap fun p => (g.blk p).succs
  (List.range g.n).filter fun q => (decide (q ∈ r) || decide (q ∈ next)) && avoid != some q

/-- `k` rounds of the forward search. -/
def Graph.fwdIter (g : Graph) (avoid : Option Nat) : Nat → List Nat → List Nat
  | 0, r => r
  | k + 1, r => g.fwdIter avoid k (g.fwdStep avoid r)

/-- The blocks with no predecessor: the entry, and `Recover`. -/
def Graph.entries (g : Graph) : List Nat := (List.range g.n).filter fun b => (g.blk b).preds.isEmpty

/-- The blocks reached from an entry. -/
def Graph.reachedSet (g : Graph) : List Nat := g.fwdIter none g.n g.entries

/-- The blocks reached from a successor of `d`, by paths that do not pass `d`. -/
def Graph.avoidSet (g : Graph) (d : Nat) : List Nat :=
  g.fwdIter (some d) g.n ((g.blk d).succs.filter (· != d))

/-- One round of a search back from a block: `r` and the predecessors of its
blocks, but not through `d`. -/
def Graph.backStep (g : Graph) (d : Nat) (r : List Nat) : List Nat :=
  let next := r.flatMap fun c => if c = d then [] else (g.blk c).preds
  (List.range g.n).filter fun q => decide (q ∈ r) || decide (q ∈ next)

def Graph.backIter (g : Graph) (d : Nat) : Nat → List Nat → List Nat
  | 0, r => r
  | k + 1, r => g.backIter d k (g.backStep d r)

/-- The blocks that reach `c` by paths that pass `d` only at their start. -/
def Graph.backSet (g : Graph) (d c : Nat) : List Nat := g.backIter d g.n [c]

/-- `d` dominates `c`: the search back from `c` that stops at `d` finds no
block without a predecessor, and nothing it missed. The check reads the set
`backSet` gives as a certificate, and does not trust the search. -/
def Graph.dominates (g : Graph) (d c : Nat) : Bool :=
  let s := g.backSet d c
  decide (c ∈ s) &&
  s.all fun x => decide (x = d) || (!(g.blk x).preds.isEmpty && (g.blk x).preds.all (· ∈ s))

/-- A store of the load `y`, at instruction `j` of block `b'`, comes after the
load on every path, and some path goes from the load to the store without
passing the load again. -/
def Graph.storeAfterLoad (g : Graph) (b' j y : Nat) : Bool :=
  match g.loadOf y with
  | none => true
  | some (b, i, _) =>
    (decide (b = b') && decide (i < j)) ||
    (decide (b ≠ b') && g.dominates b b' && decide (b' ∈ g.avoidSet b))

/-- The shape of the SSA that the theorems take from go/ssa. See the header. -/
def Graph.wf (g : Graph) : Bool :=
  g.dual &&
  (List.range g.n).all (fun b => decide (b ∈ g.reachedSet)) &&
  g.points.all (fun p => match g.instrAt p.1 p.2 with
    | .load a v => g.loadOf v == some (p.1, p.2, a)
    | .store _ v => decide (v ∈ g.acc) || g.storeAfterLoad p.1 p.2 v
    | .other => true)


end Txbypass.Memory
