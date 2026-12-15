/-!
# The control-flow graph that `region` reads

`region.solve` (`internal/region/region.go`) finds where a transaction is
open. It reads the blocks of one SSA function. This file is that data: each
block's instructions, as `solve` sees them, and its edges.

## What is a hypothesis

go/ssa builds the blocks. This project does not prove that builder (roadmap
#235, out of scope). `Graph.wf` below is the decidable check of what the
model takes from it, and every theorem assumes it:

* every edge names a block that exists, and `preds` and `succs` say the same
  edges (`Graph.dual`), as `sanity.go` of go/ssa checks.
* the entry block, block 0, has no predecessor. The builder starts every loop
  and every label in a new block.
* a block that holds `exit` has no successor. A call that never returns is
  followed by a `Panic` (`emitCall` of go/ssa, with `SetNoReturn`), which
  ends its block. `Txbypass.Region.noReturn_needed` is a graph where `solve`
  is wrong without this.
* a block that holds the begin is reached from the entry (`Graph.reached`).
  The builder deletes unreachable blocks. The one it keeps, `Recover`, only
  loads the results and returns.

The failed edge of a check of the begin's error is data of the graph
(`Block.failed`), as the comparison is in the SSA.
-/

namespace Txbypass.Region

/-- `state` (`region.go:30`): what is known of the transaction at a point.
`opened` is Go's `open`, a keyword in Lean. -/
inductive State where
  /-- No path from the entry reaches the point yet. -/
  | dead
  | opened
  | closed
  deriving DecidableEq, Repr, Inhabited

/-- The order of the states: `dead` below `opened` below `closed`. `join` is
the larger of two. -/
def State.rank : State → Nat
  | .dead => 0
  | .opened => 1
  | .closed => 2

/-- An instruction, as `step` (`region.go:208`) tells them apart.

* `begin` is the begin's call (`instr == r.begin`).
* `ends` is an instruction that may end the transaction: the closer says so
  (`endsAt`), or it is a call of testify's require that the begin failed
  (`requiresFailure`). `step` treats the two alike.
* `exit` is the `Panic` that ends a block, after a call that never returns or
  a panic. `step` does not read it. `Graph.wf` reads it.
* `other` is any other instruction. -/
inductive Instr where
  | begin
  | ends
  | exit
  | other
  deriving DecidableEq, Repr, Inhabited

/-- A block of the SSA function. `preds` and `succs` are `ssa.BasicBlock`'s, by
index. `failed` is set when the block ends in a check of the begin's error,
`if err != nil` or `if err == nil`. It is the index in `succs` of the edge taken
when the error is set: 0 for `!=`, 1 for `==` (`failed`, `region.go:262`). -/
structure Block where
  instrs : List Instr
  succs : List Nat
  preds : List Nat
  failed : Option Nat
  deriving DecidableEq, Repr, Inhabited

/-- A function: its blocks, in `fn.Blocks` order. Block 0 is the entry. -/
structure Graph where
  blocks : List Block
  deriving DecidableEq, Repr

namespace Graph

def n (g : Graph) : Nat := g.blocks.length

/-- Block `b`, or an empty block for an index out of range. -/
def blk (g : Graph) (b : Nat) : Block := g.blocks.getD b default

/-- Whether the edge from `p` to `b` is the failed edge of a check of the
begin's error. Go compares blocks, so `failed` names a block by its place in
`succs`. -/
def failedEdge (g : Graph) (p b : Nat) : Bool :=
  match (g.blk p).failed with
  | some k => (g.blk p).succs[k]? == some b
  | none => false

/-- The edges name blocks that exist, and `preds` and `succs` say the same
edges. -/
def dual (g : Graph) : Bool :=
  (List.range g.n).all fun p =>
    (g.blk p).succs.all (fun q => decide (q < g.n) && decide (p ∈ (g.blk q).preds)) &&
    (g.blk p).preds.all (fun q => decide (q < g.n) && decide (p ∈ (g.blk q).succs))

/-- One round of the search for the blocks reached from the entry: `r` and the
successors of a block in `r` that does not stop at an `exit`. -/
def reachStep (g : Graph) (r : List Nat) : List Nat :=
  let next := r.flatMap fun p => if Instr.exit ∈ (g.blk p).instrs then [] else (g.blk p).succs
  (List.range g.n).filter fun q => decide (q ∈ r) || decide (q ∈ next)

/-- The search, for at most `k` rounds. It stops at a round that finds no new
block. -/
def reachIter (g : Graph) : Nat → List Nat → List Nat
  | 0, r => r
  | k + 1, r =>
    let r' := g.reachStep r
    if r'.length = r.length then r' else g.reachIter k r'

/-- The blocks reached from the entry. A path visits a block once before it
repeats one, so `n` rounds find them all. -/
def reachedSet (g : Graph) : List Nat := g.reachIter g.n [0]

def reached (g : Graph) (b : Nat) : Bool := decide (b ∈ g.reachedSet)

/-- The shape of the SSA that the theorems take from go/ssa. See the header. -/
def wf (g : Graph) : Bool :=
  g.dual &&
  (g.blk 0).preds.isEmpty &&
  (List.range g.n).all (fun b =>
    (!decide (Instr.exit ∈ (g.blk b).instrs) || (g.blk b).succs.isEmpty) &&
    (!decide (Instr.begin ∈ (g.blk b).instrs) || g.reached b))

end Graph

end Txbypass.Region
