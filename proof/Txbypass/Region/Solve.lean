import Txbypass.Region.Model

/-!
# The port of `region.solve`

`Graph.solve` is `(*Region).solve` (`internal/region/region.go:139`) as the
Go code runs it: the entry block starts in `start`, every other block in
`dead`. Then it makes passes over `fn.Blocks[1:]`, in order, and a block's
new entry is read in the same pass by the blocks after it. It stops after the
first pass that changes nothing. `Graph.stateAt` is the second loop of `solve`: the
state before each instruction.

The Go loop has no bound. The port runs at most `Graph.bound` passes, and
`Graph.solve_ends` proves that the Go loop stops within them, so the two make
the same passes.
-/

namespace Txbypass.Region

/-- The rule at `main`, or one that leaves a guard out. `Counter.lean` has a
graph where each of the other three is wrong. -/
inductive Variant where
  /-- The rule at `main`. -/
  | real
  /-- Open where it is open on some path: `join` of `opened` and `closed` is
  `opened`. -/
  | someJoin
  /-- The failed edge of a check of the begin's error is not closed. -/
  | noFailed
  /-- The blocks after the entry start `closed`, not `dead`. -/
  | startClosed
  deriving DecidableEq, Repr

/-- `join` (`region.go:41`): the state where two paths meet. -/
def Variant.join (var : Variant) (a b : State) : State :=
  if a = .dead then b
  else if b = .dead ∨ a = b then a
  else if var = .someJoin then .opened
  else .closed

/-- `step` (`region.go:208`): the state after an instruction. -/
def step : Instr → State → State
  | .begin, _ => .opened
  | .ends, s => if s = .opened then .closed else s
  | .exit, s => s
  | .other, s => s

/-- The state after the instructions `is`, from `s`. -/
def run (is : List Instr) (s : State) : State := is.foldl (fun s i => step i s) s

/-- What `solve` keeps: the state at the entry of each block (`r.entry`). -/
abbrev Entry := Nat → State

namespace Graph

/-- `edge` (`region.go:197`): the state on the edge from `p` to `b`. -/
def edge (g : Graph) (var : Variant) (e : Entry) (p b : Nat) : State :=
  let s := run (g.blk p).instrs (e p)
  if s = .opened ∧ var ≠ .noFailed ∧ g.failedEdge p b = true then .closed else s

/-- The entry of `b` that a pass computes: the join of the edges from its
predecessors, from `dead` (`region.go:148` to `:151`). -/
def inState (g : Graph) (var : Variant) (e : Entry) (b : Nat) : State :=
  (g.blk b).preds.foldl (fun acc p => var.join acc (g.edge var e p b)) .dead

/-- The blocks a pass reads: `fn.Blocks[1:]`. -/
def rest (g : Graph) : List Nat := List.range' 1 (g.n - 1)

/-- One block of a pass: its new entry, and whether any entry changed. -/
def visit (g : Graph) (var : Variant) (acc : Entry × Bool) (b : Nat) : Entry × Bool :=
  let s := g.inState var acc.1 b
  if s ≠ acc.1 b then (fun c => if c = b then s else acc.1 c, true) else acc

/-- One pass of the `for changed` loop (`region.go:146`). -/
def pass (g : Graph) (var : Variant) (e : Entry) : Entry × Bool :=
  g.rest.foldl (g.visit var) (e, false)

/-- The entries before the first pass (`region.go:140` to `:143`). -/
def init (var : Variant) (start : State) : Entry :=
  fun b => if b = 0 then start else if var = .startClosed then .closed else .dead

/-- The passes, until one changes nothing, with at most `fuel` of them: the
entries, and how many passes ran. `none` when the fuel runs out first. -/
def loop (g : Graph) (var : Variant) : Nat → Entry → Option (Entry × Nat)
  | 0, _ => none
  | fuel + 1, e =>
    match g.pass var e with
    | (e', true) => (g.loop var fuel e').map fun r => (r.1, r.2 + 1)
    | (e', false) => some (e', 1)

/-- Each pass but the last raises an entry, and an entry rises at most twice. -/
def bound (g : Graph) : Nat := 2 * (g.n - 1) + 1

def solve (g : Graph) (var : Variant) (start : State) : Option (Entry × Nat) :=
  g.loop var g.bound (init var start)

/-- The state before instruction `i` of block `b`: `r.at` (`region.go:157`). -/
def stateAt (g : Graph) (var : Variant) (start : State) (b i : Nat) : State :=
  match g.solve var start with
  | some (e, _) => run ((g.blk b).instrs.take i) (e b)
  | none => .dead

end Graph

end Txbypass.Region
