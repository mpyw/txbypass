import Txbypass.Memory.Model

/-!
# The port of `region.Stored` and `program.LastStored`

`Graph.loaded` is `loaded` (`internal/region/region.go`), which `Stored`
calls with no load seen. `Graph.lastStored` is `program.LastStored`
(`internal/program/program.go`). Go keeps what each has seen in maps that
the calls share, and changes them in place. The port passes them along and
returns them: `sl`, the loads seen in the whole question, and `sb`, the
blocks seen in one call of `LastStored` from `loaded`.

Go's recursion has no bound. The port has fuel, and `Graph.stored_ends`
proves that `Graph.fuel` is enough, so the two make the same calls.
-/

namespace Txbypass.Memory

/-- The rule at `main`, or one that leaves a guard out. `Counter.lean` has a
graph where each of the others is wrong. -/
inductive Variant where
  /-- The rule at `main`. -/
  | real
  /-- Only the load's own block is read, as before #26: a block with no store
  answers no. -/
  | ownBlock
  /-- A block with no predecessor holds the value, as the comment that #45
  found wrong took it to: the walk back was not to reach it. -/
  | entryHolds
  /-- A block met again around a loop answers no. -/
  | blockMetFails
  /-- A load met again around a loop answers no. -/
  | loadMetFails
  deriving DecidableEq, Repr


mutual

/-- `loaded`: whether `x` is accepted, or a load of a variable that last
stored such a value on every path. `sl` holds the loads seen. -/
def Graph.loaded (g : Graph) (var : Variant) : Nat → List Nat → Nat → Option (Bool × List Nat)
  | 0, _, _ => none
  | f + 1, sl, x =>
    if x ∈ g.acc then some (true, sl) else
    match g.loadOf x with
    | none => some (false, sl)
    | some (b, i, a) =>
      if x ∈ sl then some (var != .loadMetFails, sl) else
      match g.lastStored var f (x :: sl) [] b i a with
      | none => none
      | some (r, sl', _) => some (r, sl')

/-- `LastStored`: whether every path to instruction `i` of block `b` last
stores to `a` a value that `loaded` accepts. `sb` holds the blocks seen. -/
def Graph.lastStored (g : Graph) (var : Variant) :
    Nat → List Nat → List Nat → Nat → Nat → Nat → Option (Bool × List Nat × List Nat)
  | 0, _, _, _, _, _ => none
  | f + 1, sl, sb, b, i, a =>
    match g.lastStore b i a with
    | some y =>
      match g.loaded var f sl y with
      | none => none
      | some (r, sl') => some (r, sl', sb)
    | none =>
      if (g.blk b).preds.isEmpty then some (var == .entryHolds, sl, sb)
      else if var = .ownBlock then some (false, sl, sb)
      else if b ∈ sb then some (var != .blockMetFails, sl, sb)
      else (g.blk b).preds.foldl (fun acc p => match acc with
          | some (true, sl, sb) => g.lastStored var f sl sb p (g.blk p).instrs.length a
          | r => r) (some (true, sl, b :: sb))

end

/-- Enough fuel for any question: `Graph.stored_ends`. -/
def Graph.fuel (g : Graph) : Nat := 2 * (g.points.length + 1) * (g.n + 2)

/-- `region.Stored`. -/
def Graph.stored (g : Graph) (var : Variant) (x : Nat) : Option Bool :=
  (g.loaded var g.fuel [] x).map (·.1)


end Txbypass.Memory
