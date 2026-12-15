import Txbypass.Region.Model

/-!
# What a path from the entry says, apart from the rule

A path from the entry runs instructions and takes edges. `Walk g b t` says
that some path from the entry reaches the start of block `b`, and `t` is what
happened on the way. A path does not leave a block that holds an `exit`: the
call before it never returns.

`Opens start t` says that the transaction is open after `t`: a begin ran, and
nothing that may end it ran after the last one. Nothing that may end it is an
instruction that the closer says may end it, or the failed edge of a check of
the begin's error: there the begin failed, so the transaction never began.
When `start` is `opened`, as for the body of a range over a function (roadmap
#235, step 5), the transaction is also open with no begin, until something
ends it.

This file does not read `Solve.lean`.
-/

namespace Txbypass.Region

/-- What happens on a path: an instruction runs, or an edge is taken, failed
or not. -/
inductive Ev where
  | ins (i : Instr)
  | edge (failed : Bool)
  deriving DecidableEq, Repr

/-- Whether an event may end the transaction. -/
def Ev.closes : Ev → Bool
  | .ins .ends => true
  | .edge f => f
  | _ => false

/-- The transaction is open after `t`. -/
def Opens (start : State) (t : List Ev) : Prop :=
  (∃ pre post, t = pre ++ .ins .begin :: post ∧ ∀ e ∈ post, e.closes = false) ∨
  (start = .opened ∧ ∀ e ∈ t, e.closes = false)

/-- Some path from the entry reaches the start of block `b`, with the events
`t`. -/
inductive Walk (g : Graph) : Nat → List Ev → Prop where
  | entry : Walk g 0 []
  | next {p q : Nat} {t : List Ev} :
      Walk g p t → q ∈ (g.blk p).succs → Instr.exit ∉ (g.blk p).instrs →
      Walk g q (t ++ (g.blk p).instrs.map .ins ++ [.edge (g.failedEdge p q)])

/-- Some path from the entry reaches instruction `i` of block `b`, before it
runs, with the events `t`. -/
def Graph.Reaches (g : Graph) (b i : Nat) (t : List Ev) : Prop :=
  i < (g.blk b).instrs.length ∧
  ∃ t₀, Walk g b t₀ ∧ t = t₀ ++ ((g.blk b).instrs.take i).map .ins

end Txbypass.Region
