import Txbypass.Region.Model

/-!
# What a path from the entry says, apart from the rule

A path from the entry runs instructions and takes edges. `Walk g b t` says
that some path from the entry reaches the start of block `b`, and `t` is what
happened on the way. A path does not leave a block that holds an `exit`: the
call before it never returns.

`Run` is what one run knows at a point: whether the transaction is open, and
whether `err` holds the begin's error. A begin opens the transaction, and
`err` holds its error. An end closes it. A store of another error in `err`
makes it hold another. A check that sees `err` set where it holds the begin's
error ends the run: the begin failed there, or its error was seen `nil`
before, so no run takes that edge. So does a `require.Error` of it. Such a
path takes no part (`Takes`), as one that never returns. `Opens` says the
path takes part and the transaction is open after it. The run starts from
`r₀`: closed in the begin's function, open in the body of a range over a
function (roadmap #235, step 5), with `err` holding another error.

This file does not read `Solve.lean`.
-/

namespace Txbypass.Region

/-- What happens on a path: an instruction runs, or an edge is taken. The
edge says whether it is the edge of a check of `err` where it is set. -/
inductive Ev where
  | ins (i : Instr)
  | edge (failed : Bool)
  deriving DecidableEq, Repr

/-- What a run knows at a point. -/
structure Run where
  isOpen : Bool
  holds : Bool
  deriving DecidableEq, Repr

/-- The run before the begin, in the begin's function. -/
def Run.outside : Run := ⟨false, false⟩

/-- The run at the entry of the body of a range over a function, the first
time it is entered. -/
def Run.inside : Run := ⟨true, false⟩

/-- The run after an event, or `none` when the run cannot go on: the event
sees `err` set where it holds the begin's error. -/
def Ev.run : Ev → Run → Option Run
  | .ins .begin, _ => some ⟨true, true⟩
  | .ins .ends, r => some ⟨false, r.holds⟩
  | .ins .store, r => some ⟨r.isOpen, false⟩
  | .ins .requires, r => if r.holds then none else some r
  | .edge true, r => if r.holds then none else some r
  | _, r => some r

/-- The run after the events `t`, from `r`. -/
def Run.after (r : Run) : List Ev → Option Run
  | [] => some r
  | e :: t => match e.run r with
    | none => none
    | some r' => r'.after t

/-- The path `t` takes part: no event on it ends the run. -/
def Takes (r₀ : Run) (t : List Ev) : Prop := (r₀.after t).isSome = true

instance (r₀ : Run) (t : List Ev) : Decidable (Takes r₀ t) := by
  unfold Takes; infer_instance

/-- The path takes part, and the transaction is open after it. -/
def Opens (r₀ : Run) (t : List Ev) : Prop := ∃ r, r₀.after t = some r ∧ r.isOpen = true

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
