import Txbypass.Bound.Model

/-!
# What a run says, apart from the walk

A run is any sequence of the instructions, each run any number of times. A
literal that captures a variable may run at any point, and a loop runs its
body again, so the order of the blocks constrains nothing here. Every run of
the program is one of these: the steps that carry the value from its
definition to a use, in their order, are such a sequence.

`Mach` is what a run knows at a point: what each value holds, and what each
place in memory holds. A value holds `obj`, the value asked about, or a
pointer to a place, or anything else (`junk`). A place is a variable, a field
of a place, or a field of `obj`. Each `alloc` of one instruction makes the
same variable, and each literal of one `close` binds the same one: a run
of the model merges what the program makes again, which only adds flows.

A use of `obj` (`Graph.Uses`) is what can run on what it was built from:

* a load through `obj`, or through the address of one of its fields, which
  reads it.
* a call handed `obj`, a pointer into it, or a pointer to a place that holds
  it, unless the call is given the transaction with `obj` its receiver.

A store into a field of `obj` builds it, and is no use. A call given the
transaction runs in it: the model takes it to change no place and to return
nothing built on `obj` (`WithTx` returns a value bound to the transaction).
That is a hypothesis about the callee, as the tables of `internal/txcall`
are.

This file does not read `Walk.lean`.
-/

namespace Txbypass.Bound

/-- A place in memory. -/
inductive Loc where
  /-- The variable that `alloc a`, or the package-level variable `a`, is. -/
  | cell (a : Nat)
  /-- Field `i` of a place. -/
  | fld (l : Loc) (i : Nat)
  /-- Field `i` of `obj`. -/
  | objf (i : Nat)
  deriving DecidableEq, Repr

/-- Whether a place is inside `obj`. -/
def Loc.inObj : Loc → Bool
  | .cell _ => false
  | .fld l _ => l.inObj
  | .objf _ => true

/-- What a value or a place holds. -/
inductive Val where
  | obj
  | ptr (l : Loc)
  | junk
  deriving DecidableEq, Repr

/-- What a run knows at a point. -/
structure Mach where
  reg : Nat → Val
  mem : Loc → Val

/-- `obj` in `v`, each package-level variable at its place, and nothing else. -/
def Graph.init (g : Graph) (v : Nat) : Mach :=
  ⟨fun x => if x = v then .obj else if x ∈ g.globals then .ptr (.cell x) else .junk, fun _ => .junk⟩

def Mach.set (m : Mach) (x : Nat) (w : Val) : Mach := { m with reg := fun y => if y = x then w else m.reg y }

def Mach.put (m : Mach) (l : Loc) (w : Val) : Mach := { m with mem := fun k => if k = l then w else m.mem k }

/-- The address of field `i` of what `w` points to. -/
def fieldOf : Val → Nat → Val
  | .obj, i => .ptr (.objf i)
  | .ptr l, i => .ptr (.fld l i)
  | .junk, _ => .junk

/-- One step: instruction `ins`, with `c` choosing the operand that `other`
copies. -/
def Mach.exec1 (m : Mach) (ins : Instr) (c : Nat) : Mach :=
  match ins with
  | .field x f i => m.set f (fieldOf (m.reg x) i)
  | .store a x => match m.reg a with
    | .ptr l => m.put l (m.reg x)
    | _ => m
  | .load a x => m.set x (match m.reg a with
    | .ptr l => m.mem l
    | _ => .junk)
  | .alloc a => m.set a (.ptr (.cell a))
  | .close bs => bs.foldl (fun m p => m.set p.2 (m.reg p.1)) m
  | .other d ops => m.set d (match ops[c]? with
    | some y => m.reg y
    | none => .junk)
  | .debug _ => m
  | .call _ _ => m

/-- What a run knows after the steps `t`, each an instruction's index and a
choice. -/
def Graph.exec (g : Graph) (v : Nat) (t : List (Nat × Nat)) : Mach :=
  t.foldl (fun m s => m.exec1 (g.instrs.getD s.1 default) s.2) (g.init v)

/-- `w` leads to `obj`: it is `obj`, points into it, or points to a place
that leads to it. -/
inductive Mach.Reaches (m : Mach) : Val → Prop where
  | obj : m.Reaches .obj
  | inObj {l : Loc} : l.inObj = true → m.Reaches (.ptr l)
  | deref {l : Loc} : m.Reaches (m.mem l) → m.Reaches (.ptr l)

/-- Instruction `ins` uses `obj` when it runs at a point where the run knows
`m`. -/
def Graph.Uses (g : Graph) (m : Mach) : Instr → Prop
  | .load a _ => m.reg a = .obj ∨ ∃ l, m.reg a = .ptr l ∧ l.inObj = true
  | .call fn args => (∃ y ∈ fn :: args, m.Reaches (m.reg y)) ∧
      ¬ (args.head?.map m.reg = some .obj ∧ args.tail.any (fun y => decide (y ∈ g.txs)) = true)
  | _ => False

end Txbypass.Bound
