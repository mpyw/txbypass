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
are. It holds of what the receiver's fields hold too: `svc.Run(tx)`, with
`svc.m` holding `obj`, runs in the transaction as `m.CreateWithTx(tx)` does
(`Mach.Holds`, #258).

A struct value (`agg`) is a copy of the fields of the place it was loaded
from (`copy`). A store of one writes each field of the place stored to.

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

/-- What a value or a place holds. `agg fs` is a struct value, with `fs i`
its field `i` (#258). -/
inductive Val where
  | obj
  | ptr (l : Loc)
  | agg (fs : Nat → Val)
  | junk

/-- What a run knows at a point. -/
structure Mach where
  reg : Nat → Val
  mem : Loc → Val

/-- `obj` in `v`, each package-level variable at its place, and nothing else. -/
def Graph.init (g : Graph) (v : Nat) : Mach :=
  ⟨fun x => if x = v then .obj else if x ∈ g.globals then .ptr (.cell x) else .junk, fun _ => .junk⟩

def Mach.set (m : Mach) (x : Nat) (w : Val) : Mach := { m with reg := fun y => if y = x then w else m.reg y }

def Mach.put (m : Mach) (l : Loc) (w : Val) : Mach := { m with mem := fun k => if k = l then w else m.mem k }

/-- A struct value stored to `l`: each field of `l` gets the value's field. -/
def Mach.putFields (m : Mach) (l : Loc) (fs : Nat → Val) : Mach :=
  { m with mem := fun k => match k with
    | .fld l' i => if l' = l then fs i else m.mem k
    | _ => m.mem k }

/-- A store of `w` to `l`. -/
def Mach.write (m : Mach) (l : Loc) : Val → Mach
  | .agg fs => m.putFields l fs
  | w => m.put l w

/-- The address of field `i` of what `w` points to. -/
def fieldOf : Val → Nat → Val
  | .obj, i => .ptr (.objf i)
  | .ptr l, i => .ptr (.fld l i)
  | _, _ => .junk

/-- One step: instruction `ins`, with `c` choosing the operand that `other`
copies. -/
def Mach.exec1 (m : Mach) (ins : Instr) (c : Nat) : Mach :=
  match ins with
  | .field x f i => m.set f (fieldOf (m.reg x) i)
  | .store a x => match m.reg a with
    | .ptr l => m.write l (m.reg x)
    | _ => m
  | .load a x => m.set x (match m.reg a with
    | .ptr l => m.mem l
    | _ => .junk)
  | .alloc a => m.set a (.ptr (.cell a))
  | .close bs => bs.foldl (fun m p => m.set p.2 (m.reg p.1)) m
  | .copy a x => m.set x (match m.reg a with
    | .ptr l => .agg fun i => m.mem (.fld l i)
    | _ => .junk)
  | .ext x f i => m.set f (match m.reg x with
    | .agg fs => fs i
    | _ => .junk)
  | .other d ops => m.set d (match ops[c]? with
    | some y => m.reg y
    | none => .junk)
  | .debug _ => m
  | .call _ _ => m

/-- What a run knows after the steps `t`, each an instruction's index and a
choice. -/
def Graph.exec (g : Graph) (v : Nat) (t : List (Nat × Nat)) : Mach :=
  t.foldl (fun m s => m.exec1 (g.instrs.getD s.1 default) s.2) (g.init v)

/-- `w` leads to `obj`: it is `obj`, points into it, points to a place, or
a field of one, that leads to it, or is a struct with a field that does. -/
inductive Mach.Reaches (m : Mach) : Val → Prop where
  | obj : m.Reaches .obj
  | inObj {l : Loc} : l.inObj = true → m.Reaches (.ptr l)
  | deref {l : Loc} : m.Reaches (m.mem l) → m.Reaches (.ptr l)
  | fld {l : Loc} {i : Nat} : m.Reaches (m.mem (.fld l i)) → m.Reaches (.ptr l)
  | agg {fs : Nat → Val} {i : Nat} : m.Reaches (fs i) → m.Reaches (.agg fs)

/-- `w` is `obj`, or a struct, or a pointer to one, with a field that holds
`obj`: the receiver of a call given the transaction, as `m` in
`m.CreateWithTx(tx)` and `svc` in `svc.Run(tx)` (#258). -/
def Mach.Holds (m : Mach) (w : Val) : Prop :=
  w = .obj ∨ (∃ l i, w = .ptr l ∧ m.mem (.fld l i) = .obj) ∨ ∃ fs i, w = .agg fs ∧ fs i = .obj

/-- Instruction `ins` uses `obj` when it runs at a point where the run knows
`m`. -/
def Graph.Uses (g : Graph) (m : Mach) : Instr → Prop
  | .load a _ => m.reg a = .obj ∨ ∃ l, m.reg a = .ptr l ∧ l.inObj = true
  | .copy a _ => m.reg a = .obj ∨ ∃ l, m.reg a = .ptr l ∧ l.inObj = true
  | .call fn args => (∃ y ∈ fn :: args, m.Reaches (m.reg y)) ∧
      ¬ ((∃ r, args.head? = some r ∧ m.Holds (m.reg r)) ∧
        args.tail.any (fun y => decide (y ∈ g.txs)) = true)
  | _ => False

end Txbypass.Bound
