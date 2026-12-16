import Txbypass.Closer.Model

/-!
# The port of `rootEnds` and `solve`

`Prog.ask` is `(*Closer).rootEnds` (`internal/txcloser/closer.go:261`) asked
from outside a fixpoint, and `Prog.solve` is `(*Closer).solve` (`:276`). `St`
is what the `Closer` keeps: `known`, `order` and `settled`. `reads` counts the
calls of `rootEndsRead`, for the bound on the time.

A key asked while solving (`St.peek`) answers what is known so far. A key
asked for the first time is added to `order` with the answer `false`, and the
pass that is running reads it too: the loop of `solve` reads `len(c.order)`
again at each step. A pass reads the keys from `settled` on, and skips a key
that is known to end. When a pass turns no key true, every key of `order` is
final, and `settled` moves to its end.

The Go loops have no bound. The port runs at most `p.n + |order| + 1` passes,
and as many steps in a pass, and `Prog.ask_exact` proves that the Go loops
stop within them on a `Prog.wf` program, so the two make the same passes.
-/

namespace Txbypass.Closer

/-- The rule at `main`, or one that the history or a slip would give.
`Counter.lean` has a program where each of the others is wrong or slow. -/
inductive Variant where
  /-- The rule at `main`. -/
  | real
  /-- A pass reads only the keys `order` had when it began. -/
  | snapshot
  /-- Each fixpoint reads every key from the first, as before #65 added
  `settled`. -/
  | fromStart
  deriving DecidableEq, Repr

/-- What the `Closer` keeps. -/
structure St where
  /-- `known`: the answer for each key asked about. -/
  known : Nat → Option Bool
  /-- `order`: the keys of `known`, in the order they were asked about. -/
  order : List Nat
  /-- `settled`: how many keys of `order` are final. -/
  settled : Nat
  /-- How many times `rootEndsRead` ran. -/
  reads : Nat

def St.init : St := ⟨fun _ => none, [], 0, 0⟩

/-- A key asked for the first time: `false`, at the end of `order`
(`closer.go:265`, `:266`). -/
def St.add (s : St) (k : Nat) : St :=
  { s with known := fun c => if c = k then some false else s.known c, order := s.order ++ [k] }

/-- A key found to end (`closer.go:283`). -/
def St.set (s : St) (k : Nat) : St :=
  { s with known := fun c => if c = k then some true else s.known c }

/-- `rootEnds` while solving: what is known, or `false` for a key it adds. -/
def St.peek (s : St) (k : Nat) : Bool × St :=
  match s.known k with
  | some b => (b, s)
  | none => (false, s.add k)

/-- The keys of one item, until one ends: the loops of `callEnds` over the
arguments and the bindings, and of `closureGivenAway` over the bindings. -/
def St.anyKey (s : St) : List Nat → Bool × St
  | [] => (false, s)
  | k :: ks =>
    match s.peek k with
    | (true, s') => (true, s')
    | (false, s') => s'.anyKey ks

/-- One item. A literal asks its keys, and ends the root only when it is
given away (`closer.go:333` to `:349`). -/
def St.item (s : St) : Item → Bool × St
  | .call d ks => if d then (true, s) else s.anyKey ks
  | .closure ks away =>
    match s.anyKey ks with
    | (b, s') => (b && away, s')

/-- `rootEndsRead` (`closer.go:293`): the items, until one ends the root. -/
def St.body (s : St) : List Item → Bool × St
  | [] => (false, s)
  | it :: its =>
    match s.item it with
    | (true, s') => (true, s')
    | (false, s') => s'.body its

/-- One step of a pass (`closer.go:281` to `:285`): a key known to end is
skipped, and any other is read. -/
def Prog.visit (p : Prog) (s : St) (k : Nat) : St × Bool :=
  if s.known k = some true then (s, false)
  else
    match ({ s with reads := s.reads + 1 }).body (p.body k) with
    | (true, s') => (s'.set k, true)
    | (false, s') => (s', false)

/-- The steps of a pass from position `i`, with at most `fuel` of them. `stop`
is the length of `order` when the pass began, which only `snapshot` reads.
`none` when the fuel runs out first. -/
def Prog.passFrom (p : Prog) (var : Variant) (stop : Nat) :
    Nat → Nat → St → Bool → Option (St × Bool)
  | 0, _, _, _ => none
  | fuel + 1, i, s, ch =>
    if i < (if var = .snapshot then stop else s.order.length) then
      match p.visit s (s.order.getD i 0) with
      | (s', c) => p.passFrom var stop fuel (i + 1) s' (ch || c)
    else some (s, ch)

/-- One pass of the `for changed` loop (`closer.go:279`). -/
def Prog.pass (p : Prog) (var : Variant) (s : St) : Option (St × Bool) :=
  p.passFrom var s.order.length (p.n + s.order.length + 1)
    (if var = .fromStart then 0 else s.settled) s false

/-- The passes, until one changes nothing, with at most `fuel` of them: the
state, and how many passes ran. -/
def Prog.loop (p : Prog) (var : Variant) : Nat → St → Option (St × Nat)
  | 0, _ => none
  | fuel + 1, s =>
    match p.pass var s with
    | none => none
    | some (s', true) => (p.loop var fuel s').map fun r => (r.1, r.2 + 1)
    | some (s', false) => some (s', 1)

/-- `solve` (`closer.go:276`): the passes, then every key is settled. -/
def Prog.solve (p : Prog) (var : Variant) (s : St) : Option (St × Nat) :=
  (p.loop var (p.n + s.order.length + 1) s).map fun r =>
    ({ r.1 with settled := r.1.order.length }, r.2)

/-- `rootEnds` asked from outside a fixpoint (`closer.go:261`): what is
known, or the answer of a new fixpoint. -/
def Prog.ask (p : Prog) (var : Variant) (s : St) (k : Nat) : Option (Bool × St) :=
  match s.known k with
  | some b => some (b, s)
  | none => (p.solve var (s.add k)).map fun r => (r.1.known k == some true, r.1)

/-- Questions asked one after another, in the order given. -/
def Prog.asks (p : Prog) (var : Variant) : St → List Nat → Option (List Bool × St)
  | s, [] => some ([], s)
  | s, k :: ks =>
    match p.ask var s k with
    | none => none
    | some (b, s') => (p.asks var s' ks).map fun r => (b :: r.1, r.2)

end Txbypass.Closer
