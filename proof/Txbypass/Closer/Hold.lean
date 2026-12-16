import Txbypass.Handle.Rule

/-!
# The port of `mayHold`

`mayHoldF` is `(*Closer).mayHold` (`internal/txcloser/closer.go:375`) over
the value graph of `Handle/Model.lean`, with `Graph.of` for `paths.Of`. A
value may hold the transaction when its handle is stored where the
transaction is, or it is a φ-node, with no field, that one of its edges gives
the transaction to, as `tx` after `tx, err = db.Begin()` in a loop that
commits and begins again (#112). `seen` is the φ-nodes already read. Go
shares it across the edges of a φ-node, and so does the port.

The recursion is on `fuel`, so that `decide` can run it. Each level adds a
φ-node to `seen`, so `g.n + 1` levels are enough. `MayHold.lean` holds the
theorems.
-/

namespace Txbypass.Closer

open Txbypass.Handle

/-- `Path.Stored` (`handle.go:559`): `p` is stored where `q` is, or in a
field of it. -/
def stored (p q : Path) : Bool := p.base == q.base && q.fields.isPrefixOf p.fields

/-- The rule at `main`, or the one before #112. -/
inductive HoldVariant where
  | real
  /-- Before #112: the handle alone, so a φ-node of two begins holds
  neither. -/
  | noPhi
  deriving DecidableEq, Repr

/-- `mayHold`, with the φ-nodes already read in `seen`, and at most `fuel`
levels. It returns `seen` as the edges after leave it. -/
def mayHoldF (g : Graph) (var : HoldVariant) (txs : List Path) :
    Nat → List Nat → Nat → Bool × List Nat
  | 0, seen, _ => (false, seen)
  | f + 1, seen, v =>
    let p := g.of v
    if txs.any (stored p) then (true, seen)
    else if var = .noPhi then (false, seen)
    else
      match g.node p.base with
      | .phi es =>
        if !p.fields.isEmpty || decide (p.base ∈ seen) then (false, seen)
        else
          es.foldl (fun acc e => if acc.1 then acc else mayHoldF g var txs f acc.2 e)
            (false, p.base :: seen)
      | _ => (false, seen)

/-- `within` (`closer.go:370`): `mayHold` with no φ-node read yet. -/
def mayHold (g : Graph) (var : HoldVariant) (txs : List Path) (v : Nat) : Bool :=
  (mayHoldF g var txs (g.n + 1) [] v).1

end Txbypass.Closer
