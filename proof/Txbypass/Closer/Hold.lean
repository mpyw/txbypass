import Txbypass.Handle.Rule

/-!
# The port of `mayHold`

`mayHoldF` is `(*Closer).mayHold` (`internal/txcloser/closer.go:336`) over
the value graph of `Handle/Model.lean`, with `Graph.of` for `paths.Of`. A
value may hold the transaction when its handle is stored where the
transaction is, or it is a φ-node that one of its edges gives the transaction
to, as `tx` after `tx, err = db.Begin()` in a loop that commits and begins
again (#112). A field of a φ-node is that field of each edge, as pop's
`tx.TX` (#252): `fs` is the fields the edges are read with. `seen` is the
φ-nodes already read. Go shares it across the edges of a φ-node, and so does
the port.

The recursion is on `fuel`, so that `decide` can run it. Each level adds a
φ-node to `seen`, so `g.n + 1` levels are enough. `MayHold.lean` holds the
theorems.
-/

namespace Txbypass.Closer

open Txbypass.Handle

/-- `Path.Stored` (`handle.go:559`): `p` is stored where `q` is, or in a
field of it. -/
def stored (p q : Path) : Bool := p.base == q.base && q.fields.isPrefixOf p.fields

/-- The rule at `main`, or one before it. -/
inductive HoldVariant where
  | real
  /-- Before #112: the handle alone, so a φ-node of two begins holds
  neither. -/
  | noPhi
  /-- Before #252: reads on only from a handle with no field, so a field of
  a φ-node of two begins holds neither. -/
  | noField
  deriving DecidableEq, Repr

/-- `mayHold` of `v` with the fields `fs` after its handle, with the φ-nodes
already read in `seen`, and at most `fuel` levels. It returns `seen` as the
edges after leave it. -/
def mayHoldF (g : Graph) (var : HoldVariant) (txs : List Path) :
    Nat → List Nat → List Nat → Nat → Bool × List Nat
  | 0, seen, _, _ => (false, seen)
  | f + 1, seen, fs, v =>
    let p := g.of v
    if txs.any (stored ⟨p.base, p.fields ++ fs⟩) then (true, seen)
    else if var = .noPhi then (false, seen)
    else
      match g.node p.base with
      | .phi es =>
        if (decide (var = .noField) && !p.fields.isEmpty) || decide (p.base ∈ seen) then
          (false, seen)
        else
          es.foldl (fun acc e => if acc.1 then acc else mayHoldF g var txs f acc.2 (p.fields ++ fs) e)
            (false, p.base :: seen)
      | _ => (false, seen)

/-- `within` (`closer.go:330`): `mayHold` with no φ-node read yet, and no
field after the value's handle. -/
def mayHold (g : Graph) (var : HoldVariant) (txs : List Path) (v : Nat) : Bool :=
  (mayHoldF g var txs (g.n + 1) [] [] v).1

end Txbypass.Closer
