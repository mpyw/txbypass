import Txbypass.Closer.MayHoldExact

/-!
# The value graphs where `mayHold` misses a run

| Graph | The rule | What goes wrong |
| --- | --- | --- |
| `twoBegins` | the handle alone (`HoldVariant.noPhi`, before #112) | a commit on a φ-node of two begins ends neither |
| `fieldOfTwoBegins` | reads on only from a handle with no field (`HoldVariant.noField`, before #252) | a commit on `tx.TX`, where `tx` is a φ-node of two begins, ends neither |

The second made pop's `tx.TX.Commit()`, in a loop that commits and begins
again, end nothing (#252).
-/

namespace Txbypass.Closer

open Txbypass.Handle

/-- `tx := begin(); …; tx = begin()`: values 0 and 1 are the two begins'
transactions, value 2 the φ-node of them. -/
def twoBegins : Graph := ⟨[.root, .root, .phi [0, 1]]⟩

theorem twoBegins_exact : twoBegins.exact = true := by decide

/-- Before #112, a commit on the φ-node ends neither begin's transaction,
though a run of it gives the first: the rest of the loop is reported. -/
theorem noPhi_misses :
    mayHold twoBegins .noPhi [⟨0, []⟩] 2 = false ∧
    mayHold twoBegins .real [⟨0, []⟩] 2 = true ∧
    Run twoBegins [] 2 0 [] :=
  ⟨by decide, by decide, .phi (es := [0, 1]) (by simp) rfl (by simp) (.root rfl)⟩

/-- pop's `tx.TX`, with `tx` a φ-node of two begins: value 3 selects field 7
of the φ-node. -/
def fieldOfTwoBegins : Graph := ⟨[.root, .root, .phi [0, 1], .field 2 7]⟩

theorem fieldOfTwoBegins_exact : fieldOfTwoBegins.exact = true := by decide

/-- Before #252, a commit on `tx.TX` ends neither begin's transaction, though
a run of it gives field 7 of the first, which is stored where that
transaction is. The rule at `main` ends it. -/
theorem noField_misses :
    mayHold fieldOfTwoBegins .noField [⟨0, []⟩] 3 = false ∧
    mayHold fieldOfTwoBegins .real [⟨0, []⟩] 3 = true ∧
    Run fieldOfTwoBegins [] 3 0 [7] ∧ stored ⟨0, [7]⟩ ⟨0, []⟩ = true :=
  ⟨by decide, by decide,
    .field (gs := []) (by simp) rfl (.phi (es := [0, 1]) (by simp) rfl (by simp) (.root rfl)),
    by decide⟩

end Txbypass.Closer
