import Txbypass.Memory.Complete
import Txbypass.Memory.Ends

/-!
# `Stored` is exact

`Graph.stored_iff`: on every graph that passes `Graph.wf`, loops included,
`Stored` answers yes exactly when `x` is accepted, or `x` is a load and every
run that reaches it finds its variable holding an accepted value
(`Graph.Holds`). And it answers on every such graph (`Graph.stored_ends`).
-/

namespace Txbypass.Memory

theorem Graph.stored_iff {g : Graph} (hwf : g.wf = true) (x : Nat) :
    g.stored .real x = some true ↔ g.Holds x := by
  refine ⟨stored_sound hwf, fun h => ?_⟩
  obtain ⟨r, hr⟩ := g.stored_ends hwf .real x
  cases r with
  | true => exact hr
  | false => exact absurd h (stored_complete hwf hr)

end Txbypass.Memory
