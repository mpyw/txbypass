/-!
# The keys that `txcloser` answers for

`txcloser.Closer` (`internal/txcloser/closer.go`) tells whether a helper ends
the transaction it is given. It answers for keys: a function, and the
parameter or free variable of it that holds the transaction (`closerKey`).
Here a key is a number, and this file is what `rootEndsRead` reads of the
key's function: one `Item` for each instruction that may end the root, in
the order of `fn.Blocks` and their instructions.

## What is a hypothesis

The items are what Go reads from the SSA, and the model does not read the
SSA. A key's items are taken as given:

* a call is `Item.call`: `direct` when it ends the root by itself (a declared
  end, an ending method called on the root, or a fact of another package),
  and the keys it gives the root to, in the order `callEnds` asks them: the
  arguments, then the variables bound by a literal it calls.
* a literal made in the function and used is `Item.closure`: the keys of its
  free variables bound to the root, and `away` when it is given to something
  other than a call of it, a defer or `t.Cleanup`.
* any other instruction ends nothing, and asks no key: it has no item.

`Prog.wf` checks that every key an item names exists.

## What a run is

A key ends when its function ends the root on some path, or gives it to a
key that ends: `Ends` is the chain of calls, from the key to a call that ends
the root by itself. This file does not read `Solve.lean`.
-/

namespace Txbypass.Closer

/-- What `rootEndsRead` reads of one instruction. -/
inductive Item where
  /-- A call (`callEnds`, `closer.go:126`). -/
  | call (direct : Bool) (keys : List Nat)
  /-- A literal made here and used (`closureGivenAway` with `helper`). -/
  | closure (keys : List Nat) (away : Bool)
  deriving DecidableEq, Repr

/-- The keys an item asks about. -/
def Item.keys : Item → List Nat
  | .call _ ks => ks
  | .closure ks _ => ks

/-- The keys, numbered from 0: key `k` has the items `bodies[k]`. -/
structure Prog where
  bodies : List (List Item)
  deriving DecidableEq, Repr

def Prog.n (p : Prog) : Nat := p.bodies.length

/-- The items of key `k`, none for a key out of range. -/
def Prog.body (p : Prog) (k : Nat) : List Item := p.bodies.getD k []

/-- Every key an item names exists. -/
def Prog.wf (p : Prog) : Bool :=
  (List.range p.n).all fun k => (p.body k).all fun it => it.keys.all (· < p.n)

/-- A run of key `k` that ends its root: a chain of calls from `k` to a call
that ends the root by itself. -/
inductive Prog.Ends (p : Prog) : Nat → Prop where
  | direct {k : Nat} {ks : List Nat} : .call true ks ∈ p.body k → Ends p k
  | call {k c : Nat} {d : Bool} {ks : List Nat} :
      .call d ks ∈ p.body k → c ∈ ks → Ends p c → Ends p k
  | closure {k c : Nat} {ks : List Nat} :
      .closure ks true ∈ p.body k → c ∈ ks → Ends p c → Ends p k

/-- Whether an item ends the root, when the keys of `X` end theirs. -/
def Prog.ItemEnds (X : Nat → Prop) : Item → Prop
  | .call d ks => d = true ∨ ∃ c ∈ ks, X c
  | .closure ks away => away = true ∧ ∃ c ∈ ks, X c

/-- The rule the fixpoint is of: a key ends when one of its items does. -/
def Prog.Step (p : Prog) (X : Nat → Prop) (k : Nat) : Prop := ∃ it ∈ p.body k, ItemEnds X it

/-- The runs are the least fixpoint of the rule: `Ends` is a fixpoint, and
every set of keys the rule keeps holds it. -/
theorem Prog.ends_lfp (p : Prog) :
    (∀ k, p.Ends k ↔ p.Step p.Ends k) ∧
      ∀ X : Nat → Prop, (∀ k, p.Step X k → X k) → ∀ k, p.Ends k → X k := by
  refine ⟨fun k => ⟨fun h => ?_, fun ⟨it, hit, h⟩ => ?_⟩, fun X hX k h => ?_⟩
  · cases h with
    | direct h => exact ⟨_, h, .inl rfl⟩
    | call h hc he => exact ⟨_, h, .inr ⟨_, hc, he⟩⟩
    | closure h hc he => exact ⟨_, h, rfl, _, hc, he⟩
  · cases it with
    | call d ks =>
      rcases h with rfl | ⟨c, hc, he⟩
      · exact .direct hit
      · exact .call hit hc he
    | closure ks away =>
      obtain ⟨rfl, c, hc, he⟩ := h
      exact .closure hit hc he
  · induction h with
    | direct h => exact hX _ ⟨_, h, .inl rfl⟩
    | call h hc _ ih => exact hX _ ⟨_, h, .inr ⟨_, hc, ih⟩⟩
    | closure h hc _ ih => exact hX _ ⟨_, h, rfl, _, hc, ih⟩

end Txbypass.Closer
