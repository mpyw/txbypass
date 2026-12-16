import Txbypass.Closer.Model

/-!
# The closer before #57

Before #57, `rootEnds` read a key by reading the keys it calls, recursively,
and stopped at a key still being read. `Prog.oldEnds` is that closer, with the
two ways it answered such a key. `Counter.lean` has a program where each is
wrong or slow.
-/

namespace Txbypass.Closer

/-- The closer before #57, with the two ways it answered a key still being
read. -/
inductive Old where
  /-- Before #41: a key is memoized `false` before its body is read, so a key
  that calls it back takes that answer for good. -/
  | memoFalse
  /-- #41: an answer `false` that met a key still being read is not kept,
  and is read again the next time it is asked. -/
  | rewalk
  deriving DecidableEq, Repr

/-- What the old closer keeps: its memo, and how many times it read a key's
function. -/
structure OldSt where
  memo : Nat → Option Bool
  reads : Nat

/-- `rootEnds` before #57: the answer, the keys still being read that it met,
and the state. `stack` holds the keys being read. -/
def Prog.oldEnds (p : Prog) (o : Old) : Nat → List Nat → Nat → OldSt → Bool × List Nat × OldSt
  | 0, _, _, s => (false, [], s)
  | f + 1, stack, k, s =>
    match s.memo k with
    | some b => (b, [], s)
    | none =>
      if k ∈ stack then (false, [k], s)
      else
        let s := { memo := fun c => if o = .memoFalse ∧ c = k then some false else s.memo c,
                   reads := s.reads + 1 }
        -- The keys of an item, until one ends, as `anyKey`.
        let keys : List Nat → Bool × List Nat × OldSt → Bool × List Nat × OldSt :=
          fun ks acc => ks.foldl (fun acc c =>
            if acc.1 then acc
            else
              let r := p.oldEnds o f (k :: stack) c acc.2.2
              (r.1, acc.2.1 ++ r.2.1, r.2.2)) acc
        let r := (p.body k).foldl (fun acc it =>
          if acc.1 then acc
          else
            match it with
            | .call d ks => if d then (true, acc.2) else keys ks acc
            | .closure ks away =>
              let r := keys ks acc
              (r.1 && away, r.2)) (false, [], s)
        let met := r.2.1.filter (· ≠ k)
        let mark (b : Bool) (s : OldSt) : OldSt :=
          { s with memo := fun c => if c = k then some b else s.memo c }
        if r.1 then (true, [], mark true r.2.2)
        else if met.isEmpty then (false, [], mark false r.2.2)
        else (false, met, r.2.2)

/-- Questions to the old closer, one after another: the answers, and how many
reads they took. -/
def Prog.oldAsks (p : Prog) (o : Old) (qs : List Nat) : List Bool × Nat :=
  let r := qs.foldl (fun acc k =>
    let r := p.oldEnds o (p.n + 1) [] k acc.2
    (acc.1 ++ [r.1], r.2.2)) ([], ⟨fun _ => none, 0⟩)
  (r.1, r.2.reads)

end Txbypass.Closer
