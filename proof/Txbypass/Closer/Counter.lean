import Txbypass.Closer.Cost

/-!
# The programs where a rejected closer is wrong or slow

Before #57, `rootEnds` read a key by reading the keys it calls, recursively,
and stopped at a key still being read. `Prog.oldAsk` is that closer, with the
two ways it answered such a key. Each rule below has a program here where it
is wrong, or reads more than `Prog.asks_reads` allows.

| Program | The rule | What goes wrong |
| --- | --- | --- |
| `pairCommitLast` | a key still being read is memoized `false` (`Old.memoFalse`, #25) | asked in one order, `a` ends nothing, though it gives the transaction to `b`, which commits |
| `ring5` | an answer that met a key still being read is not kept (`Old.rewalk`, #41) | 65 reads for 5 keys that call each other, where the bound is 5 (#44) |
| `independent4` | each fixpoint reads every key from the first (`Variant.fromStart`) | 10 reads for 4 keys asked one at a time, where the bound is 4 (#65) |
| `callsLater` | a pass reads only the keys it had when it began (`Variant.snapshot`) | `a` ends nothing, though it calls `b`, which commits |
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

/-! ### #25: a key still being read is memoized `false` -/

/-- `a` (key 0) calls `b`; `b` (key 1) calls `a`, then commits. -/
def pairCommitLast : Prog := ⟨[[.call false [1]], [.call false [0], .call true []]]⟩

theorem pairCommitLast_wf : pairCommitLast.wf = true := by decide

/-- `a` gives the transaction to `b`, which commits. -/
theorem pairCommitLast_ends : pairCommitLast.Ends 0 :=
  .call (c := 1) (d := false) (ks := [1]) (by decide) (by decide) (.direct (ks := []) (by decide))

/-- Asked about `b` first, the closer of #25 says `a` ends nothing, and asked
about `a` first it says `a` ends: the answer depends on the order. -/
theorem memoFalse_order :
    (pairCommitLast.oldAsks .memoFalse [1, 0]).1 = [true, false] ∧
    (pairCommitLast.oldAsks .memoFalse [0, 1]).1 = [true, true] := by decide

/-! ### #44: an answer that met a key still being read is not kept -/

/-- Five keys that each give the transaction to the other four, and none
ends it. -/
def ring5 : Prog :=
  ⟨(List.range 5).map fun k => ((List.range 5).filter (· ≠ k)).map fun c => .call false [c]⟩

theorem ring5_wf : ring5.wf = true := by decide

/-- The closer of #41 reads 65 times to answer one question about `ring5`,
where `Prog.asks_reads` bounds the closer at `main` by `(0 + 1) · 5`. -/
theorem rewalk_slow :
    (ring5.oldAsks .rewalk [0]).2 = 65 ∧
    (ring5.asks .real St.init [0]).map (·.2.reads) = some 5 := by decide

/-! ### #65: each fixpoint reads every key -/

/-- Four keys that end nothing and call nothing. -/
def independent4 : Prog := ⟨[[], [], [], []]⟩

/-- Asked one at a time, the keys take 1 + 2 + 3 + 4 reads when each
fixpoint reads every key from the first, and 4 at `main`. -/
theorem fromStart_slow :
    (independent4.asks .fromStart St.init [0, 1, 2, 3]).map (·.2.reads) = some 10 ∧
    (independent4.asks .real St.init [0, 1, 2, 3]).map (·.2.reads) = some 4 := by decide

/-! ### A key added while a pass runs -/

/-- `a` (key 0) calls `b`; `b` (key 1) commits. -/
def callsLater : Prog := ⟨[[.call false [1]], [.call true []]]⟩

theorem callsLater_wf : callsLater.wf = true := by decide

/-- A pass that reads only the keys it began with adds `b` and never reads it:
`a` is found to end nothing, though it has a run that ends the root. -/
theorem snapshot_wrong :
    (callsLater.asks .snapshot St.init [0]).map (·.1) = some [false] ∧ callsLater.Ends 0 :=
  ⟨by decide, .call (c := 1) (d := false) (ks := [1]) (by decide) (by decide) (.direct (ks := []) (by decide))⟩

end Txbypass.Closer
