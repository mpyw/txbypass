import Lean.Data.Json
import Txbypass

/-!
The model as a program, for the differential tests in the Go packages. Each
line on stdin is a JSON object naming a function and its arguments. Each line
on stdout is that function's result, as JSON, or `{"error": …}`.
-/

open Lean (Json toJson)

namespace Region

open Txbypass.Region

def instrOf : String → Except String Instr
  | "begin" => .ok .begin
  | "ends" => .ok .ends
  | "store" => .ok .store
  | "requires" => .ok .requires
  | "exit" => .ok .exit
  | "other" => .ok .other
  | other => .error s!"unknown instruction {other}"

/-- The state at the entry: open in a body, closed in the begin's function,
with `err` holding another error. -/
def stateOf : String → Except String State
  | "open" => .ok (.opened false)
  | "closed" => .ok (.closed false false)
  | other => .error s!"unknown start {other}"

/-- The status of a state, as Go names it. -/
def stateName (s : State) : String :=
  match s.status with
  | .dead => "dead"
  | .opened => "open"
  | .closed => "closed"

def blockOf (j : Json) : Except String Block := do
  let failed ← match j.getObjVal? "failed" with
    | .ok Json.null => pure none
    | .ok v => some <$> v.getNat?
    | .error _ => pure none
  return { instrs := ← (← j.getObjValAs? (List String) "instrs").mapM instrOf
           succs := ← j.getObjValAs? (List Nat) "succs"
           preds := ← j.getObjValAs? (List Nat) "preds"
           failed }

/-- `region`: whether the graph passes `Graph.wf`, how many passes `solve`
made, and the state before each instruction of each block. `solve` is run on
a graph that fails the check too: the theorems say nothing of it, but the port
must still be Go's. -/
def answer (j : Json) : Except String Json := do
  let g : Graph := ⟨← (← j.getObjValAs? (List Json) "blocks").mapM blockOf⟩
  let start ← stateOf (← j.getObjValAs? String "start")
  match g.solve .real start with
  | none => throw "solve ran out of passes"
  | some (e, k) =>
    let states := (List.range g.n).map fun b =>
      (List.range (g.blk b).instrs.length).map fun i =>
        stateName (run ((g.blk b).instrs.take i) (e b))
    return Json.mkObj [("wf", toJson g.wf), ("passes", toJson k), ("at", toJson states)]

def exitOf : String → Except String Exit
  | "none" => .ok .none
  | "next" => .ok .next
  | "ret" => .ok .ret
  | "jump" => .ok .jump
  | other => .error s!"unknown exit {other}"

/-- `body`: for the body of a range over a function, as `{"blocks": [...],
"exits": [...]}` with blocks as for `region` and one exit per block, whether
it passes `Body.wf`, `endsIteration`, the state `InsideBody` gives before
each instruction, and `YieldGoesOn` of each block. -/
def bodyAnswer (j : Json) : Except String Json := do
  let g : Graph := ⟨← (← j.getObjValAs? (List Json) "blocks").mapM blockOf⟩
  let exits ← (← j.getObjValAs? (List String) "exits").mapM exitOf
  let bd : Body := ⟨g, exits⟩
  let states := (List.range g.n).map fun b =>
    (List.range (g.blk b).instrs.length).map fun i => stateName (bd.insideAt .real b i)
  return Json.mkObj [("wf", toJson bd.wf), ("endsIteration", toJson bd.endsIteration),
    ("at", toJson states),
    ("goesOn", toJson ((List.range g.n).map fun b => bd.goesOn .real b))]

end Region

namespace Memory

open Txbypass.Memory

def instrOf (j : Json) : Except String Instr := do
  let a ← j.getArr?
  let nat (i : Nat) : Except String Nat := (a.getD i Json.null).getNat?
  match ← (a.getD 0 Json.null).getStr? with
  | "store" => return .store (← nat 1) (← nat 2)
  | "load" => return .load (← nat 1) (← nat 2)
  | "other" => return .other
  | other => throw s!"unknown instruction {other}"

def blockOf (j : Json) : Except String Block := do
  return { instrs := ← (← j.getObjValAs? (List Json) "instrs").mapM instrOf
           succs := ← j.getObjValAs? (List Nat) "succs"
           preds := ← j.getObjValAs? (List Nat) "preds" }

/-- `stored`: for `{"blocks": [...], "acc": [...], "queries": [...]}`, with each
instruction one of `["store", a, v]`, `["load", a, v]` and `["other"]`,
whether the graph passes `Graph.wf`, and what `Stored` answers for each
value in `queries`. -/
def answer (j : Json) : Except String Json := do
  let g : Graph := ⟨← (← j.getObjValAs? (List Json) "blocks").mapM blockOf,
    ← j.getObjValAs? (List Nat) "acc"⟩
  let qs ← j.getObjValAs? (List Nat) "queries"
  let rs ← qs.mapM fun x => match g.stored .real x with
    | some r => pure r
    | none => throw "Stored ran out of fuel"
  return Json.mkObj [("wf", toJson g.wf), ("stored", toJson rs)]

end Memory

namespace Walk

open Txbypass.Handle

def nodeOf (j : Json) : Except String Node := do
  let a ← j.getArr?
  let kind ← (a.getD 0 Json.null).getStr?
  let nat (i : Nat) : Except String Nat := (a.getD i Json.null).getNat?
  match kind with
  | "root" => return .root
  | "copy" => return .copy (← nat 1)
  | "field" => return .field (← nat 1) (← nat 2)
  | "var" => return .var (← nat 1)
  | "phi" => return .phi (← (← (a.getD 1 Json.null).getArr?).toList.mapM (·.getNat?))
  | other => throw s!"unknown node {other}"

def pathJson (p : Path) : Json := toJson (p.base, p.fields)

/-- `walk`: for a graph of `handle.Of`, as `{"nodes": [...]}` with each node
one of `["root"]`, `["copy", x]`, `["field", x, i]`, `["var", x]` and
`["phi", [e, ...]]`, what the walk with its memory gives each value
(`walk`), what the rule gives it (`rule`), and whether the graph passes
`Graph.exact`. A handle is `[root, [field, ...]]`. -/
def answer (j : Json) : Except String Json := do
  let g : Graph := ⟨← (← j.getObjValAs? (List Json) "nodes").mapM nodeOf⟩
  let vs := List.range g.n
  return Json.mkObj [
    ("walk", Json.arr (vs.map (pathJson ∘ g.walk)).toArray),
    ("rule", Json.arr (vs.map (pathJson ∘ g.of)).toArray),
    ("exact", toJson g.exact)]

end Walk

namespace Closer

open Txbypass.Closer

def itemOf (j : Json) : Except String Item := do
  let a ← j.getArr?
  let keys (i : Nat) : Except String (List Nat) :=
    do (← (a.getD i Json.null).getArr?).toList.mapM (·.getNat?)
  match ← (a.getD 0 Json.null).getStr? with
  | "call" => return .call (← (a.getD 1 Json.null).getBool?) (← keys 2)
  | "closure" => return .closure (← keys 1) (← (a.getD 2 Json.null).getBool?)
  | other => throw s!"unknown item {other}"

/-- `closer`: for `{"bodies": [[item, ...], ...], "questions": [k, ...]}`,
with each item `["call", direct, [k, ...]]` or `["closure", [k, ...], away]`,
whether the program passes `Prog.wf`, and for each question in turn the
answer of `rootEnds`, then `order` and `settled`, how many passes its
fixpoint made (0 when the answer was known), and how many times
`rootEndsRead` has run in all so far (`reads`). -/
def answer (j : Json) : Except String Json := do
  let p : Prog := ⟨← (← j.getObjValAs? (List Json) "bodies").mapM fun b => do
    (← b.getArr?).toList.mapM itemOf⟩
  let qs ← j.getObjValAs? (List Nat) "questions"
  let (steps, _) ← qs.foldlM (init := (([] : List Json), St.init)) fun (acc, s) k => do
    let (b, s', np) ← match s.known k with
      | some b => pure (b, s, 0)
      | none => match p.solve .real (s.add k) with
        | some (s', np) => pure (s'.known k == some true, s', np)
        | none => throw "solve ran out of passes"
    let step := Json.mkObj [("answer", toJson b), ("order", toJson s'.order),
      ("settled", toJson s'.settled), ("passes", toJson np), ("reads", toJson s'.reads)]
    pure (acc ++ [step], s')
  return Json.mkObj [("wf", toJson p.wf), ("steps", Json.arr steps.toArray)]

end Closer

namespace MayHold

open Txbypass.Handle
open Txbypass.Closer

/-- Some run of `v` ends at a root that one of `txs` is, with no field: a
transaction with no field holds every field of it, and on a graph with no
variable a value has a run that ends at `r` when a path of operands leads to
`r`. -/
def runsHold (g : Graph) (txs : List Path) (v : Nat) : Bool :=
  (v :: g.reachSet v).any fun r =>
    g.node r == .root && txs.any fun t => t.base == r && t.fields.isEmpty

/-- `mayhold`: for `{"nodes": [...], "queries": [[v, [t, ...]], ...]}`, with
nodes as for `walk` and each transaction `t` a value whose handle is a root,
what `mayHold` answers for `v` and the handles of the `t`s, and whether some
run of `v` gives one of them (`runs`, read for a graph with no variable). -/
def answer (j : Json) : Except String Json := do
  let g : Graph := ⟨← (← j.getObjValAs? (List Json) "nodes").mapM Walk.nodeOf⟩
  let qs ← j.getObjValAs? (List (Nat × List Nat)) "queries"
  let rs := qs.map fun (v, ts) =>
    let txs := ts.map fun t => (⟨t, []⟩ : Path)
    Json.mkObj [("may", toJson (mayHold g .real txs v)), ("runs", toJson (runsHold g txs v))]
  return Json.mkObj [("exact", toJson g.exact), ("answers", Json.arr rs.toArray)]

end MayHold
namespace Bound

open Txbypass.Bound

def natsOf (j : Json) : Except String (List Nat) := do (← j.getArr?).toList.mapM (·.getNat?)

def instrOf (j : Json) : Except String Instr := do
  let a ← j.getArr?
  let nat (i : Nat) : Except String Nat := (a.getD i Json.null).getNat?
  match ← (a.getD 0 Json.null).getStr? with
  | "debug" => return .debug (← nat 1)
  | "call" => return .call (← nat 1) (← natsOf (a.getD 2 Json.null))
  | "field" => return .field (← nat 1) (← nat 2) (← nat 3)
  | "store" => return .store (← nat 1) (← nat 2)
  | "load" => return .load (← nat 1) (← nat 2)
  | "alloc" => return .alloc (← nat 1)
  | "close" => return .close (← (← (a.getD 1 Json.null).getArr?).toList.mapM fun p => do
      let q ← natsOf p
      match q with
      | [b, fv] => pure (b, fv)
      | _ => throw "a binding is not [address, free variable]")
  | "copy" => return .copy (← nat 1) (← nat 2)
  | "ext" => return .ext (← nat 1) (← nat 2) (← nat 3)
  | "other" => return .other (← nat 1) (← natsOf (a.getD 2 Json.null))
  | other => throw s!"unknown instruction {other}"

/-- A place read: a variable as its number, a field as `[s, i]`. -/
def placeJson : Place → Json
  | .var a => toJson a
  | .fld s i => toJson [s, i]

/-- `bound`: for `{"instrs": [...], "txs": [...], "globals": [...], "v": n}`,
with each instruction one of `["debug", x]`, `["call", fn, [arg, ...]]`,
`["field", x, f, i]`, `["store", a, x]`, `["load", a, x]`, `["alloc", a]`,
`["close", [[a, fv], ...]]`, `["copy", a, x]`, `["ext", x, f, i]` and
`["other", d, [op, ...]]`, whether the graph passes `Graph.wf` for `v`, and
the walk's `bound`, `only` and the places it read. -/
def answer (j : Json) : Except String Json := do
  let g : Graph := ⟨← (← j.getObjValAs? (List Json) "instrs").mapM instrOf,
    ← j.getObjValAs? (List Nat) "txs", ← j.getObjValAs? (List Nat) "globals"⟩
  let v ← j.getObjValAs? Nat "v"
  match g.walk .real v with
  | none => throw "the walk ran out of fuel"
  | some (b, o, seen) =>
    return Json.mkObj [("wf", toJson (g.wf v)),
      ("bound", toJson b), ("only", toJson o), ("seen", Json.arr (seen.map placeJson).toArray)]

end Bound

def answer (line : String) : Json :=
  let r : Except String Json := do
    let j ← Json.parse line
    match (← j.getObjValAs? String "fn") with
    | "region" => Region.answer j
    | "walk" => Walk.answer j
    | "body" => Region.bodyAnswer j
    | "stored" => Memory.answer j
    | "closer" => Closer.answer j
    | "mayhold" => MayHold.answer j
    | "bound" => Bound.answer j
    | other => throw s!"unknown function {other}"
  match r with
  | .ok v => v
  | .error e => Json.mkObj [("error", toJson e)]

partial def loop (stdin stdout : IO.FS.Stream) : IO Unit := do
  let line ← stdin.getLine
  if line.isEmpty then return
  let line := line.trimAscii.toString
  if line.isEmpty then loop stdin stdout else
  stdout.putStrLn (answer line).compress
  loop stdin stdout

def main : IO Unit := do
  loop (← IO.getStdin) (← IO.getStdout)
