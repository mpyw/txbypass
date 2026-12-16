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
  | "exit" => .ok .exit
  | "other" => .ok .other
  | other => .error s!"unknown instruction {other}"

def stateOf : String → Except String State
  | "dead" => .ok .dead
  | "open" => .ok .opened
  | "closed" => .ok .closed
  | other => .error s!"unknown state {other}"

def stateName : State → String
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

def answer (line : String) : Json :=
  let r : Except String Json := do
    let j ← Json.parse line
    match (← j.getObjValAs? String "fn") with
    | "region" => Region.answer j
    | "walk" => Walk.answer j
    | "body" => Region.bodyAnswer j
    | "stored" => Memory.answer j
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
