---
name: lean-proofs
description: "Write or change the Lean proofs in txbypass's proof/ directory, or port a Go rule to Lean. Read before adding a theorem, changing a definition under proof/Txbypass, changing internal/handle/handle.go, reviewing a PR that changes proof/, or answering whether the proofs are enough."
---

# Proofs that carry weight

`proof/verify.sh` checks the mechanics: every file is imported and built, no escape hatch such as `sorry`, `axiom`, `native_decide`, or `implemented_by` is used, and every theorem rests on the standard axioms only. This skill covers what no script can judge, which is whether a theorem says anything. The roadmap is #235. Read it for what is proved, and what is not yet.

## What is proved, and what is not

The slice in `proof/Txbypass/Handle/` is `handle.Of` (`internal/handle/handle.go`, specified in `design/rules.md`, "Handles").

| File | Holds |
| --- | --- |
| `Model.lean` | The values: roots, copies, field selections, variables with one store, φ-nodes. `Graph.wf` and `Graph.exact`, the decidable checks that the theorems assume |
| `Rule.lean` | The port of `of` and `samePhi`, without what `Paths` remembers. `Variant` holds the two rules that the history rejected (#97, #113) |
| `Run.lean` | What a run of a value gives, apart from the rule. A run may stop at the values of a set `W` |
| `Wf.lean` | What each check of `Model.lean` gives the proofs |
| `Sound.lean` | `Graph.of_sound`: every run is a run of the root `of` names, followed by its fields. `Graph.handle_sound` |
| `Scan.lean`, `Complete.lean`, `Spec.lean`, `Exact.lean` | The tools of the completeness proof, and `Graph.ofF_spec`, which says what `of` answers for any way |
| `Theorems.lean` | `Graph.of_complete`: when every run gives one handle, `of` gives it. `Graph.of_silent`: when `of` answers a φ-node, two runs give two handles |
| `Counter.lean` | A graph for each rejected rule (#85, #97, #113, #236, #237) |
| `Walk.lean` | The walk of `Of` with its memory (`phis`, `leans`, `low`), on a bound above a measure, so it ends on every graph. `Memo` holds the ways of reusing an answer |
| `WalkRule.lean` | `Graph.walk_none`: the walk that reuses no answer is the rule of `Rule.lean` |
| `Route.lean`, `Point.lean`, `LiftPoint.lean`, `JoinPoint.lean` | Every route passes a last common point. The scan either finds it or returns to an active ancestor |
| `Cache.lean`, `WalkPoint.lean`, `WalkExact.lean` | The lowlink bounds the active ancestors (#269). On exact graphs `Graph.walk_own` and `Graph.walk_eq` give equality with the rule even at a mixed phi |
| `WalkCounter.lean` | A graph for each wrong way to reuse an answer. `depthOnly_off_rule`: reused while only the φ-node it leans on stays at its depth, as before #241, an answer makes two φ-nodes one handle, where the rule and the walk at `main` keep them apart |

The slice in `proof/Txbypass/Region/` is `region.solve` (`internal/region/region.go`).

| File | Holds |
| --- | --- |
| `Model.lean` | Blocks, edges, the begin, ends, a store of another error in `err`, a call that requires it set, `exit` (the `Panic` after a call that never returns), the failed edge of `err != nil`. `State`: dead, or open or closed with whether `err` holds the begin's error on every path (and on every closed path). `Graph.wf`, the decidable shape of the SSA |
| `Solve.lean` | The port of `solve`: passes over `Blocks[1:]` from `dead`, and the state before each instruction. `Variant` holds the rules without a guard |
| `Path.lean` | What a path from the entry is, the run on it (`Run.after`), `Takes` (no check on it sees the begin's error set) and `Opens`, apart from the rule |
| `Ends.lean` | `Graph.solve_ends`: at most `4 * (n - 1) + 1` passes, for any graph |
| `Exact.lean` | `Graph.inside_iff`, `Graph.closed_iff` and `Graph.dead_iff`: open, closed and dead exactly as on the paths from the entry that take part. The proof goes through the state of a set of runs (`absOf`, `step_absOf`) |
| `Counter.lean` | A graph for each guard: open on some path, the failed edge, the failed edge for each path (#261), the paths left open after a closed path drops, the start state `dead`, a call that never returns |
| `Body.lean` | The body of a range over a function: the way out each return takes (`Exit`), the ports of `InsideBody`, `endsIteration`, `YieldGoesOn` and the closer's `yieldEnds`, and the runs of the loop |
| `BodyExact.lean` | `Body.inside_iff`: `InsideBody` is exact against the runs of the loop. `Body.yieldEnds_iff`: `yieldEnds` is exact against the runs after which the function goes on (the iterator stops, a `break`, a `goto`) |
| `BodyCounter.lean` | A body for each wrong rule: no second solve, a use read at the closure (#109), every end counted (#98), a `break` read as a `return` (#110, #123), and the run a helper must count (#111) |

The slice in `proof/Txbypass/Memory/` is `region.Stored` and `program.LastStored`: errors in memory.

| File | Holds |
| --- | --- |
| `Model.lean` | Stores, loads and edges. `Graph.wf`: dual edges, every block reached from a block with no predecessor, one load per value, and a stored load before its store on every path (dominance, checked as a certificate) |
| `Stored.lean` | The port of `loaded` and `LastStored`, with the seen loads and blocks passed along. `Variant` holds the rules without a guard |
| `Run.lean` | What a run is, apart from the rule: memory and loads that know whether their value is accepted. `Graph.Holds` |
| `Closed.lean`, `Sound.lean` | A yes leaves a closed set of loads and block ends, and a closed set holds on every run (`Graph.stored_sound`) |
| `Complete.lean` | A no has a run where the load reads another value (`Graph.stored_complete`) |
| `Ends.lean` | `Graph.stored_ends`: `Graph.fuel` is enough on every graph |
| `Exact.lean` | `Graph.stored_iff` |
| `Counter.lean` | A graph for each guard: the walk to the predecessors (#26), the entry holds nothing (#45), a block met again, a load met again |

The slice in `proof/Txbypass/Closer/` is `txcloser`: `rootEnds`, `solve` and `mayHold` (`internal/txcloser/closer.go`).

| File | Holds |
| --- | --- |
| `Model.lean` | Keys and their items: a call (ends the root by itself, and the keys it gives the root to), a literal made and used (its keys, and whether it is given away). `Prog.wf`. `Prog.Ends`, the runs: a chain of calls to one that ends the root |
| `Solve.lean` | The port of `rootEnds` and `solve`: `known`, `order`, `settled`, keys added while a pass runs, and a count of reads, which the differential test holds to the count in Go. `Variant` holds a pass that reads only the keys it began with, and a fixpoint that reads every key (#65) |
| `Read.lean`, `Exact.lean` | What one read does, and `Prog.asks_exact`: for every order of questions, every answer is the runs'. `Prog.ends_lfp`: the runs are the least fixpoint |
| `Cost.lean` | `Prog.asks_reads`: at most `(E + 1) · K` reads |
| `Old.lean`, `Counter.lean` | The closer before #57, with the rules of #25 and #41, and a program for each rejected rule (#25, #44, #65, the snapshot pass) |
| `Hold.lean`, `MayHold.lean`, `MayHoldExact.lean` | The port of `mayHold` over the value graph of `Handle/`. `mayHold_sound` (a yes is a run), `mayHold_complete` (`seen` loses nothing), `mayHold_two_begins` (#112), `mayHold_field_of_two_begins` (#252) |
| `MayHoldCounter.lean` | The rule before #112 on a φ-node of two begins, and the rule before #252 on a field of one |

The slice in `proof/Txbypass/Bound/` is `scopeOnlyBound` and `scopeVarBound`: values built on the handle.

| File | Holds |
| --- | --- |
| `Model.lean` | Instructions with their operands and the value each defines, flat: the walk reads no blocks. `Graph.refs` is `Referrers()`, none for a package-level variable. `Graph.wf`: one definition per value, one binding per free variable |
| `Walk.lean` | The port of `scopeOnlyBound` and `scopeVarBound`, with `seen` passed along. `Variant` holds the rules without a guard |
| `Run.lean` | What a run is, apart from the walk: any sequence of the instructions, with places, pointers and the value `obj`. `Graph.Uses` |
| `Ends.lean` | `Graph.bound_ends`: `Graph.fuel` is enough on every graph |
| `Closed.lean` | A yes leaves the variables it read closed: each referrer passes (`Graph.walk_closed`) |
| `Facts.lean`, `Sound.lean`, `Holds.lean` | `Graph.walk_plain`: each variable the walk read has no name it did not read. `Graph.Inv`, kept by every step, and `Graph.bound_sound`: a bound value has no use on any run |
| `Counter.lean` | A graph for each guard: `seen` (#208), every use (#209), a field only written, a variable met again; and one for each name of a variable the rule of #210 did not read (#250, #251) |

The walk inside `allocStores` (#63) and the check of a stale load (`internal/handle/stale.go`, #257) are outside the model. The check is reachability in one function's graph, so property tests hold it to the paths and runs of generated functions (`internal/handle/stale_property_test.go`). The oracle (step 9) checks the analyzer against runs.

## Prove both directions

`of_sound` says an answer is true of every run. `of_complete` says a handle that every run gives is found. A rule that answers "no handle" every time passes the first, so the second is the one that keeps the rule useful. Both are stated for any way `W`, since the answer for a φ-node is read from the answers of its edges with the φ-node on the way.

## Do not hide the risk in a hypothesis

A theorem is only as good as its hypotheses. `Graph.wf` and `Graph.exact` have clauses that cost something:

* `Graph.fieldFree`: no field is selected inside a loop. Only completeness needs it: across such a field `of` takes no edge for one that comes back, so it may be silent. Soundness holds on every graph. The rule before #236 skipped those edges too, and was wrong (`field_loop_unsound`).
* `Graph.live`: every value has a run. A φ-node whose edges only come back around itself has none.

Each clause has a graph in `Counter.lean`. When the proof finds a graph where the Go code disagrees with a true statement, that is a bug of the Go code. File an issue with a reproducer, and say so in the doc comment. Do not weaken the statement until it passes.

## Pair a guard with its counterexample

A guard of the rule, such as skipping an edge that comes back to a φ-node still on the way, also gets a graph where the rule without it fails. `Variant` holds the rule without the guard, and `Counter.lean` runs both on the graph of the issue. A new guard gets its counterexample, and a new rule gets a theorem that says what it covers.

## Make well-formedness decidable

A predicate that a generated graph must meet is a risk when nothing checks it. `Graph.wf` and `Graph.exact` are `Bool`s, and `decide` runs them on the graphs of `Counter.lean`. The generator of roadmap step 8 must check each graph it makes against them.

## Model what the run does, apart from the rule

A theorem compares two definitions: what the rule answers, and what a run gives. `Run.lean` does not read `Rule.lean`. A run built from the rule's own steps agrees with the rule by construction, so soundness would prove nothing.

## Seed a bug

Each patch in `mutants/` seeds one bug, and mutpatch requires its `Check` to fail. A bug in the Lean model has `Check: ./proof/verify.sh`, and a `Build` trailer that builds the edited module. So a theorem catches the bug, and not a syntax error. A bug in the Go code must compile, and the differential test must fail. A bug that does not build is `BROKEN`. A new definition that a theorem depends on gets a mutant. Do not change a ported definition to make a proof easier. Prove a lemma about it.

## When the Go code changes

If a PR changes `internal/handle/handle.go`, change the port (`Rule.lean`) in the same PR, then rerun `./proof/verify.sh`. A change that makes a theorem false is a bug in the change or in the theorem. Find which, and say so in the PR.

## What Lean can't reach

Lean proves facts about the model. Whether the model matches the code is settled by a differential test. `TestSolveAgreesWithLean` (`internal/region/region_lean_test.go`, tag `leanmodel`) builds the real SSA of generated functions, runs `solve`, and compares the state before every instruction with `txbypassmodel`, the model built from `proof/Main.lean`. It needs `TXBYPASS_LEAN_MODEL` set to that binary. `TestStoredAgreesWithLean` and `TestBodyAgreesWithLean` (`internal/region/`) hold `Stored` on every load, and `InsideBody`, `endsIteration` and `YieldGoesOn` on every body, to their ports. The body test reads each way out from marks in the source, not from the jump variable. `TestWalkAgreesWithLean` (`internal/handle/walk_lean_test.go`) lays generated graphs onto SSA values and holds `Of` to the walk of `Walk.lean`. `TestBoundAgreesWithLean` (`internal/bound_lean_test.go`) holds `scopeOnlyBound` to the port of `Bound/Walk.lean` on every value built on the handle in generated functions. On the graphs that pass `Graph.exact`, it also holds `Of` to the rule. `TestAnalyzerAgreesWithLean` (`analyzer_lean_test.go`) runs the whole analyzer on generated packages and holds every use of a handle to the per-component models, composed in the test from layouts the generator writes. Its mutants are bugs in the code that joins the components. `TestAnalyzerAgreesWithRuns` (`oracle_lean_test.go`) is the oracle: it builds the generated functions on stub handles (`testdata/oracle/rt`), runs each for every choice up to a budget, and holds every answer to the runs, with exact ceilings for open bugs and for silences by design. It reaches what the models leave out: variables in memory, fields, methods that return their receiver, literals and repositories. Its mutants are bugs that no differential test sees. The rest of the handle port is read against the Go by hand: each definition cites its Go line. Whether the model of SSA matches `go/ssa` is settled by nothing. The model states what it takes of the builder in the header of `Model.lean`. When someone asks whether the proofs are enough, answer for each link, and say which link covers each claim.

## Running it

```sh
cd proof && lake build   # the proofs
./proof/verify.sh        # the escape scan, the build, the axioms
mise x -- mutpatch       # each bug in mutants/ must be caught
go test -tags leanmodel -run TestWalkAgreesWithLean ./internal/handle  # with TXBYPASS_LEAN_MODEL set
```

`lean-toolchain` pins the Lean version, which elan installs on first use. A new theorem needs a line in `proof/Axioms.lean`: `verify.sh` fails until `./proof/theorems.sh` is run into it, after `import Txbypass`. `theorems.sh` lists a line that starts with `theorem`, so a line of a doc comment must not.
