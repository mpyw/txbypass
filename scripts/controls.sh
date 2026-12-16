#!/usr/bin/env bash
# Seeds known bugs one at a time and requires a check to catch each one.
# A check that still passes with its bug seeded proves nothing, so this
# fails when one does, or when a bug no longer applies to the code.
#
# A bug in the Lean model, under proof/Txbypass, must build, so that
# ./proof/verify.sh fails because a theorem is false of it, and not because
# the file has a syntax error. A bug in the Go code must compile, so that the
# differential test catches it, and not the compiler. Each control edits a
# file in place, so run it in a checkout of your own, and keep the tree
# clean: the file is restored from a backup, not from git.

set -uo pipefail
cd "$(dirname "$0")/.."

failed=0

# TXBYPASS_CONTROLS_SHARD=k/n runs only the controls whose place in this file
# is k modulo n, counting from 1, so n runs, one per k, run each control
# once. Each control edits a file in place, so shards run in parallel only
# in checkouts of their own, as CI's jobs are. Unset, all run.
shard=${TXBYPASS_CONTROLS_SHARD:-1/1}
if ! [[ $shard =~ ^([1-9][0-9]*)/([1-9][0-9]*)$ ]] || [ "${BASH_REMATCH[1]}" -gt "${BASH_REMATCH[2]}" ]; then
    echo "TXBYPASS_CONTROLS_SHARD is $shard, not k/n with 1 <= k <= n, such as 2/4" >&2
    exit 2
fi
shard_k=${BASH_REMATCH[1]} shard_n=${BASH_REMATCH[2]}
# TXBYPASS_CONTROLS_FILTER is a regular expression on the names of the
# controls. Only the controls it matches run.
filter=${TXBYPASS_CONTROLS_FILTER:-}
place=0 ran=0
baselined=""
# The differential tests run the model that proof/ builds.
export TXBYPASS_LEAN_MODEL=${TXBYPASS_LEAN_MODEL:-$PWD/proof/.lake/build/bin/txbypassmodel}
rebuild_model() { (cd proof && lake build txbypassmodel >/dev/null 2>&1); }

# control <name> <file> <perl substitution> <command that must fail>
#
# The command must pass before the bug, and fail with it. The file with the
# bug must build by itself, so that the command fails on a theorem.
control() {
    place=$((place + 1))
    if [ $(((place - 1) % shard_n + 1)) -ne "$shard_k" ]; then
        return
    fi
    if [ -n "$filter" ] && ! [[ $1 =~ $filter ]]; then
        return
    fi
    ran=$((ran + 1))
    local name="$1" file="$2" subst="$3"
    shift 3
    if [ ! -f "$file" ]; then
        echo "BROKEN $name: no file $file"
        failed=1
        return
    fi
    # A command that fails on the unmodified tree would catch every bug, so
    # each distinct command must first pass with none seeded.
    if ! grep -qxF -- "$*" <<<"$baselined"; then
        if ! "$@" >/dev/null 2>&1; then
            echo "BROKEN $name: the check fails with no bug seeded"
            failed=1
            return
        fi
        baselined+="$*"$'\n'
    fi
    local backup module
    backup=$(mktemp)
    cp "$file" "$backup"
    module=$(sed -e 's|^proof/||' -e 's|/|.|g' -e 's|\.lean$||' <<<"$file")
    perl -0pi -e "$subst" "$file"
    if cmp -s "$file" "$backup"; then
        echo "INCONCLUSIVE $name: the bug no longer applies to $file"
        failed=1
    elif [[ $file == proof/* ]] && ! (cd proof && lake build "$module" >/dev/null 2>&1); then
        echo "BROKEN $name: $module doesn't build with the bug, so lake build catches it, not a theorem"
        failed=1
    elif [[ $file == *.go ]] && ! go test -tags leanmodel -c -o /dev/null "./$(dirname "$file")" >/dev/null 2>&1; then
        echo "BROKEN $name: the code doesn't compile with the bug, so the compiler catches it, not the check"
        failed=1
    elif "$@" >/dev/null 2>&1; then
        echo "MISSED $name: the check passed with the bug seeded"
        failed=1
    else
        echo "caught $name"
    fi
    cp "$backup" "$file"
    rm -f "$backup"
    # verify.sh builds txbypassmodel too, so a bug seeded in proof/ stays in
    # the model until it is built again, and a later differential test would
    # run it.
    if [[ $file == proof/* ]] && ! rebuild_model; then
        echo "BROKEN $name: the Lean model doesn't build once $file is restored"
        failed=1
    fi
}

# The rule of handle.Of, ported in proof/Txbypass/Handle/Rule.lean. Each bug
# is a plausible slip in internal/handle/handle.go. The proofs hold for any
# model of the SSA that passes Graph.wf, but a theorem about the rule is false
# of a rule with a bug.
control "a field selection forgets its field" proof/Txbypass/Handle/Rule.lean \
    's/\| \.field x i => \(g\.ofF var f way x\)\.with i/| .field x i => g.ofF var f way x/' \
    ./proof/verify.sh
control "two edges that differ do not end the loop of samePhi" proof/Txbypass/Handle/Rule.lean \
    's/if p = q then some \(some q, s\.2\) else none/some (some q, s.2)/' \
    ./proof/verify.sh
control "an edge comes back to a φ-node that is not on the way" proof/Txbypass/Handle/Rule.lean \
    's/ && decide \(q\.base ∈ way\)//' \
    ./proof/verify.sh
control "an edge that selects a field comes back too" proof/Txbypass/Handle/Rule.lean \
    's/g\.isPhi q\.base && q\.fields\.isEmpty && decide/g.isPhi q.base \&\& decide/' \
    ./proof/verify.sh
control "a φ-node whose every edge comes back is the innermost φ-node it comes back to" proof/Txbypass/Handle/Rule.lean \
    's/way\.idxOf b\.base < way\.idxOf q\.base/way.idxOf q.base < way.idxOf b.base/' \
    ./proof/verify.sh
control "a variable that is met again is read again" proof/Txbypass/Handle/Rule.lean \
    's/\| \.var x => if v ∈ way then/| .var x => if false then/' \
    ./proof/verify.sh
control "the rule of #97 is the rule that fixed it" proof/Txbypass/Handle/Rule.lean \
    's/\| \.selfOnly => q\.base == v && q\.fields\.isEmpty/| .selfOnly => g.isPhi q.base \&\& q.fields.isEmpty \&\& decide (q.base ∈ way)/' \
    ./proof/verify.sh
control "the rule of #113 is the rule that fixed it" proof/Txbypass/Handle/Rule.lean \
    's/var == \.noBack \|\| //' \
    ./proof/verify.sh

# What a run is, in proof/Txbypass/Handle/Run.lean.
control "a run that selects a field gives no field" proof/Txbypass/Handle/Run.lean \
    's/Run g W v r \(gs \+\+ \[i\]\)/Run g W v r gs/' \
    ./proof/verify.sh

# The checks of Graph.wf and Graph.exact, in proof/Txbypass/Handle/Model.lean.
control "well-formedness lets a field be selected inside a loop" proof/Txbypass/Handle/Model.lean \
    's/\| \.field _ _ => g\.acyclicAt v/| .field _ _ => true/' \
    ./proof/verify.sh
control "well-formedness lets a variable be read back through a φ-node" proof/Txbypass/Handle/Model.lean \
    's/\| \.var _ => g\.acyclicAt v/| .var _ => true/' \
    ./proof/verify.sh
control "well-formedness lets a copy read a value defined after it" proof/Txbypass/Handle/Model.lean \
    's/\| \.copy x => decide \(x < v\)/| .copy x => decide (x ≤ v)/' \
    ./proof/verify.sh
control "well-formedness takes every value to have a run" proof/Txbypass/Handle/Model.lean \
    's/fun v => v ∈ g\.liveSet g\.n/fun _ => true/' \
    ./proof/verify.sh
control "the check that a value is on no cycle does not check the closure" proof/Txbypass/Handle/Model.lean \
    's/\(g\.reachSet v\)\.all \(fun x => \(g\.succs x\)\.all \(· ∈ g\.reachSet v\)\) && //' \
    ./proof/verify.sh

# The port of region.solve, in proof/Txbypass/Region. Each bug is a plausible
# slip in internal/region/region.go, made in the port: a theorem about the
# region is false of it.
control "the join of open and closed is open" proof/Txbypass/Region/Solve.lean \
    's/  else if var = \.someJoin then \.opened\n  else \.closed/  else .opened/' \
    ./proof/verify.sh
control "an end does not close the transaction" proof/Txbypass/Region/Solve.lean \
    's/\| \.ends, s => if s = \.opened then \.closed else s/| .ends, s => s/' \
    ./proof/verify.sh
control "every edge from an error check is the failed one" proof/Txbypass/Region/Solve.lean \
    's/ ∧ g\.failedEdge p b = true then/ then/' \
    ./proof/verify.sh
control "the blocks after the entry start closed" proof/Txbypass/Region/Solve.lean \
    's/else if var = \.startClosed then \.closed else \.dead/else .closed/' \
    ./proof/verify.sh

# What a path is, in proof/Txbypass/Region/Path.lean, and the shape of the
# SSA, in Model.lean.
control "a path goes on after a call that never returns" proof/Txbypass/Region/Path.lean \
    's/ → Instr\.exit ∉ \(g\.blk p\)\.instrs →\n/ →\n/' \
    ./proof/verify.sh
control "well-formedness lets a block that never returns have a successor" proof/Txbypass/Region/Model.lean \
    's/\(!decide \(Instr\.exit ∈ \(g\.blk b\)\.instrs\) \|\| \(g\.blk b\)\.succs\.isEmpty\)/true/' \
    ./proof/verify.sh
control "well-formedness lets the begin sit in a block no path reaches" proof/Txbypass/Region/Model.lean \
    's/\(!decide \(Instr\.begin ∈ \(g\.blk b\)\.instrs\) \|\| g\.reached b\)/true/' \
    ./proof/verify.sh

# region.solve itself. Each bug is a plausible slip in
# internal/region/region.go, and the differential test must see it on some
# generated function.
solvediff=(go test -tags leanmodel -count=1 -run TestSolveAgreesWithLean ./internal/region)
control "Go: the join of open and closed is open" internal/region/region.go \
    's/(if b == dead \|\| a == b \{\n\t\treturn a\n\t\}\n)\treturn closed/$1\treturn open/' \
    "${solvediff[@]}"
control "Go: the failed edge of err != nil is the false one" internal/region/region.go \
    's/cmp\.Op == token\.NEQ && b == p\.Succs\[0\]/cmp.Op == token.NEQ \&\& b == p.Succs[1]/' \
    "${solvediff[@]}"
control "Go: the failed edge is closed only when already closed" internal/region/region.go \
    's/if s == open && r\.failed\(p, b\)/if s == closed \&\& r.failed(p, b)/' \
    "${solvediff[@]}"
control "Go: the blocks after the entry start closed" internal/region/region.go \
    's/r\.entry\[b\] = dead/r.entry[b] = closed/' \
    "${solvediff[@]}"
control "Go: solve stops after one pass" internal/region/region.go \
    's/\t\t\t\tchanged = true\n/\t\t\t\tchanged = false\n/' \
    "${solvediff[@]}"
control "Go: the state of an instruction is taken after it" internal/region/region.go \
    's/(\t\t\t)r\.at\[instr\] = s\n\t\t\ts = r\.step\(instr, s\)/$1s = r.step(instr, s)\n$1r.at[instr] = s/' \
    "${solvediff[@]}"
control "Go: a block joins only its first predecessor" internal/region/region.go \
    's/for _, p := range b\.Preds \{/for _, p := range b.Preds[:1] {/' \
    "${solvediff[@]}"
control "Go: the entry block is joined from its predecessors too" internal/region/region.go \
    's/(changed = false\n\t\tfor _, b := range fn\.)Blocks\[1:\]/$1Blocks/' \
    "${solvediff[@]}"

# The walk of handle.Of, with its memory. TestWalkAgreesWithLean lays
# generated graphs onto SSA values, and requires Of to give what the Lean
# port in proof/Txbypass/Handle/Walk.lean gives. It rebuilds the model first,
# so a bug seeded in the port reaches the test. TXBYPASS_LEAN_MODEL names the
# built model.
walkdiff=(bash -c 'cd proof && lake build txbypassmodel >/dev/null 2>&1 && cd .. && go test -tags leanmodel -count=1 -run "^TestWalkAgreesWithLean$" ./internal/handle')

# Each bug is a plausible slip in the memory of the walk, in
# internal/handle/handle.go.
control "an answer that leans on a φ-node still on the way is kept as its own, as #113 kept one" internal/handle/handle.go \
    's/if w\.leave\(v, low\) \{/if w.leave(v, low) || v != nil {/' \
    "${walkdiff[@]}"
control "a way is known by the value on top of it alone, so a leaning answer is reused on a way that differs below, as before #241" internal/handle/handle.go \
    's/step := wayStep\{w\.id\(\), v\}/step := wayStep{0, v}/' \
    "${walkdiff[@]}"
control "the id of the way is found by a scan of the way, so Of is quadratic in the branches of a loop, as #241 made it" internal/handle/handle.go \
    's/return w\.way\[len\(w\.way\)-1\]/return w.way[slices.Index(w.way, w.way[len(w.way)-1])]/' \
    go test -count=1 -run '^TestOfLinearInBranches$' ./internal/handle
control "a value met on the way does not lower low" internal/handle/handle.go \
    's/\tif ok \{\n\t\tw\.low = min\(w\.low, d\)\n\t\}/\t_ = d/' \
    "${walkdiff[@]}"
control "a value put on the way keeps the low of the values before it" internal/handle/handle.go \
    's/\n\tw\.low = math\.MaxInt\n/\n/' \
    "${walkdiff[@]}"
control "a value that leans does not pass its lean to the value below it" internal/handle/handle.go \
    's/\tif !own \{\n\t\tlow = min\(low, lean\)\n\t\}\n//' \
    "${walkdiff[@]}"
control "a φ-node whose every edge comes back is the innermost φ-node it comes back to, in Go" internal/handle/handle.go \
    's/d < w\.on\[back\.base\]/d > w.on[back.base]/' \
    "${walkdiff[@]}"

# The port of the walk, in proof/Txbypass/Handle/Walk.lean. A slip there
# makes the port differ from the Go code, or makes a graph of
# WalkCounter.lean or Graph.walk_none false of it.
control "the port reuses a leaning answer once a value deeper on its way has left it" proof/Txbypass/Handle/Walk.lean \
    's/else if l\.way = W then some l else none/else if l.way.drop (l.way.length - W.length) = W then some l else none/' \
    ./proof/verify.sh
control "the port's leave does not pass the lean to the value below it" proof/Txbypass/Handle/Walk.lean \
    's/let low\x27 := if own then low else some \(lowMin low \(m\.low\.getD 0\)\)/let low\x27 := low/' \
    "${walkdiff[@]}"
control "the port's scan reads on after two edges differ" proof/Txbypass/Handle/Walk.lean \
    's/\| none => \(none, r\.2\)/| none => g.walkEdges mv k W v es (g.measure_edge h).2 s r.2/' \
    ./proof/verify.sh

echo "ran $ran of $place controls (shard $shard)"
exit $failed
