#!/usr/bin/env bash
# Seeds known bugs one at a time and requires a check to catch each one.
# A check that still passes with its bug seeded proves nothing, so this
# fails when one does, or when a bug no longer applies to the code.
#
# A bug in the Lean model, under proof/Txbypass, must build, so that
# ./proof/verify.sh fails because a theorem is false of it, and not because
# the file has a syntax error. A bug in the Go code must compile, so that the
# differential test catches it, and not the compiler.
#
# A bug in a Go file is never written to the checkout. The edited copy
# reaches the go command through -overlay, set in GOFLAGS so that the go
# commands the tests start (go/importer runs go list) see it too. So the
# controls on Go files run in parallel. A bug in a Lean file is written in
# place, so it runs alone: the running controls finish first, and later ones
# wait for it. Run it in a checkout of your own, and keep the tree clean: the
# file is restored from a backup, not from git.

set -uo pipefail
cd "$(dirname "$0")/.."

# TXBYPASS_CONTROLS_SHARD=k/n runs only the controls whose place in this file
# is k modulo n, counting from 1, so n runs, one per k, run each control
# once. Unset, all run.
shard=${TXBYPASS_CONTROLS_SHARD:-1/1}
if ! [[ $shard =~ ^([1-9][0-9]*)/([1-9][0-9]*)$ ]] || [ "${BASH_REMATCH[1]}" -gt "${BASH_REMATCH[2]}" ]; then
    echo "TXBYPASS_CONTROLS_SHARD is $shard, not k/n with 1 <= k <= n, such as 2/4" >&2
    exit 2
fi
shard_k=${BASH_REMATCH[1]} shard_n=${BASH_REMATCH[2]}
# TXBYPASS_CONTROLS_FILTER is a regular expression on the names of the
# controls. Only the controls it matches run.
filter=${TXBYPASS_CONTROLS_FILTER:-}
# TXBYPASS_CONTROLS_JOBS is how many controls on Go files run at once. The
# default is the number of CPUs.
jobs_max=${TXBYPASS_CONTROLS_JOBS:-$(getconf _NPROCESSORS_ONLN 2>/dev/null || echo 2)}
if ! [[ $jobs_max =~ ^[1-9][0-9]*$ ]]; then
    echo "TXBYPASS_CONTROLS_JOBS is $jobs_max, not a positive number" >&2
    exit 2
fi
baselined=""
# The differential tests run the model that proof/ builds.
export TXBYPASS_LEAN_MODEL=${TXBYPASS_LEAN_MODEL:-$PWD/proof/.lake/build/bin/txbypassmodel}
rebuild_model() { (cd proof && lake build txbypassmodel >/dev/null 2>&1); }

# Colors on a terminal and in GitHub Actions, unless NO_COLOR is set.
c_green= c_red= c_yellow= c_dim= c_off=
if [ -z "${NO_COLOR:-}" ] && { [ -t 1 ] || [ "${GITHUB_ACTIONS:-}" = true ]; }; then
    c_green=$'\033[32m' c_red=$'\033[1;31m' c_yellow=$'\033[33m' c_dim=$'\033[2m' c_off=$'\033[0m'
fi

# Each control writes its outcome to $work/<place>, then the seconds it took
# to $work/<place>.secs. A line is printed as each finishes, and the outcomes
# in the order of this file once all have.
work=$(mktemp -d)
place=0 ran=0 counting=false finished=0 start=$SECONDS
running=()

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
    if $counting; then
        return
    fi
    print_finished
    if [[ $2 != *.go ]] && [ ${#running[@]} -gt 0 ]; then
        progress "${c_dim}$(printf "%-12s" waiting)${c_off}" "for $(jobs -rp | wc -l | tr -d " ") running controls, to run $1 alone"
        while [ ${#running[@]} -gt 0 ]; do
            print_finished
            sleep 0.2
        done
    fi
    local t0=$SECONDS
    if ! baseline "$@" >"$work/$place" 2>&1; then
        echo $((SECONDS - t0)) >"$work/$place.secs"
        running+=("$place")
        print_finished
        return
    fi
    if [[ $2 == *.go ]]; then
        while [ "$(jobs -rp | wc -l)" -ge "$jobs_max" ]; do
            print_finished
            sleep 0.2
        done
        timed overlay_control "$@" &
        running+=("$place")
    else
        wait
        running+=("$place")
        timed in_place_control "$@"
        print_finished
    fi
}

# timed <function> <args> runs a control, writing its outcome and the seconds
# it took.
timed() {
    local t0=$SECONDS
    "$@" >"$work/$place" 2>&1
    echo $((SECONDS - t0)) >"$work/$place.secs"
}

# print_finished prints a line for each running control that has finished.
print_finished() {
    local p line still=()
    for p in ${running[@]+"${running[@]}"}; do
        if [ ! -f "$work/$p.secs" ]; then
            still+=("$p")
            continue
        fi
        finished=$((finished + 1))
        if [ ! -s "$work/$p" ]; then
            echo "BROKEN control $p: it wrote no outcome" >"$work/$p"
        fi
        while IFS= read -r line; do
            progress "$(colored "${line%% *}")" "${line#* }  ${c_dim}$(cat "$work/$p.secs")s${c_off}"
        done <"$work/$p"
    done
    running=(${still[@]+"${still[@]}"})
}

# progress <kind> <text> prints a line with the count of finished controls
# and the time since the start.
progress() {
    local secs=$((SECONDS - start))
    printf '%s%*d/%d  %d:%02d%s  %-12s  %s\n' "$c_dim" "${#total}" "$finished" "$total" \
        $((secs / 60)) $((secs % 60)) "$c_off" "$1" "$2"
}

colored() {
    case $1 in
    caught) printf '%s%-12s%s' "$c_green" "$1" "$c_off" ;;
    MISSED) printf '%s%-12s%s' "$c_red" "$1" "$c_off" ;;
    *) printf '%s%-12s%s' "$c_yellow" "$1" "$c_off" ;;
    esac
}

# A command that fails on the unmodified tree would catch every bug, so each
# distinct command must first pass with none seeded. This runs in the shell
# of the script, so that it remembers the commands that passed.
baseline() {
    local name="$1"
    shift 3
    if ! grep -qxF -- "$*" <<<"$baselined"; then
        if ! "$@" >/dev/null 2>&1; then
            echo "BROKEN $name: the check fails with no bug seeded"
            return 1
        fi
        baselined+="$*"$'\n'
    fi
}

# seed <name> <file> <perl substitution> <copy> writes the file with the bug
# to copy. It prints why the control proves nothing when the bug does not
# apply.
seed() {
    local name="$1" file="$2" subst="$3" copy="$4"
    if [ ! -f "$file" ]; then
        echo "BROKEN $name: no file $file"
        return 1
    fi
    cp "$file" "$copy"
    perl -0pi -e "$subst" "$copy"
    if cmp -s "$file" "$copy"; then
        echo "INCONCLUSIVE $name: the bug no longer applies to $file"
        return 1
    fi
}

# check <name> <log> <command> runs the command that must fail. A test that
# times out also fails, but proves nothing about the bug.
check() {
    local name="$1" log="$2"
    shift 2
    if "$@" >"$log" 2>&1; then
        echo "MISSED $name: the check passed with the bug seeded"
    elif grep -q 'test timed out after' "$log"; then
        echo "INCONCLUSIVE $name: the check timed out, so it proves nothing"
    else
        echo "caught $name"
    fi
}

overlay_control() {
    local name="$1" file="$2" subst="$3"
    shift 3
    local dir copy
    dir=$(mktemp -d "$work/overlay.XXXXXX")
    copy="$dir/$(basename "$file")"
    seed "$name" "$file" "$subst" "$copy" || return
    printf '{"Replace":{"%s":"%s"}}\n' "$PWD/$file" "$copy" >"$dir/overlay.json"
    export GOFLAGS="${GOFLAGS:+$GOFLAGS }-overlay=$dir/overlay.json"
    if ! go test -tags leanmodel -c -o /dev/null "./$(dirname "$file")" >/dev/null 2>&1; then
        echo "BROKEN $name: the code doesn't compile with the bug, so the compiler catches it, not the check"
    else
        check "$name" "$dir/log" "$@"
    fi
}

in_place_control() {
    local name="$1" file="$2" subst="$3"
    shift 3
    local seeded module
    seeded=$(mktemp "$work/seeded.XXXXXX")
    seed "$name" "$file" "$subst" "$seeded" || return
    module=$(sed -e 's|^proof/||' -e 's|/|.|g' -e 's|\.lean$||' <<<"$file")
    pending_file=$file pending_backup=$(mktemp "$work/backup.XXXXXX")
    cp "$file" "$pending_backup"
    cp "$seeded" "$file"
    if [[ $file == proof/* ]] && ! (cd proof && lake build "$module" >/dev/null 2>&1); then
        echo "BROKEN $name: $module doesn't build with the bug, so lake build catches it, not a theorem"
    else
        check "$name" "$seeded.log" "$@"
    fi
    restore_pending
    # verify.sh builds txbypassmodel too, so a bug seeded in proof/ stays in
    # the model until it is built again, and a later differential test would
    # run it.
    if [[ $file == proof/* ]] && ! rebuild_model; then
        echo "BROKEN $name: the Lean model doesn't build once $file is restored"
    fi
}

# restore_pending puts back the file a control edits in place. The trap runs
# it when the script stops, so an interrupted run leaves no bug seeded.
pending_file= pending_backup=
restore_pending() {
    if [ -n "$pending_file" ]; then
        cp "$pending_backup" "$pending_file"
        pending_file= pending_backup=
    fi
}
cleanup() {
    restore_pending
    if [ -n "$work" ] && [ -d "$work" ]; then
        rm -r -- "$work"
    fi
}
trap cleanup EXIT
trap 'kill $(jobs -p) 2>/dev/null; wait; cleanup; exit 130' INT TERM

controls() {

# The rule of handle.Of, ported in proof/Txbypass/Handle/Rule.lean. Each bug
# is a plausible slip in internal/handle/handle.go. A theorem about the rule
# is false of a rule with a bug.
control "a field selection forgets its field" proof/Txbypass/Handle/Rule.lean \
    's/\| \.field x i => \(g\.ofF var f way \(var\.across near\) x\)\.with i/| .field x i => g.ofF var f way (var.across near) x/' \
    ./proof/verify.sh
control "two edges that differ do not end the loop of samePhi" proof/Txbypass/Handle/Rule.lean \
    's/if p = q then some \(some q, s\.2\) else none/some (some q, s.2)/' \
    ./proof/verify.sh
control "an edge comes back to a φ-node that is not on the way" proof/Txbypass/Handle/Rule.lean \
    's/(\| _ => g\.isPhiOrVar q\.base && q\.fields\.isEmpty) && decide \(q\.base ∈ near\)/$1/' \
    ./proof/verify.sh
control "an edge that selects a field comes back too" proof/Txbypass/Handle/Rule.lean \
    's/\| _ => g\.isPhiOrVar q\.base && q\.fields\.isEmpty && decide/| _ => g.isPhiOrVar q.base \&\& decide/' \
    ./proof/verify.sh
control "a φ-node whose every edge comes back is the innermost φ-node it comes back to" proof/Txbypass/Handle/Rule.lean \
    's/way\.idxOf b\.base < way\.idxOf q\.base/way.idxOf q.base < way.idxOf b.base/' \
    ./proof/verify.sh
control "a variable that is met again is read again" proof/Txbypass/Handle/Rule.lean \
    's/\| \.var x => if v ∈ way then/| .var x => if false then/' \
    ./proof/verify.sh
control "the rule of #97 is the rule that fixed it" proof/Txbypass/Handle/Rule.lean \
    's/\| \.selfOnly => q\.base == v && q\.fields\.isEmpty/| .selfOnly => g.isPhi q.base \&\& q.fields.isEmpty \&\& decide (q.base ∈ near)/' \
    ./proof/verify.sh
control "the rule of #113 is the rule that fixed it" proof/Txbypass/Handle/Rule.lean \
    's/var == \.noBack \|\| //' \
    ./proof/verify.sh
control "an edge back to a variable on the way does not come back, as before #237" proof/Txbypass/Handle/Rule.lean \
    's/\| _ => g\.isPhiOrVar q\.base/| _ => g.isPhi q.base/' \
    ./proof/verify.sh
control "an edge comes back to a φ-node on the way across a field, as before #236" proof/Txbypass/Handle/Rule.lean \
    's/if var = \.acrossField then near else \[\]/near/' \
    ./proof/verify.sh

# What a run is, in proof/Txbypass/Handle/Run.lean.
control "a run that selects a field gives no field" proof/Txbypass/Handle/Run.lean \
    's/Run g W v r \(gs \+\+ \[i\]\)/Run g W v r gs/' \
    ./proof/verify.sh

# The checks of Graph.wf and Graph.exact, in proof/Txbypass/Handle/Model.lean.
control "well-formedness lets a field be selected inside a loop" proof/Txbypass/Handle/Model.lean \
    's/\| \.field _ _ => g\.acyclicAt v/| .field _ _ => true/' \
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
    "s/\| \.opened h, \.closed h' c => if var = \.someJoin then \.opened \(h && h'\) else \.closed \(h && h'\) c/| .opened h, .closed h' c => .opened (h \&\& h')/" \
    ./proof/verify.sh
control "an end does not close the transaction" proof/Txbypass/Region/Solve.lean \
    's/\| \.ends, \.opened h => \.closed h h/| .ends, .opened h => .opened h/' \
    ./proof/verify.sh
control "every edge from an error check is the failed one" proof/Txbypass/Region/Solve.lean \
    's/ ∧ g\.failedEdge p b = true then/ then/' \
    ./proof/verify.sh
control "the blocks after the entry start closed" proof/Txbypass/Region/Solve.lean \
    's/else if var = \.startClosed then \.closed false false else \.dead/else .closed false false/' \
    ./proof/verify.sh
control "a check that sees the begin's error on every closed path leaves the point closed" proof/Txbypass/Region/Solve.lean \
    's/if c ∧ var ≠ \.keepClosed then \.opened false/if false = true then .opened false/' \
    ./proof/verify.sh
control "a store leaves err holding the begin's error" proof/Txbypass/Region/Solve.lean \
    's/\| \.store, \.opened _ => \.opened false/| .store, .opened h => .opened h/' \
    ./proof/verify.sh

# What a path is, in proof/Txbypass/Region/Path.lean, and the shape of the
# SSA, in Model.lean.
control "a path goes on after a call that never returns" proof/Txbypass/Region/Path.lean \
    's/ → Instr\.exit ∉ \(g\.blk p\)\.instrs →\n/ →\n/' \
    ./proof/verify.sh
control "a run where the check sees the begin's error takes part" proof/Txbypass/Region/Path.lean \
    's/\| \.edge true, r => if r\.holds then none else some r/| .edge true, r => some r/' \
    ./proof/verify.sh
control "well-formedness lets a block that never returns have a successor" proof/Txbypass/Region/Model.lean \
    's/!decide \(Instr\.exit ∈ \(g\.blk b\)\.instrs\) \|\| \(g\.blk b\)\.succs\.isEmpty\)/true)/' \
    ./proof/verify.sh

# region.solve itself. Each bug is a plausible slip in
# internal/region/region.go, and the differential test must see it on some
# generated function.
solvediff=(go test -tags leanmodel -count=1 -run TestSolveAgreesWithLean ./internal/region)
control "Go: the join of open and closed is open" internal/region/region.go \
    's/case a\.status == open:\n\t\treturn state\{closed, meet\(a\.all, b\.all\), b\.closedAll\}/case a.status == open:\n\t\treturn state{open, meet(a.all, b.all), nil}/' \
    "${solvediff[@]}"
control "Go: the failed edge of err != nil is the false one" internal/region/region.go \
    's/cmp\.Op == token\.NEQ && b == p\.Succs\[0\]/cmp.Op == token.NEQ \&\& b == p.Succs[1]/' \
    "${solvediff[@]}"
control "Go: a check drops the paths only where err holds the begin's error on every path, those that take no part included, as before #261" internal/region/region.go \
    's/if v, set := check\(p, b\); set \{/if v, set := check(p, b); set \&\& Stored(v, r.isBeginErr) {/' \
    "${solvediff[@]}"
control "Go: a check that sees the begin's error on every closed path leaves the point closed" internal/region/region.go \
    's/case s\.status == closed && s\.closedAll\[v\]:/case false:/' \
    "${solvediff[@]}"
control "Go: the blocks after the entry start closed" internal/region/region.go \
    's/r\.entry\[b\] = state\{status: dead\}/r.entry[b] = state{status: closed}/' \
    "${solvediff[@]}"
control "Go: solve stops after one pass" internal/region/region.go \
    's/\t\t\t\tchanged = true\n/\t\t\t\tchanged = false\n/' \
    "${solvediff[@]}"
control "Go: the state of an instruction is taken after it" internal/region/region.go \
    's/(\t\t\t)r\.at\[instr\] = s\.status\n\t\t\ts = r\.step\(instr, s\)/$1s = r.step(instr, s)\n$1r.at[instr] = s.status/' \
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
    's/if own, holds := w\.leave\(v, m\); own \{/if own, holds := w.leave(v, m); own || holds.below > 0 {/' \
    "${walkdiff[@]}"
control "a way is known by the value on top of it alone, so a leaning answer is reused on a way that differs below, as before #241" internal/handle/handle.go \
    's/step := wayStep\{w\.id\(\), v\}/step := wayStep{0, v}/' \
    "${walkdiff[@]}"
control "the id of the way is found by a scan of the way, so Of is quadratic in the branches of a loop, as #241 made it" internal/handle/handle.go \
    's/return w\.way\[len\(w\.way\)-1\]/return w.way[slices.Index(w.way, w.way[len(w.way)-1])]/' \
    go test -count=1 -run '^TestOfLinearInBranches$' ./internal/handle
control "Go: a cached back edge does not lower low (#269)" internal/handle/handle.go \
    's/\tw\.meet\(p\.base\)//' \
    go test -tags leanmodel -count=1 -run '^TestCachedBackEdge$' ./internal/handle
control "a cached back edge does not lower low (#269)" proof/Txbypass/Handle/Walk.lean \
    's/mv ≠ \.cachedNoLow ∧ p\.base ∈ W/False/' \
    ./proof/verify.sh
control "a value met on the way does not lower low" internal/handle/handle.go \
    's/\tif ok \{\n\t\tw\.low = min\(w\.low, d\)\n\t\}/\t_ = d/' \
    "${walkdiff[@]}"
control "a value put on the way keeps the low of the values before it" internal/handle/handle.go \
    's/\n\tw\.low = math\.MaxInt\n/\n/' \
    "${walkdiff[@]}"
control "a value that leans does not pass its lean to the value below it" internal/handle/handle.go \
    's/\tif !own \{\n\t\tlow = min\(low, lean\)\n\t\}\n//' \
    "${walkdiff[@]}"
control "Go: only a phi can close a loop, as before #237" internal/handle/handle.go \
    's/if d, on := w\.on\[q\.base\]; on && q\.Depth\(\) == 0 \{\n\s*w\.holds = w\.holds\.note\(d, w\.from\)\n\s*if d > w\.from \{/if phi, ok := q.base.(*ssa.Phi); ok \&\& q.Depth() == 0 {\n d, on := w.on[phi]\n if on { w.holds = w.holds.note(d, w.from) }\n if on \&\& d > w.from {/' \
    go test -count=1 -run '^TestAnalyzer$' .
control "Go: an edge comes back to a φ-node on the way across a field, as before #236" internal/handle/handle.go \
    's/if d > w\.from \{/if true {/' \
    "${walkdiff[@]}"
control "Go: a leaning answer is reused whatever span of from it holds for" internal/handle/handle.go \
    's/ \|\| !l\.holds\.has\(w\.from\) \{/ {/' \
    "${walkdiff[@]}"
control "a φ-node whose every edge comes back is the innermost φ-node it comes back to, in Go" internal/handle/handle.go \
    's/d < w\.on\[back\.base\]/d > w.on[back.base]/' \
    "${walkdiff[@]}"

# The port of the walk, in proof/Txbypass/Handle/Walk.lean. A slip there
# makes the port differ from the Go code, or makes a graph of
# WalkCounter.lean or Graph.walk_none false of it.
control "the own-only walk also keeps a leaning answer" proof/Txbypass/Handle/Walk.lean \
    's/own ∨ mv = \.keepLeaning/own ∨ mv = .keepLeaning ∨ mv = .ownOnly/' \
    ./proof/verify.sh
control "the walk forgets the depth on reuse of a leaning answer" proof/Txbypass/Handle/Walk.lean \
    's/low := some \(lowMin m\.low l\.depth\)/low := m.low/' \
    ./proof/verify.sh
control "the port reuses a leaning answer once a value deeper on its way has left it" proof/Txbypass/Handle/Walk.lean \
    's/else if l\.way = W ∧ l\.holds\.has/else if l.way.drop (l.way.length - W.length) = W ∧ l.holds.has/' \
    ./proof/verify.sh
control "the port's leave does not pass the lean to the value below it" proof/Txbypass/Handle/Walk.lean \
    's/let low\x27 := if own then low else some \(lowMin low \(m\.low\.getD 0\)\)/let low\x27 := low/' \
    "${walkdiff[@]}"
control "the port's scan reads on after two edges differ" proof/Txbypass/Handle/Walk.lean \
    's/\| none => \(none, m\x27\)/| none => g.walkEdges mv k W N v es (g.measure_edge h).2 s m\x27/' \
    ./proof/verify.sh

# Errors in memory: region.Stored and program.LastStored.
# TestStoredAgreesWithLean holds Stored, on every load of generated functions,
# to the Lean port in proof/Txbypass/Memory/Stored.lean, which
# Graph.stored_iff proves exact. Each bug is a plausible slip in the Go code.
storeddiff=(go test -tags leanmodel -count=1 -run '^TestStoredAgreesWithLean$' ./internal/region)
control "Go: LastStored reads only the load's block, as before #26" internal/program/program.go \
    's/\tif len\(b\.Preds\) == 0 \{\n\t\treturn false\n\t\}/\tif true {\n\t\treturn false\n\t}/' \
    "${storeddiff[@]}"
control "Go: a block with no predecessor holds the begin's error, as #45 found assumed" internal/program/program.go \
    's/\tif len\(b\.Preds\) == 0 \{\n\t\treturn false/\tif len(b.Preds) == 0 {\n\t\treturn true/' \
    "${storeddiff[@]}"
control "Go: a block met again around a loop answers no" internal/program/program.go \
    's/\tif seen\[b\] \{\n\t\treturn true/\tif seen[b] {\n\t\treturn false/' \
    "${storeddiff[@]}"
control "Go: a store to any variable is the last store" internal/program/program.go \
    's/ok && st\.Addr == addr \{\n\t\t\treturn v\(st\.Val\)/ok \&\& st.Addr != nil {\n\t\t\treturn v(st.Val)/' \
    "${storeddiff[@]}"
control "Go: the last store counts whatever it stores" internal/program/program.go \
    's/\t\t\treturn v\(st\.Val\)\n/\t\t\treturn st.Val != nil\n/' \
    "${storeddiff[@]}"
control "Go: a load met again around a loop answers no" internal/region/region.go \
    's/\tif seen\[load\] \{\n\t\treturn true/\tif seen[load] {\n\t\treturn false/' \
    "${storeddiff[@]}"

# The port, and what a run is, in proof/Txbypass/Memory.
control "the port of LastStored reads the stores after the load" proof/Txbypass/Memory/Model.lean \
    's/lastStoreIn a \(\(g\.blk b\)\.instrs\.take i\)/lastStoreIn a (g.blk b).instrs/' \
    ./proof/verify.sh
control "the port of loaded takes a load met again to answer no" proof/Txbypass/Memory/Stored.lean \
    's/if x ∈ sl then some \(var != \.loadMetFails, sl\)/if x ∈ sl then some (false, sl)/' \
    ./proof/verify.sh
control "a run starts with the begin's error in every variable" proof/Txbypass/Memory/Run.lean \
    's/def Mach\.init : Mach := ⟨fun _ => false,/def Mach.init : Mach := ⟨fun _ => true,/' \
    ./proof/verify.sh
control "well-formedness takes a stored load to come before the store" proof/Txbypass/Memory/Model.lean \
    's/\| \.store _ v => decide \(v ∈ g\.acc\) \|\| g\.storeAfterLoad p\.1 p\.2 v/| .store _ v => true/' \
    ./proof/verify.sh

# The body of a range over a function: InsideBody, endsIteration and
# program.YieldGoesOn. TestBodyAgreesWithLean holds them to the Lean model in
# proof/Txbypass/Region/Body.lean on generated loops.
bodydiff=(go test -tags leanmodel -count=1 -run '^TestBodyAgreesWithLean$' ./internal/region)
control "Go: InsideBody does not solve again from closed" internal/region/region.go \
    's/\t\tif r\.endsIteration\(body\) \{/\t\tif false \&\& r.endsIteration(body) {/' \
    "${bodydiff[@]}"
control "Go: endsIteration counts a return of false" internal/region/region.go \
    's/ok && constant\.BoolVal\(next\.Value\) && r\.at\[ret\] == closed/ok \&\& next.Value.Kind() == constant.Bool \&\& r.at[ret] == closed/' \
    "${bodydiff[@]}"
control "Go: a break or a goto to code that ends in a return is read as a return, as #110 and #123 read one" internal/program/program.go \
    's/returns = returns && yieldOnlyReturns\(then\)/returns = returns \&\& then != nil/' \
    "${bodydiff[@]}"
control "Go: YieldGoesOn reads only the block of the end" internal/program/program.go \
    's/(\t\tfor _, s := range b\.Succs) \{\n\t\t\tif !seen\[s\] \{/$1\[:0\] {\n\t\t\tif !seen[s] {/' \
    "${bodydiff[@]}"

# The port, in proof/Txbypass/Region/Body.lean.
control "the port of endsIteration reads the state open" proof/Txbypass/Region/Body.lean \
    's/\(\(bd\.g\.blk r\)\.instrs\.length - 1\)\)\.status == \.closed/((bd.g.blk r).instrs.length - 1)).status == .opened/' \
    ./proof/verify.sh
control "the port takes a break or a goto for a return" proof/Txbypass/Region/Body.lean \
    's/\| \.jump => var != \.jumpAsRet/| .jump => false/' \
    ./proof/verify.sh

# The closer: rootEnds, solve and mayHold, in internal/txcloser/closer.go.
# TestRootEndsAgreesWithLean asks generated helpers about their keys in a
# random order, and holds each answer, order, settled and the number of reads
# to the Lean port in proof/Txbypass/Closer/Solve.lean, which Prog.asks_exact
# proves exact for every order of questions. TestMayHoldAgreesWithLean holds
# within to the port in proof/Txbypass/Closer/Hold.lean, and to the runs. Each
# bug is a plausible slip in closer.go.
closerdiff=(go test -tags leanmodel -count=1 -run '^TestRootEndsAgreesWithLean$' ./internal/txcloser)
holddiff=(go test -tags leanmodel -count=1 -run '^TestMayHoldAgreesWithLean$' ./internal/txcloser)
control "Go: a pass reads only the keys it had when it began" internal/txcloser/closer.go \
    's/for i := c\.settled; i < len\(c\.order\); i\+\+ \{/for i, n := c.settled, len(c.order); i < n; i++ {/' \
    "${closerdiff[@]}"
control "Go: the fixpoint stops after one pass" internal/txcloser/closer.go \
    's/\t\t\t\tchanged = true\n/\t\t\t\tchanged = false\n/' \
    "${closerdiff[@]}"
control "Go: a key asked while solving starts a fixpoint of its own" internal/txcloser/closer.go \
    's/\tif !c\.solving \{/\tif true {/' \
    "${closerdiff[@]}"
control "Go: a key asked for the first time is not added to order" internal/txcloser/closer.go \
    's/\tc\.order = append\(c\.order, key\)\n//' \
    "${closerdiff[@]}"
control "Go: a pass reads a key again though it is known to end" internal/txcloser/closer.go \
    's/if !c\.known\[key\] && c\.rootEndsRead\(key\.fn, key\.root\) \{\n/if ends := c.rootEndsRead(key.fn, key.root); !c.known[key] \&\& ends {\n/' \
    "${closerdiff[@]}"
control "Go: each fixpoint reads every key from the first, as before #65" internal/txcloser/closer.go \
    's/for i := c\.settled; i < len\(c\.order\); i\+\+ \{/for i := 0; i < len(c.order); i++ {/' \
    go test -count=1 -run '^TestRootEndsLinearInHelpers$' ./internal/txcloser
control "Go: mayHold reads no edge of a φ-node, as before #112" internal/txcloser/closer.go \
    's/if !ok \|\| seen\[phi\] \{/if !ok || true || seen[phi] {/' \
    "${holddiff[@]}"
control "Go: mayHold reads on only from a handle with no field, as before #252" internal/txcloser/closer.go \
    's/if !ok \|\| seen\[phi\] \{/if !ok || p.Depth() > 0 || seen[phi] {/' \
    "${holddiff[@]}"
control "Go: mayHold reads each edge of a φ-node without the handle's fields" internal/txcloser/closer.go \
    's/c\.mayHold\(c\.paths\.Of\(e\)\.With\(p\.Fields\(\)\), txs, seen\)/c.mayHold(c.paths.Of(e), txs, seen)/' \
    go test -count=1 -run '^TestWithinFieldOfPhiKeepsFields$' ./internal/txcloser
control "Go: a φ-node holds the transaction only when every edge does" internal/txcloser/closer.go \
    's/return slices\.ContainsFunc\(phi\.Edges, func\(e ssa\.Value\) bool \{\n\t\treturn c\.mayHold\(/return !slices.ContainsFunc(phi.Edges, func(e ssa.Value) bool {\n\t\treturn !c.mayHold(/' \
    "${holddiff[@]}"

# The ports, and what a run is, in proof/Txbypass/Closer.
control "the port adds no key it asks about while solving" proof/Txbypass/Closer/Solve.lean \
    's/\| none => \(false, s\.add k\)/| none => (false, s)/' \
    ./proof/verify.sh
control "the port's pass reads only the keys it had when it began" proof/Txbypass/Closer/Solve.lean \
    's/if i < \(if var = \.snapshot then stop else s\.order\.length\) then/if i < stop then/' \
    ./proof/verify.sh
control "the port's fixpoint reads every key from the first" proof/Txbypass/Closer/Solve.lean \
    's/\(if var = \.fromStart then 0 else s\.settled\) s false/0 s false/' \
    ./proof/verify.sh
control "a run goes on through a literal that is not given away" proof/Txbypass/Closer/Model.lean \
    's/\.closure ks true ∈ p\.body k → c ∈ ks → Ends p c → Ends p k/.closure ks false ∈ p.body k → c ∈ ks → Ends p c → Ends p k/' \
    ./proof/verify.sh
control "the rule of #25 is the rule that fixed it" proof/Txbypass/Closer/Old.lean \
    's/if o = \.memoFalse ∧ c = k then some false/if False ∧ c = k then some false/' \
    ./proof/verify.sh
control "the port of mayHold takes a φ-node met again to hold the transaction" proof/Txbypass/Closer/Hold.lean \
    's/ \|\| decide \(p\.base ∈ seen\) then\n          \(false, seen\)/ then (false, seen) else if decide (p.base ∈ seen) then\n          (true, seen)/' \
    ./proof/verify.sh
control "the port of mayHold reads on only from a handle with no field, as before #252" proof/Txbypass/Closer/Hold.lean \
    's/if \(decide \(var = \.noField\) && !p\.fields\.isEmpty\)/if !p.fields.isEmpty/' \
    ./proof/verify.sh

# Bound values: scopeOnlyBound and scopeVarBound. TestBoundAgreesWithLean
# holds the walk from each value built on the handle, in generated functions,
# to the Lean port in proof/Txbypass/Bound/Walk.lean, which Graph.bound_sound
# proves sound. Each bug is a plausible slip in internal/scope.go.
bounddiff=(go test -tags leanmodel -count=1 -run '^TestBoundAgreesWithLean$' ./internal)
control "Go: a variable met again fails" internal/scope.go \
    's/\tif seen\[scopePlace\{addr, -1\}\] \{\n\t\treturn false, true/\tif seen[scopePlace{addr, -1}] {\n\t\treturn false, false/' \
    "${bounddiff[@]}"
control "Go: any call binds the value once one is given the transaction, as #203 had it (#209)" internal/scope.go \
    's/\t\t\to = b\n/\t\t\to = true\n/' \
    "${bounddiff[@]}"
control "Go: any field address of the value builds it, read or not" internal/scope.go \
    's/return !ok \|\| st\.Addr != ref/return ok \&\& st.Addr == nil/' \
    "${bounddiff[@]}"
control "Go: a store of the value is not followed into its variable" internal/scope.go \
    's/b, o = c\.scopeVarBound\(s, addr, seen\)/b, o = false, addr != nil/' \
    "${bounddiff[@]}"
control "Go: a store of the value is followed whatever its address is, as #210 had it (#250)" internal/scope.go \
    's/\t\tdefault:\n\t\t\treturn nil, false/\t\tdefault:\n\t\t\treturn addr, true/' \
    "${bounddiff[@]}"
control "Go: a store to a free variable is followed into it, not into the variable the literal captures (#251)" internal/scope.go \
    's/\t\tcase \*ssa\.FreeVar:\n/\t\tcase *ssa.FreeVar:\n\t\t\treturn a, true\n/' \
    "${bounddiff[@]}"
control "Go: a store of the variable's address is no use (#251)" internal/scope.go \
    's/o = use\.Val != addr/o = use.Val != nil/' \
    "${bounddiff[@]}"
control "Go: a load of the variable is not read" internal/scope.go \
    's/b, o = c\.scopeOnlyBound\(s, use, seen\)/b, o = false, use != nil/' \
    "${bounddiff[@]}"
control "Go: the free variable of a literal that captures the variable is not read" internal/scope.go \
    's/b, o = c\.scopeVarBound\(s, fv, seen\)/b, o = false, fv != nil/' \
    "${bounddiff[@]}"
control "Go: a store of the value into a field of a struct variable is a use, as before #258" internal/scope.go \
    's/b, o = c\.scopeFieldBound\(s, f\.X, f\.Field, seen\)/b, o = false, f == nil/' \
    "${bounddiff[@]}"
control "Go: a store into a field of any value is followed, as of a struct a literal captures (#258)" internal/scope.go \
    's/\t_, ok = f\.X\.\(\*ssa\.Alloc\)\n\treturn f, ok/\treturn f, true/' \
    "${bounddiff[@]}"
control "Go: a field met again fails (#258)" internal/scope.go \
    's/\tif seen\[scopePlace\{st, i\}\] \{\n\t\treturn false, true/\tif seen[scopePlace{st, i}] {\n\t\treturn false, false/' \
    "${bounddiff[@]}"
control "Go: a struct the value is kept in passes as the receiver of any call (#258)" internal/scope.go \
    's/b = c\.scopeGivenTx\(s, use, st\)\n\t\t\to = b/b = c.scopeGivenTx(s, use, st)\n\t\t\to = true/' \
    "${bounddiff[@]}"
control "Go: a copy of the struct passes as the receiver of any call (#258)" internal/scope.go \
    's/b = c\.scopeGivenTx\(s, use, x\)\n\t\t\to = b/b = c.scopeGivenTx(s, use, x)\n\t\t\to = true/' \
    "${bounddiff[@]}"
control "Go: a load of the field is not read (#258)" internal/scope.go \
    's/(func \(c \*checker\) scopeFieldAddrBound.*?)b, o = c\.scopeOnlyBound\(s, use, seen\)/$1b, o = false, use != nil/s' \
    "${bounddiff[@]}"

# The port, and what a run is, in proof/Txbypass/Bound.
control "the port takes a field address stored elsewhere for a build" proof/Txbypass/Bound/Model.lean \
    's/\| \.store a _ => a == f/| .store _ _ => true/' \
    ./proof/verify.sh
control "the port takes a call given the transaction whatever its receiver" proof/Txbypass/Bound/Model.lean \
    's/args\.head\? == some x && args\.tail\.any/args.tail.any/' \
    ./proof/verify.sh
control "the port binds through a variable whose walk failed" proof/Txbypass/Bound/Walk.lean \
    's/if o\x27 then some \(b \|\| b\x27, true, seen\x27\) else some \(false, false, seen\x27\)/some (b || b\x27, true, seen\x27)/' \
    ./proof/verify.sh
control "the port follows a store into the address stored to, whatever it is" proof/Txbypass/Bound/Model.lean \
    's/def Graph\.var \(g : Graph\) \(a : Nat\) : Option Nat := g\.root \(g\.instrs\.length \+ 1\) a/def Graph.var (g : Graph) (a : Nat) : Option Nat := some a/' \
    ./proof/verify.sh
control "the port follows a store into a field of any value, as of a struct a package-level pointer points to (#258)" proof/Txbypass/Bound/Model.lean \
    's/if f = a ∧ Instr\.alloc s ∈ g\.instrs then/if f = a then/' \
    ./proof/verify.sh
control "a pointer to a struct whose field holds the value leads nowhere (#258)" proof/Txbypass/Bound/Run.lean \
    's/  \| fld \{l : Loc\} \{i : Nat\} : m\.Reaches \(m\.mem \(\.fld l i\)\) → m\.Reaches \(\.ptr l\)\n//' \
    ./proof/verify.sh
control "a load through a field of the value is no use" proof/Txbypass/Bound/Run.lean \
    's/\| \.load a _ => m\.reg a = \.obj ∨ ∃ l, m\.reg a = \.ptr l ∧ l\.inObj = true/| .load a _ => m.reg a = .obj/' \
    ./proof/verify.sh


# The whole analyzer. TestAnalyzerAgreesWithLean runs it on generated
# packages, and holds every use of a handle to the per-component models,
# composed in the test. Each bug is a plausible slip in the code that joins
# the components, which no per-component test reads: each component still
# answers right on its own.
analyzerdiff=(go test -tags leanmodel -count=1 -run '^TestAnalyzerAgreesWithLean$' .)
control "Go: a use in a range-over-func body is read with Inside, not InsideBody" internal/scope.go \
    's/!s\.region\.InsideBody\(f, anchor\)/!s.region.Inside(anchor)/' \
    "${analyzerdiff[@]}"
control "Go: a use in a range-over-func body is not read where the body is made" internal/scope.go \
    's/\t\tanchor, _ = program\.Creation\(f\)\n//' \
    "${analyzerdiff[@]}"
control "Go: an end in a range-over-func body ends the transaction after the loop, even when a return follows it" internal/txcloser/closer.go \
    's/if c\.yieldStepEnds\(instr, txs\) && program\.YieldGoesOn\(mc, b\)/if c.yieldStepEnds(instr, txs)/' \
    "${analyzerdiff[@]}"
control "Go: a deferred call ends the transaction where it is written" internal/txcloser/closer.go \
    's/if _, ok := instr\.\(\*ssa\.Defer\); ok \{/if _, ok := instr.(*ssa.Defer); ok \&\& false {/' \
    "${analyzerdiff[@]}"
control "Go: a store leaves err holding the begin's error" internal/region/region.go \
    's/(case \*ssa\.Store:\n\t\treturn )s\.with\(r\.key\(instr\.Addr\), r\.key\(instr\.Val\)\)/${1}s/' \
    "${analyzerdiff[@]}"
control "Go: the region reads the begin's error only as the value itself, not through a variable in memory" internal/region/region.go \
    's/(case \*ssa\.UnOp:\n\t\tif instr\.Op == token\.MUL) \{/$1 \&\& false {/' \
    "${analyzerdiff[@]}"

# The fixtures. The differential tests and the oracle generate only begins
# of database/sql, which give an error result and never a check of tx, so
# only the fixtures of gorm, sqlx and database/sql see these.
fixtures=(go test -count=1 -run '^TestAnalyzer$' .)
control "Go: the begin's own value stands for its error, so a check of gorm's tx is read as a check of the error" internal/region/region.go \
    's/if r\.isBeginErr\(v\) \{\n\t\treturn beginErr/if r.isBeginErr(v) || v == r.begin {\n\t\treturn beginErr/' \
    "${fixtures[@]}"
control "Go: the edge where a begin with an error result gives a nil tx takes part" internal/region/region.go \
    's/\} else if v != nil && v == r\.tx && r\.err != nil \{/} else if v != nil \&\& v == r.tx \&\& r.err != nil \&\& false {/' \
    "${fixtures[@]}"

# The oracle. TestAnalyzerAgreesWithRuns runs generated functions on stub
# handles, and holds every answer of the analyzer to the runs. Each bug is in
# code that no differential test reaches: the Lean walk takes no variable in
# memory and no method that returns its receiver, and the generated
# functions of TestAnalyzerAgreesWithLean select no field. So only the runs
# see it.
oracle=(go test -tags leanmodel -count=1 -run '^TestAnalyzerAgreesWithRuns$' .)
control "Go: a variable in memory written more than once is read as its first store" internal/handle/handle.go \
    's/case len\(whole\) == 1 && !fields && !w\.meet\(v\):/case len(whole) >= 1 \&\& !fields \&\& !w.meet(v):/' \
    "${oracle[@]}"
control "Go: a method that returns its receiver is a root of its own" internal/handle/handle.go \
    's/if recv, ok := ps\.returnedReceiver\(v\); ok \{/if recv, ok := ps.returnedReceiver(v); ok \&\& false {/' \
    "${oracle[@]}"
control "Go: a path within another compares the number of its fields, not the fields" internal/handle/handle.go \
    's/len\(p\.fields\) >= len\(q\.fields\) && slices\.Equal\(p\.fields\[:len\(q\.fields\)\], q\.fields\)/len(p.fields) >= len(q.fields)/' \
    "${oracle[@]}"
control "Go: a repository kept in a field of a struct variable is used, as before #258" internal/scope.go \
    's/b, o = c\.scopeFieldBound\(s, f\.X, f\.Field, seen\)/b, o = false, f == nil/' \
    "${oracle[@]}"
control "Go: a load of a variable with one store is the value stored, though the store does not dominate it, as before #257" internal/handle/stale.go \
    's/if ps\.fixed\(s, p\.base\) \{/if true {/' \
    "${oracle[@]}"
control "Go: a variable a stale load's value is read from counts as fixed though it is written between the store and the load" internal/handle/stale.go \
    's/return !slices\.ContainsFunc\(set\.whole, on\)/return true || !slices.ContainsFunc(set.whole, on)/' \
    "${oracle[@]}"

# The check of a stale load (#257), held to the paths and the runs of
# generated functions. Each bug is a plausible slip in internal/handle/stale.go.
staleprop=(go test -count=1 -run '^TestStale' ./internal/handle)
control "Go: the paths of a stale load run the variable's alloc again" internal/handle/stale.go \
    's/if b == ab \|\| s\.fwd\[b\] \{/if s.fwd[b] {/' \
    "${staleprop[@]}"
control "Go: a stale load accepts a new definition of its root" internal/handle/stale.go \
    's/\tif s\.on\(in\) \{/\tif false {/' \
    "${staleprop[@]}"
control "Go: a stale load accepts a write to the variable that is its root" internal/handle/stale.go \
    's/return !slices\.ContainsFunc\(set\.whole, on\) &&/return (true || !slices.ContainsFunc(set.whole, on)) \&\&/' \
    "${staleprop[@]}"
control "Go: the block of the load counts as a whole before a stale load" internal/handle/stale.go \
    's/b == s\.at\.Block\(\) && i < index\(s\.at\)/b == s.at.Block()/' \
    "${staleprop[@]}"
control "Go: the rest of the alloc's block does not lead to a stale load" internal/handle/stale.go \
    's/\t\t\t\ts\.tail = true\n//' \
    "${staleprop[@]}"
control "Go: settle forgets a load that came back through a loop" internal/handle/stale.go \
    's/for _, s := range w\.backs\[v\] \{/for _, s := range w.backs[v][:0] {/' \
    "${staleprop[@]}"

# The context a value carries (#278). The operand Of goes on to is chosen by
# types, which the model does not read, so the fixtures see these.
fixtures=(go test -count=1 -run '^TestAnalyzer$' .)
control "Go: a request made with a context is its receiver, as before #278" internal/handle/handle.go \
    's/ps\.contexts = true/ps.contexts = false/' \
    "${fixtures[@]}"
control "Go: a handle made with a context is the context" internal/handle/handle.go \
    's/if !ok \|\| !ps\.contexts \{/if !ok {/' \
    "${fixtures[@]}"
control "Go: a request made with another request is its receiver" internal/handle/handle.go \
    's/if txcall\.HasContext\(params/if txcall.IsContext(params/' \
    "${fixtures[@]}"
control "Go: the receiver is taken for the context a method is given" internal/handle/handle.go \
    's/c\.Args\[len\(c\.Args\)-params\.Len\(\)\+i\]/c.Args[i]/' \
    "${fixtures[@]}"
control "Go: a request made with the outer context is reported, not the context" internal/scope.go \
    's/return isCall && given/return isCall \&\& given \&\& false/' \
    "${fixtures[@]}"
control "Go: a transaction opened with a request that carries the outer one is no part of it" internal/scope.go \
    's/return ok && evaluated && s\.paths/return false \&\& ok \&\& evaluated \&\& s.paths/' \
    "${fixtures[@]}"
control "Go: a request given to db.Outside is a use of the context it is made with" internal/scope.go \
    's/if !txcall\.HasContext\(info/if !txcall.IsContext(info/' \
    "${fixtures[@]}"
control "Go: a value that carries the outer context and is none is a use" internal/scope.go \
    's/if r == rule\.OuterContext && !scopeIsContext\(info\.TypeOf\(e\)\) \{/if r == rule.OuterContext \&\& false {/' \
    "${fixtures[@]}"
control "Go: a method named as one of a context is one, whatever has it" internal/scope.go \
    's/ && scopeIsContext\(info\.TypeOf\(sel\.X\)\)$//m' \
    "${fixtures[@]}"
control "Go: every interface can stand for a context" internal/scope.go \
    's/if scopeFitsContext\(t\) \{/if types.IsInterface(t) {/' \
    "${fixtures[@]}"
control "Go: what is no context hides the context it is made with" internal/scope.go \
    's/return !ok \|\| !scopeIsContext\(info\.TypeOf\(sel\.X\)\)/return !ok \&\& sel == nil/' \
    "${fixtures[@]}"
control "Go: another context kept in a field of the outer one is the outer one" internal/scope.go \
    's/if field \{/if field \&\& false {/' \
    "${fixtures[@]}"
control "Go: a call of a context reads its parameter -1" internal/scope.go \
    's/if i < 0 \{/if i < -1 {/' \
    "${fixtures[@]}"

# The functions of Laravel Go that run outside the transaction (#281).
control "Go: a function of AfterResponse runs inside the transaction" internal/txcall/laravel.go \
    's/\t"\(\*go\.laravel\.com\/web\.Request\)\.AfterResponse": [^\n]*\n//' \
    "${fixtures[@]}"
control "Go: the key of OnFinishFor is its function" internal/txcall/laravel.go \
    's/(OnFinishFor": +)2/${1}1/' \
    "${fixtures[@]}"
control "Go: a method expression gives its function in the receiver's place" internal/scope.go \
    's/\t\ti\+\+\n/\t\ti += 0\n/' \
    "${fixtures[@]}"
control "Go: a context with no name is told to be used, not named" internal/outer_context.go \
    's/name the callback.s context parameter and use it instead/use the callback\x27s context instead/' \
    "${fixtures[@]}"
control "Go: a transaction with no name is told to be used, not named" internal/outer_handle.go \
    's/name the callback.s transaction parameter and use it instead/use the callback\x27s transaction instead/' \
    "${fixtures[@]}"
}

# Count the controls this run takes, so that each line can say how far it is.
counting=true
controls
total=$ran
if [ "$total" -eq 0 ]; then
    echo "no control ran in shard $shard" >&2
    exit 2
fi
place=0 ran=0 counting=false
controls
while [ ${#running[@]} -gt 0 ]; do
    print_finished
    sleep 0.2
done
wait

echo
echo "== $total controls, in file order (shard $shard)"
missed=0
for ((p = 1; p <= place; p++)); do
    [ -f "$work/$p" ] || continue
    while IFS= read -r line; do
        printf '%s  %s\n' "$(colored "${line%% *}")" "${line#* }"
    done <"$work/$p"
    if grep -qv '^caught ' "$work/$p"; then
        missed=$((missed + 1))
    fi
done
if [ "$missed" -ne 0 ]; then
    echo "$missed of $total controls not caught"
    exit 1
fi
echo "all $total controls caught"
