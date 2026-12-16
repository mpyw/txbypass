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
        progress "${c_dim}waiting${c_off}" "for $(jobs -rp | wc -l | tr -d " ") running controls, to run $1 alone"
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
