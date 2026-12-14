#!/usr/bin/env bash
# Seeds known bugs one at a time and requires a check to catch each one.
# A check that still passes with its bug seeded proves nothing, so this
# fails when one does, or when a bug no longer applies to the code.
#
# Each bug is in the Lean model, under proof/Txbypass. It must build, so that
# ./proof/verify.sh fails because a theorem is false of it, and not because
# the file has a syntax error. Each control edits a file in place, so run it
# in a checkout of your own, and keep the tree clean: the file is restored
# from a backup, not from git.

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
    elif ! (cd proof && lake build "$module" >/dev/null 2>&1); then
        echo "BROKEN $name: $module doesn't build with the bug, so lake build catches it, not a theorem"
        failed=1
    elif "$@" >/dev/null 2>&1; then
        echo "MISSED $name: the check passed with the bug seeded"
        failed=1
    else
        echo "caught $name"
    fi
    cp "$backup" "$file"
    rm -f "$backup"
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

echo "ran $ran of $place controls (shard $shard)"
exit $failed
