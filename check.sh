#!/usr/bin/env bash
# ./check.sh          builds the Lean, audits its declarations and checks the clause table of each RFC
# ./check.sh texts    also fetches each RFC and compares it with the head of its outline
# It prints one line for each stage and ends with PASS or FAIL. A line WARN after a stage is a requirement of an RFC
# that the Lean does not meet or that is not proved, or an amendment that is not transcribed or not
# recorded. It does not fail the check.
set -uo pipefail
cd "$(dirname "$0")"
logs=$(mktemp -d) && trap 'rm -rf "$logs"' EXIT
docs=$(basename -s .lean DNS/RFC/*.lean)
status=PASS
warnings=0

stage() { # stage NAME COMMAND…
    local name=$1
    shift
    if "$@" > "$logs/out" 2>&1; then
        echo "PASS $name: $(tail -n 1 "$logs/out")"
        warnings=$((warnings + $(grep -c '^WARN ' "$logs/out")))
        grep '^WARN ' "$logs/out" | sed 's/^/    /'
    else
        echo "FAIL $name"
        sed 's/^/    /' "$logs/out"
        status=FAIL
    fi
}
# `sorry` is allowed while the documents are not transcribed. The audit counts the declarations that rest on it.
words() {
    ! grep -rnE '\b(native_decide|bv_decide|implemented_by)\b|@\[extern|^\s*(private |protected )?(axiom|opaque|unsafe|partial)\s' \
        --include='*.lean' DNS && echo "none of the words that are not allowed"
}
declarations() {
    lake env lean --run tools/Audit.lean DNS > "$logs/declarations" || return 1
    echo "$(wc -l < "$logs/declarations") declarations, $(cut -f4 "$logs/declarations" | grep -c sorry) of which rest on sorry"
}
text() { # text DOC
    local url hash
    read -r _ url _ hash < "DNS/RFC/$1/outline.tsv"
    curl -sSf "$url" > "$logs/text" || return 1
    [[ $(sha256sum < "$logs/text" | cut -c1-64) == "$hash" ]] || { echo "$url has another hash"; return 1; }
    grep -qxF "$(python3 tools/clauses.py updates "$logs/text")" "DNS/RFC/$1/outline.tsv" ||
        { echo "the outline has another line \"# updates\" than the text"; return 1; }
    echo "$url is the text of the outline"
}

stage words words
stage build lake build
stage declarations declarations
for doc in $docs; do
    stage "clauses/$doc" python3 tools/clauses.py check "$doc" < "$logs/declarations"
    [[ ${1:-} != texts ]] || stage "text/$doc" text "$doc"
done
[[ $warnings == 0 ]] || echo "$warnings warnings"
echo $status
[[ $status == PASS ]]
