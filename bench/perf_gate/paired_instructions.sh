#!/usr/bin/env bash
# Paired instruction-count corpus – trap 23's required check for any
# landing that claims cost-neutrality (or a win) on the solving path.
#
# Why: the perf gate's wall band and its trajectory-identity counters are
# BOTH blind to a uniform instruction-cost change (the CSR flip shipped a
# geomean 1.16x instruction regression through both gates –
# agent/memory/studies/2026-09-20-csr-slice6-load-path.md, addendum 7).  This
# script measures the cost directly: deterministic instruction counts
# (`perf stat -e cpu_core/instructions/u`), every gate-corpus cell, both
# arms, same seeds, paired.  A candidate is cost-neutral only if this
# geomean is ~1.000; run it on the standing corpus, never only on the
# motivating class.
#
# Usage:
#   bench/perf_gate/paired_instructions.sh <candidate> [baseline]
#   GATE_CAP=... bench/perf_gate/paired_instructions.sh <candidate>
#   SEEDS=10 ... the same cells under ten seeds as well, both arms under the
#   same `NIXIE_SAT_SEED` (see SEEDS below)
#
# Baseline defaults to the pinned BASELINE sha's precompile binary.
# Verdict or conflict mismatch on any cell is a hard failure (the pairing
# must be bit-identical for semantics-inert changes; for deliberate
# heuristic landings pass EXPECT_TRAJECTORY_SHIFT=1 to downgrade that
# check to a warning).
#
# SEEDS: the default trajectory is one trajectory, and a cost measured on it
# alone is a point (spec/system/measurement.md §4.1).  `SEEDS=n` (default 0)
# runs the cells once more per seed after the default pass, both arms under
# the same `NIXIE_SAT_SEED=sd*7919` – the ten seeds `env_ab.sh` and
# `run_gate.sh` use, paired by seed as well as by cell (§4.2) – and
# `seed_summary.awk` reports the ratio as a distribution: per pass, and per
# cell the spread between passes.  The variable is removed for the default
# pass, so a `NIXIE_SAT_SEED` in the shell seeds no pass twice.  Verdicts and
# conflicts are checked on every pass.
# The probes tell the summary whether each arm's counters moved under the
# seeds, and an arm whose counters never moved is named: it does not read the
# row (a binary that predates it does not), or no cell here draws from it, and
# every seeded pass is a fixed point against a draw.
set -u
SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
CAP="${GATE_CAP:-150}"
SEEDS="${SEEDS:-0}"
case "$SEEDS" in ''|*[!0-9]*) echo "error: SEEDS must be a non-negative integer (got '$SEEDS')" >&2; exit 2 ;; esac

CAND="${1:-}"
[ -n "$CAND" ] && [ -x "$CAND" ] || {
    echo "usage: $0 <candidate-binary> [baseline-binary]" >&2
    exit 2
}
BASE="${2:-}"
if [ -z "$BASE" ]; then
    SHA=$(cat "$SCRIPT_DIR/BASELINE")
    BASE="$SCRIPT_DIR/../../precompile/$SHA/nixie"
fi
[ -x "$BASE" ] || { echo "error: baseline binary not found: $BASE" >&2; exit 2; }

EV='cpu_core/instructions/u'
command -v perf >/dev/null || { echo "error: perf not installed" >&2; exit 2; }

mkdir -p "$SCRIPT_DIR/.cache"
FILES=()
for xz in "$SCRIPT_DIR"/corpus/*.cnf.xz; do
    out="$SCRIPT_DIR/.cache/$(basename "${xz%.xz}")"
    [ -s "$out" ] || xz -dc "$xz" > "$out"
    FILES+=("$out")
done
for ext in "$SCRIPT_DIR"/external.d/*.list; do
    [ -e "$ext" ] || break
    while read -r p; do
        [ -f "$p" ] && FILES+=("$p")
    done < "$ext"
done

# One (bin, file) pair -> "instructions verdict conflicts" (empty on miss),
# under the pass's seed: `seedenv` is `-u NIXIE_SAT_SEED` for the default
# pass and `NIXIE_SAT_SEED=<s>` for a seeded one.
run_cell() {
    local out inst v c
    # stdin is closed to the child: the cell list is an array here, and the
    # habit is the SMT probe's, where it is a file read on the loop's stdin.
    out=$(taskset -c 0-7 env "${seedenv[@]}" timeout "$CAP" perf stat -x, -e "$EV" \
          "$1" --stats --dimacs "$2" </dev/null 2>&1) || true
    inst=$(grep ",$EV," <<<"$out" | head -1 | cut -d, -f1 | tr -d ' ')
    v=$(grep -E '^(sat|unsat|unknown)$' <<<"$out" | tail -1)
    c=$(grep -oP '^  Conflicts: \K[0-9]+' <<<"$out" | tail -1)
    echo "${inst:-0} ${v:-none} ${c:-0}"
}

tmp=$(mktemp -d); trap 'rm -rf "$tmp"' EXIT
fail=0
declare -A firstpass=()      # the default pass's conflicts per cell, both arms
base_moved=0 cand_moved=0    # did an arm's conflicts change under any seed?
same=0; [ "$(readlink -f "$CAND")" = "$(readlink -f "$BASE")" ] && same=1
# One pass over every cell under one seed setting.  Prints the table and its
# geomean, and records one line per (cell, pass) for seed_summary.awk:
#   <cell> <TAB> <pass> <TAB> <base inst> <TAB> <cand inst> <TAB> <ok|shift|mismatch>
run_pass() {   # $1 label; $2...: the env's NIXIE_SAT_SEED setting
    local label="$1"; shift
    seedenv=("$@")
    local what="${1#NIXIE_SAT_SEED=}"; [ "$1" = "-u" ] && what="unset"
    if [ "$SEEDS" -gt 0 ]; then
        printf '\n=== pass %s: NIXIE_SAT_SEED %s\n' "$label" "$what"
    fi
        printf '%-52s %12s %12s %9s %10s\n' instance base_inst cand_inst inst_ratio conflicts_pair
    : > "$tmp/pairs"
    local f name bi bv bc ci cv cc ratio flag
    for f in "${FILES[@]}"; do
        name=$(basename "$f" .cnf)
        IFS=' ' read -r bi bv bc <<<"$(run_cell "$BASE" "$f")"
        IFS=' ' read -r ci cv cc <<<"$(run_cell "$CAND" "$f")"
        flag="ok"
        if [ "$label" = none ]; then firstpass["$name"]="$bc $cc"
        else    [ "${firstpass["$name"]%% *}" = "$bc" ] || base_moved=1
                [ "${firstpass["$name"]#* }" = "$cc" ] || cand_moved=1
        fi
        if [ "$bv" != "$cv" ]; then
            echo "VERDICT MISMATCH on $name: base=$bv cand=$cv" >&2
            fail=1; flag="mismatch"
        fi
        if [ "$bc" != "$cc" ]; then
            flag="shift"
            if [ "${EXPECT_TRAJECTORY_SHIFT:-0}" = "1" ]; then
                echo "note: trajectory shift on $name (conflicts $bc -> $cc)" >&2
            else
                echo "CONFLICT MISMATCH on $name: base=$bc cand=$cc (not bit-identical)" >&2
                fail=1
            fi
        fi
        ratio=$(awk -v a="$bi" -v b="$ci" 'BEGIN {
            if (a <= 0 || b <= 0) { print "n/a" } else { printf "%.4f", b/a } }')
        printf '%-52s %12s %12s %9s %10s\n' "$name" "$bi" "$ci" "$ratio" "${bc}->${cc}"
        [ "$bi" -gt 0 ] && [ "$ci" -gt 0 ] && [ "$flag" != "mismatch" ] && echo "$bi $ci" >> "$tmp/pairs"
        printf '%s\t%s\t%s\t%s\t%s\n' "$name" "$label" "${bi:-0}" "${ci:-0}" "$flag" >> "$tmp/cells"
    done
    awk '{ if ($1 > 0 && $2 > 0) { lr += log($2/$1); n++ } }
         END { if (n > 0) printf "geomean instruction ratio (cand/base): %.4f  over %d cells\n", exp(lr/n), n;
               else print "no valid pairs" }' "$tmp/pairs"
}

run_pass none -u NIXIE_SAT_SEED
for sd in $(seq 1 "$SEEDS"); do
    run_pass "$((sd * 7919))" "NIXIE_SAT_SEED=$((sd * 7919))"
done
[ "$SEEDS" -gt 0 ] && awk -v same="$same" -v base_moved="$base_moved" -v cand_moved="$cand_moved" \
    -f "$SCRIPT_DIR/seed_summary.awk" "$tmp/cells"

if [ "$fail" -ne 0 ]; then
    echo "PAIRING FAILURE: verdicts/conflicts are not identical – the instruction comparison is void." >&2
    exit 1
fi
exit 0
