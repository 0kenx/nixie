#!/usr/bin/env bash
# Paired SMT probe corpus – the theory-path counterpart of
# `paired_instructions.sh` (which runs the CNF gate corpus, where no theory
# code executes).
#
# Why: the perf gate and `paired_instructions.sh` are both pure CNF, so a
# change on the CDCL(T)/theory path (arithmetic assertion, EUF, combination)
# passes them while being unmeasured – and a uniform instruction-cost change
# there is invisible to every existing gate (trap 23's shape, on the SMT
# side). This harness measures it directly: deterministic instruction counts
# (`perf stat -x, -e cpu_core/instructions/u`), both arms, same cell, run
# back to back (interleaved), with the solver's deterministic search counters
# (conflicts / decisions / propagations / theory_props, `STATS=1`) checked for
# identity. Reproducibility of the counter on this box: ~2e-7 across repeats
# (wisa xs_8_13: 15 786 844 590 / 15 786 841 004); cycle counts and wall vary
# with load and are printed for context only.
#
# Usage:
#   bench/perf_gate/smt_probe_ab.sh <candidate> [baseline] [cells-file ...]
#   CORE=5 GATE_CAP=60 ... same invocation
#   SEEDS=10 ... the same cells under ten seeds as well, both arms under the
#   same `NIXIE_SAT_SEED` (see SEEDS below)
#
# Baseline defaults to the pinned BASELINE sha's precompile binary (note: for
# theory-path work pin a CURRENT baseline – the pinned one predates every
# landing since it was cut, and its SMT trajectories differ).
# Cells file: `<path relative to smt-lib/non-incremental><TAB><extra nixie
# args>`; blank extra = plain verdict cell, `--conflict-limit N` = fixed-budget
# cell (counters print on the budget path; they do NOT print on a time-cap
# timeout, so never let a cell hit `-t`).
#
# With no file given, BOTH standing sets run: smt_probe_cells.txt (the
# theory-assertion path) and array_probe_cells.txt (the lazy array-axiom loop,
# which the standing set's storecomm cell never reaches – it is decided at 0
# conflicts).  A theory-path landing is measured against both by default.
#
# Verdict or counter mismatch on any cell is a hard failure (exit 1) – for a
# semantics-inert change the pairing must be bit-identical; for a deliberate
# heuristic landing pass EXPECT_TRAJECTORY_SHIFT=1 to downgrade it to a note
# (the instruction ratio is then a comparison of two different searches).
#
# SEEDS: the default trajectory is one trajectory, and a cost measured on it
# alone is a point (spec/system/measurement.md §4.1).  `SEEDS=n` (default 0)
# runs the cells once more per seed after the default pass, both arms under
# the same `NIXIE_SAT_SEED=sd*7919` – the ten seeds `env_ab.sh` and
# `run_gate.sh` use, paired by seed as well as by cell (§4.2) – and
# `seed_summary.awk` reports the ratio as a distribution: per pass, and per
# cell the spread between passes.  A cell whose ratio depends on the seed has
# a path-dependent cost; one with no valid pair under a seed was decided by
# the cap.  The variable is removed for the default pass, so a
# `NIXIE_SAT_SEED` in the shell seeds no pass twice.  Verdicts and counters
# are checked on every pass.
# The probes tell the summary whether each arm's counters moved under the
# seeds, and an arm whose counters never moved is named: it does not read the
# row (a binary that predates it does not), or no cell here draws from it, and
# every seeded pass is a fixed point against a draw.
set -u
SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
CORPUS="${SMT_CORPUS:-$SCRIPT_DIR/../../smt-lib/non-incremental}"
CORE="${CORE:-3}"
CAP="${GATE_CAP:-60}"
SEEDS="${SEEDS:-0}"
case "$SEEDS" in ''|*[!0-9]*) echo "error: SEEDS must be a non-negative integer (got '$SEEDS')" >&2; exit 2 ;; esac

CAND="${1:-}"
[ -n "$CAND" ] && [ -x "$CAND" ] || {
    echo "usage: $0 <candidate-binary> [baseline-binary] [cells-file]" >&2
    exit 2
}
BASE="${2:-}"
if [ -z "$BASE" ]; then
    SHA=$(cat "$SCRIPT_DIR/BASELINE")
    BASE="$SCRIPT_DIR/../../precompile/$SHA/nixie"
fi
[ -x "$BASE" ] || { echo "error: baseline binary not found: $BASE" >&2; exit 2; }
if [ $# -ge 3 ]; then
    CELLS_LIST="${*:3}"
else
    CELLS_LIST="$SCRIPT_DIR/smt_probe_cells.txt $SCRIPT_DIR/array_probe_cells.txt"
fi
for CELLS in $CELLS_LIST; do
    [ -f "$CELLS" ] || { echo "error: cells file not found: $CELLS" >&2; exit 2; }
done
[ -d "$CORPUS" ] || { echo "error: SMT corpus not found: $CORPUS (set SMT_CORPUS)" >&2; exit 2; }
command -v perf >/dev/null || { echo "error: perf not installed" >&2; exit 2; }

EV='cpu_core/instructions/u'
# One (bin, file, args) run -> "verdict|conf|dec|props|theory_props|instructions|emb_conf|emb_dec"
# (counters `NA` when the run printed no `; stats:` line; the last two are the
# embedded bit-vector engine's, from `; bv-stats:` – on the lazy route and the
# eager dispatch that engine alone searches a bit-vector goal, and the core's
# counters read zero while it does), under the pass's seed: `seedenv` is
# `-u NIXIE_SAT_SEED` for the default pass and `NIXIE_SAT_SEED=<s>` for a
# seeded one.
run_cell() {
    local bin="$1" file="$2"; shift 2
    local out st v c d p tp inst
    # stdin is closed to the child: a cell list is read on the loop's stdin,
    # and a solver that read stdin would eat it.
    out=$(taskset -c "$CORE" env "${seedenv[@]}" STATS=1 timeout $((CAP + 60)) \
          perf stat -x, -e "$EV" "$bin" "$file" -t "$CAP" "$@" </dev/null 2>&1) || true
    v=$(grep -E '^(sat|unsat|unknown)$' <<<"$out" | tail -1)
    st=$(grep '^; stats:' <<<"$out")
    c=$(grep -oP 'conflicts=\K[0-9]+' <<<"$st")
    d=$(grep -oP 'decisions=\K[0-9]+' <<<"$st")
    p=$(grep -oP 'propagations=\K[0-9]+' <<<"$st")
    tp=$(grep -oP 'theory_props=\K[0-9]+' <<<"$st")
    inst=$(grep ",$EV," <<<"$out" | head -1 | cut -d, -f1 | tr -d ' ')
    local bvs ec ed
    bvs=$(grep '^; bv-stats:' <<<"$out")
    ec=$(grep -oP 'conflicts=\K[0-9]+' <<<"$bvs")
    ed=$(grep -oP 'decisions=\K[0-9]+' <<<"$bvs")
    echo "${v:-none}|${c:-NA}|${d:-NA}|${p:-NA}|${tp:-NA}|${inst:-NA}|${ec:-NA}|${ed:-NA}"
}

tmp=$(mktemp -d); trap 'rm -rf "$tmp"' EXIT
fail=0
declare -A firstpass=()      # the default pass's counters per cell, both arms
base_moved=0 cand_moved=0    # did an arm's counters change under any seed?
same=0; [ "$(readlink -f "$CAND")" = "$(readlink -f "$BASE")" ] && same=1
# One pass over every cells file under one seed setting.  Prints the table and
# its geomean, and records one line per (cell, pass) for seed_summary.awk:
#   <cell> <TAB> <pass> <TAB> <base inst> <TAB> <cand inst> <TAB> <ok|shift|mismatch>
# with both engines' counters compared for identity: the core's from `; stats:`
# and the embedded engine's from `; bv-stats:`.
run_pass() {   # $1 label; $2...: the env's NIXIE_SAT_SEED setting
    local label="$1"; shift
    seedenv=("$@")
    local what="${1#NIXIE_SAT_SEED=}"; [ "$1" = "-u" ] && what="unset"
    if [ "$SEEDS" -gt 0 ]; then
        printf '\n=== pass %s: NIXIE_SAT_SEED %s\n' "$label" "$what"
    fi
        printf '%-44s %-7s %-7s %13s %13s %8s  %s\n' \
            instance base_v cand_v base_inst cand_inst inst_r counters
    : > "$tmp/pairs"
    local CELLS f extra file bv bc bd bp btp bi bec bed cv cc cd cp ctp ci cec ced note r flag
    for CELLS in $CELLS_LIST; do
        [ "$CELLS" = "$SCRIPT_DIR/smt_probe_cells.txt" ] || printf -- "--- %s\n" "$(basename "$CELLS")"
        while IFS=$'\t' read -r f extra; do
            case "$f" in ''|'#'*) continue ;; esac
            file="$CORPUS/$f"
            [ -f "$file" ] || { echo "error: missing cell file $file" >&2; exit 2; }
            # shellcheck disable=SC2086
            # shellcheck disable=SC2086
            IFS='|' read -r bv bc bd bp btp bi bec bed <<<"$(run_cell "$BASE" "$file" $extra)"
            # shellcheck disable=SC2086
            IFS='|' read -r cv cc cd cp ctp ci cec ced <<<"$(run_cell "$CAND" "$file" $extra)"
            note=""; flag="ok"
            if [ "$label" = none ]; then firstpass["$f"]="$bc$bd$bp$btp$bec$bed $cc$cd$cp$ctp$cec$ced"
            else    [ "${firstpass["$f"]%% *}" = "$bc$bd$bp$btp$bec$bed" ] || base_moved=1
                    [ "${firstpass["$f"]#* }" = "$cc$cd$cp$ctp$cec$ced" ] || cand_moved=1
            fi
            if [ "$bv" != "$cv" ]; then
                note="VERDICT-MISMATCH"; fail=1; flag="mismatch"
            elif [ "$bc$bd$bp$btp$bec$bed" != "$cc$cd$cp$ctp$cec$ced" ]; then
                note="COUNTERS-DIFF($bc/$cc $bd/$cd $btp/$ctp bv:$bec/$cec $bed/$ced)"; flag="shift"
                [ "${EXPECT_TRAJECTORY_SHIFT:-0}" = "1" ] || fail=1
            fi
            r=$(awk -v a="$bi" -v b="$ci" \
                'BEGIN { if (a=="NA" || b=="NA" || a==0 || b==0) print "n/a"; else printf "%.4f", b/a }')
            printf '%-44s %-7s %-7s %13s %13s %8s  %s\n' \
                "$(basename "$f" .smt2 | cut -c1-43)" "$bv" "$cv" "$bi" "$ci" "$r" "$note"
            [ "$r" != "n/a" ] && [ "$flag" != "mismatch" ] && echo "$bi $ci" >> "$tmp/pairs"
            printf '%s\t%s\t%s\t%s\t%s\n' "$f" "$label" "${bi:-0}" "${ci:-0}" "$flag" >> "$tmp/cells"
        done < "$CELLS"
    done
    awk '{ lr += log($2/$1); n++ }
         END { if (n > 0)
                 printf "geomean instruction ratio (cand/base): %.4f over %d cells\n", exp(lr/n), n;
               else print "no valid pairs" }' "$tmp/pairs"
}

run_pass none -u NIXIE_SAT_SEED
for sd in $(seq 1 "$SEEDS"); do
    run_pass "$((sd * 7919))" "NIXIE_SAT_SEED=$((sd * 7919))"
done
[ "$SEEDS" -gt 0 ] && awk -v same="$same" -v base_moved="$base_moved" -v cand_moved="$cand_moved" \
    -f "$SCRIPT_DIR/seed_summary.awk" "$tmp/cells"

[ "$fail" -ne 0 ] && {
    echo "PAIRING FAILURE: verdicts/counters are not identical – the instruction comparison is void." >&2
    exit 1
}
exit 0
