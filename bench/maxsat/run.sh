#!/usr/bin/env bash
# Paired MaxSAT benchmark: every instance of the pinned sample under the
# candidate, the baseline and (when on PATH) z3, at a wall-clock cap.
#
#   bench/maxsat/run.sh CANDIDATE [BASELINE] > results.tsv
#   CAP=60 JOBS=6 SEED=<u64> ENV="NIXIE_MAXSAT_NO_HARDEN=1" bench/maxsat/run.sh ...
#   python3 -I bench/maxsat/summarize.py results.tsv
#
# The baseline defaults to the pinned perf-gate binary. Each line:
# arm, instance, verdict, cost, user-space instructions (perf stat, both
# core types summed), wall seconds. The candidate gets `--timeout CAP`, so
# a capped run still reports `sat <cost>`; the baseline gets the same cap
# from outside. Instances: python3 -I bench/maxsat/fetch.py.
set -u
HERE="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
CAND="${1:?usage: $0 CANDIDATE [BASELINE]}"
BASE="${2:-$HERE/../../precompile/$(cat "$HERE/../perf_gate/BASELINE")/nixie}"
CAP="${CAP:-60}"
JOBS="${JOBS:-6}"
INST="${INSTANCES:-$HERE/instances}"
ARMS="${ARMS:-cand base z3}"
[ -d "$INST" ] || { echo "no instances under $INST: python3 -I $HERE/fetch.py" >&2; exit 2; }
export CAND BASE CAP ENV="${ENV:-}" SEED="${SEED:-}"

one() {
    arm=$1; f=$2
    case $arm in
        cand) cmd=(env $ENV ${SEED:+NIXIE_SAT_SEED=$SEED} "$CAND" --timeout "$CAP" "$f") ;;
        base) cmd=(env ${SEED:+NIXIE_SAT_SEED=$SEED} "$BASE" --timeout "$CAP" "$f") ;;
        z3) cmd=(z3 -T:"$CAP" "$f") ;;
    esac
    tmp=$(mktemp -d)
    s=$(date +%s.%N)
    timeout $((CAP + 5)) perf stat -x, -e instructions:u -o "$tmp/perf" "${cmd[@]}" >"$tmp/out" 2>/dev/null
    e=$(date +%s.%N)
    ins=$(awk -F, '/instructions/ && $1 ~ /^[0-9]+$/ {s += $1} END {print s + 0}' "$tmp/perf")
    if [ "$arm" = z3 ]; then
        v=$(head -1 "$tmp/out"); c=$(sed -n 2p "$tmp/out" | tr -d ' ')
        case $v in sat | unsat) ;; *) v=unknown; c= ;; esac
    else
        line=$(grep -m1 -E '^(optimal|sat|unsat|unknown)' "$tmp/out")
        v=${line%% *}; c=${line#* }; [ "$c" = "$line" ] && c=
        [ -z "$v" ] && v=timeout
    fi
    printf '%s\t%s\t%s\t%s\t%s\t%.2f\n' "$arm" "${f#"$INST"/}" "$v" "$c" "$ins" "$(echo "$e - $s" | bc)"
    rm -rf "$tmp"
}
export -f one

for arm in $ARMS; do
    [ "$arm" = z3 ] && ! command -v z3 >/dev/null && continue
    find "$INST" -name '*.wcnf' | sort | sed "s|^|$arm |"
done | xargs -P "$JOBS" -L 1 bash -c 'one "$0" "$1"'
