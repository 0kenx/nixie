#!/usr/bin/env bash
# Per-switch seed sweep: every RC2 switch turned off against the defaults, each under SEEDS, through run.sh's candidate arm.
#
#   bench/maxsat/sweep.sh CANDIDATE OUTDIR
#   SEEDS="1 2 3" ARMS="default no_am1" CAP=60 JOBS=8 INSTANCES=dir bench/maxsat/sweep.sh ...
#
# Without INSTANCES the set is sweep_instances.txt (86 instances).
#   python3 -I bench/maxsat/sweep_summary.py OUTDIR
#
# The default ARMS are the RC2 switches (soft-clause grouping among them,
# issue #217); the other arms (min100, min300,
# min3000: the minimization probe budget; lsu1e4, lsu1e5: linear search
# after that many conflicts) are named in ARMS.
#
# One TSV per arm and seed (OUTDIR/<arm>.s<seed>.tsv); a finished file is
# not re-run, so an interrupted sweep resumes. Use an instance set every arm
# finishes well inside the cap: the comparison is paired instructions over
# the instances both arms prove optimal.
set -u
HERE="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
CAND="${1:?usage: $0 CANDIDATE OUTDIR}"
OUT="${2:?usage: $0 CANDIDATE OUTDIR}"
mkdir -p "$OUT"
# The default instance set: sweep_instances.txt, linked out of the fetched
# sample (python3 -I bench/maxsat/fetch.py).
if [ -z "${INSTANCES:-}" ]; then
    INSTANCES="$OUT/instances"
    grep -v '^#' "$HERE/sweep_instances.txt" | while read -r m; do
        src="$HERE/instances/${m%.gz}"
        [ -f "$src" ] || { echo "missing $src: run fetch.py" >&2; exit 2; }
        mkdir -p "$(dirname "$INSTANCES/${m%.gz}")"
        ln -sf "$src" "$INSTANCES/${m%.gz}"
    done || exit 2
fi
export INSTANCES
declare -A ENVS=(
    [default]=""
    [no_am1]="NIXIE_MAXSAT_NO_AM1=1"
    [no_wce]="NIXIE_MAXSAT_NO_WCE=1"
    [no_groups]="NIXIE_MAXSAT_NO_GROUPS=1"
    [no_stratify]="NIXIE_MAXSAT_NO_STRATIFY=1"
    [no_minimize]="NIXIE_MAXSAT_NO_MINIMIZE=1"
    [no_harden]="NIXIE_MAXSAT_NO_HARDEN=1"
    [no_exhaust]="NIXIE_MAXSAT_NO_EXHAUST=1"
    [no_trim]="NIXIE_MAXSAT_TRIM=0"
    [no_initial]="NIXIE_MAXSAT_INITIAL_BUDGET=0"
    [min100]="NIXIE_MAXSAT_MINIMIZE_BUDGET=100"
    [min300]="NIXIE_MAXSAT_MINIMIZE_BUDGET=300"
    [min3000]="NIXIE_MAXSAT_MINIMIZE_BUDGET=3000"
    [lsu1e4]="NIXIE_MAXSAT_LSU_AFTER=10000"
    [lsu1e5]="NIXIE_MAXSAT_LSU_AFTER=100000"
)
for seed in ${SEEDS:-1 2 3 4 5 6 7 8 9 10}; do
    for arm in ${ARMS:-default no_am1 no_wce no_groups no_stratify no_minimize no_harden no_exhaust no_trim no_initial}; do
        f="$OUT/$arm.s$seed.tsv"
        [ -s "$f" ] && continue
        SEED=$seed ENV="${ENVS[$arm]}" ARMS=cand "$HERE/run.sh" "$CAND" >"$f.part" && mv "$f.part" "$f"
    done
done
