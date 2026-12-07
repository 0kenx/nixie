"""Summarize a per-switch seed sweep (bench/maxsat/sweep.sh).

usage: python3 -I bench/maxsat/sweep_summary.py OUTDIR

For each arm against `default`, per seed: the optimal count and the paired
instruction geomean (arm / default) over the instances both prove optimal;
across seeds, the median, min and max of those geomeans and the pooled
geomean. The noise floor is the default arm against itself under other seeds:
an arm whose geomeans sit inside it has no measured effect.
"""

import glob
import math
import os
import statistics as st
import sys


def load(path):
    rows = {}
    for line in open(path):
        f = line.rstrip("\n").split("\t")
        if len(f) >= 6:
            rows[f[1]] = (f[2], f[3], int(f[4] or 0))
    return rows


def ratios(a, b):
    both = [k for k in a if k in b and a[k][0] == "optimal" == b[k][0] and a[k][2] and b[k][2]]
    return [math.log(a[k][2] / b[k][2]) for k in both], sum(a[k][1] != b[k][1] for k in both)


def main(out):
    runs = {}
    for p in glob.glob(os.path.join(out, "*.tsv")):
        arm, seed = os.path.basename(p)[:-4].rsplit(".s", 1)
        runs.setdefault(arm, {})[int(seed)] = load(p)
    base = runs.get("default")
    if not base:
        sys.exit("no default arm")
    seeds = sorted(base)
    noise = [math.exp(st.mean(ratios(base[s], base[seeds[0]])[0])) for s in seeds[1:]]
    if noise:
        print(f"noise floor (default, seed s / seed {seeds[0]}): {min(noise):.3f}..{max(noise):.3f}")
    print(f"{'arm':12} {'seeds':>5} {'optimal mean (min-max)':>23} {'median':>7} {'min':>6} {'max':>6} {'pooled':>7} {'cost diffs':>10}")
    for arm in sorted(runs, key=lambda a: (a != "default", a)):
        paired = sorted(s for s in runs[arm] if s in base)
        if not paired:
            continue
        opts, gms, logs, diffs = [], [], [], 0
        for s in paired:
            opts.append(sum(v[0] == "optimal" for v in runs[arm][s].values()))
            r, d = ratios(runs[arm][s], base[s])
            diffs += d
            if r:
                gms.append(math.exp(st.mean(r)))
                logs += r
        pooled = math.exp(st.mean(logs)) if logs else float("nan")
        print(f"{arm:12} {len(paired):>5} {st.mean(opts):>12.1f} ({min(opts)}-{max(opts)}) "
              f"{st.median(gms):>7.3f} {min(gms):>6.3f} {max(gms):>6.3f} {pooled:>7.3f} {diffs:>10}")


if __name__ == "__main__":
    main(sys.argv[1])
