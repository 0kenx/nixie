"""Score the costs runs reach at the cap (the MaxSAT Evaluation's incomplete-
track score).

usage: python3 -I bench/maxsat/score.py RUN.tsv [RUN.tsv ...]

Each RUN.tsv is run.sh output; only the candidate arm (`cand`) is read. An
instance's score in a run is `(best + 1) / (cost + 1)`, where `best` is the
cheapest cost any of the given runs found on it and `cost` is the run's
(0 without a model). Each run's line gives:

- its score summed over every instance;
- the same over the *open* instances, those not every run proved optimal,
  where the anytime behaviour is what differs;
- against the first run: on how many instances it found a cheaper and a
  dearer model.
"""

import os
import sys


def load(path):
    rows = {}
    for line in open(path):
        f = line.rstrip("\n").split("\t")
        if len(f) < 6 or f[0] != "cand":
            continue
        key = os.path.basename(os.path.dirname(f[1])) + "/" + os.path.basename(f[1])
        cost = float(f[3]) if f[2] in ("optimal", "sat") and f[3] else None
        rows[key] = (f[2], cost)
    return rows


def main(paths):
    runs = [load(p) for p in paths]
    keys = sorted(set.intersection(*(set(r) for r in runs)))
    best = {}
    for k in keys:
        costs = [r[k][1] for r in runs if r[k][1] is not None]
        if costs:
            best[k] = min(costs)
    open_keys = [k for k in keys if not all(r[k][0] == "optimal" for r in runs)]

    def score(r, k):
        if k not in best or r[k][1] is None:
            return 0.0
        return (best[k] + 1) / (r[k][1] + 1)

    print(f"{len(keys)} instances, {len(open_keys)} open (not proved optimal by every run)")
    print(f"{'run':40} {'optimal':>7} {'score':>8} {'open score':>10} {'cheaper':>7} {'dearer':>6}")
    for p, r in zip(paths, runs):
        opt = sum(r[k][0] == "optimal" for k in keys)
        cheaper = dearer = 0
        for k in keys:
            a, b = runs[0][k][1], r[k][1]
            if b is not None and (a is None or b < a):
                cheaper += 1
            elif a is not None and (b is None or b > a):
                dearer += 1
        total = sum(score(r, k) for k in keys)
        opn = sum(score(r, k) for k in open_keys)
        print(f"{os.path.basename(p)[:40]:40} {opt:>7} {total:>8.2f} {opn:>10.2f} {cheaper:>7} {dearer:>6}")


if __name__ == "__main__":
    if len(sys.argv) < 2:
        sys.exit(__doc__)
    main(sys.argv[1:])
