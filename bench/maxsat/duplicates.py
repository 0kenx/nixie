#!/usr/bin/env python3
"""Duplicate soft clauses in a WCNF sample, per instance and in total.

usage: python3 -I bench/maxsat/duplicates.py [INSTANCES]   (default bench/maxsat/instances)

A clause's canonical form is its sorted set of literals; a tautology is
dropped; a clause at or above the top weight is hard and not counted.  Prints
the soft clauses, the distinct ones, the repeats and their share, and the
instances with the most repeats.  This is the prevalence of the shape the
RC2 engine's soft-clause grouping folds (issue #217).
"""
import glob
import os
import sys


def parse(path):
    soft, top = [], None
    with open(path, errors="replace") as f:
        for line in f:
            if line.startswith("c") or not line.strip():
                continue
            if line.startswith("p"):
                parts = line.split()
                if len(parts) >= 5 and parts[1] == "wcnf":
                    top = int(parts[-1])
                continue
            parts = line.split()
            if top is None:
                w, lits = 1, parts
            else:
                w, lits = int(parts[0]), parts[1:]
            lits = [int(x) for x in lits if x != "0"]
            if top is not None and w >= top:
                continue  # hard
            s = set(lits)
            if any(-l in s for l in s):
                continue  # tautology
            soft.append(tuple(sorted(s)))
    return soft


def main():
    rows = []
    tot = dist = 0
    with_dups = 0
    root = sys.argv[1] if len(sys.argv) > 1 else os.path.join(os.path.dirname(__file__), "instances")
    for path in sorted(glob.glob(root + "/**/*.wcnf", recursive=True)):
        soft = parse(path)
        d = len(set(soft))
        rows.append((len(soft), d, path))
        tot += len(soft)
        dist += d
        if d < len(soft):
            with_dups += 1
    rows.sort(key=lambda r: r[0] - r[1], reverse=True)
    print(f"instances {len(rows)}  soft clauses {tot}  distinct {dist}  repeats {tot - dist}  "
          f"({100 * (tot - dist) / max(tot, 1):.1f}%)  instances with a repeat {with_dups}")
    print("instances with the most repeats (soft, distinct):")
    for n, d, p in rows[:12]:
        if n == d:
            break
        print(f"  {n:7d} {d:7d}  {p.split('instances/')[-1]}")


if __name__ == "__main__":
    main()
