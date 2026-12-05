#!/usr/bin/env python3
"""Differential-test the integer product systems against z3.

`python3 run_diff.py NIXIE [seeds]` generates the systems of
`gen_products.py`, runs both solvers under a timeout, compares the verdicts
(`unknown` from either side is counted apart and never counts as agreement),
and validates every `sat` model Nixie reports against the system's own
predicates.  Prints the tally and the first disagreements by seed.

The benchmarking rules are in `agent/memory/guides/benchmarking.md`.
"""
import os
import subprocess
import sys
import tempfile

from gen_products import system, validate


def run(binary, path, timeout):
    try:
        out = subprocess.run(
            ["taskset", "-c", "3", binary, path],
            capture_output=True,
            text=True,
            timeout=timeout,
            env={**os.environ, "PATH": os.environ["PATH"]},
        )
        return out.stdout + out.stderr
    except subprocess.TimeoutExpired:
        return "timeout"


def verdict(text):
    for line in text.splitlines():
        line = line.strip()
        if line in ("sat", "unsat", "unknown", "timeout", "error"):
            return line
    return "none"


def main():
    nixie = sys.argv[1]
    seeds = int(sys.argv[2]) if len(sys.argv) > 2 else 4000
    z3 = subprocess.run(["which", "z3"], capture_output=True, text=True).stdout.strip()
    tally = {}
    disagreements = []
    invalid = []
    with tempfile.TemporaryDirectory() as tmp:
        for seed in range(seeds):
            text, checks, names = system(seed)
            path = os.path.join(tmp, f"s{seed}.smt2")
            with open(path, "w") as f:
                f.write(text)
            ours = run(nixie, path, 20)
            theirs = run(z3, path, 20)
            a, b = verdict(ours), verdict(theirs)
            key = f"nixie {a} / z3 {b}"
            tally[key] = tally.get(key, 0) + 1
            if a == "sat":
                if not validate(checks, names, ours):
                    invalid.append(seed)
            if a in ("sat", "unsat") and b in ("sat", "unsat") and a != b:
                disagreements.append(seed)
    for key in sorted(tally):
        print(f"{tally[key]:6d}  {key}")
    print(f"disagreements: {len(disagreements)} {disagreements[:10]}")
    print(f"invalid sat models: {len(invalid)} {invalid[:10]}")


if __name__ == "__main__":
    main()
