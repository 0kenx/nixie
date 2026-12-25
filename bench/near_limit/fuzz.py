#!/usr/bin/env python3
"""Random small QF_LIA / QF_NIA goals with constants near the limits of `i64`.

usage: fuzz.py BIN OUTDIR N [SEED]      keeps every goal the solver crashed on
                                        in OUTDIR, one line each on stdout;
                                        KEEP_ALL=1 in the environment keeps them all

The generator is seeded, so the same `N` and `SEED` are the same goals on
every binary: two builds are compared by the count and by the files kept.
A crash is any exit but 0 and the cap's, or a panic on stderr.  The cap is
five seconds a goal, eight at a time.  Nothing here needs the corpus or z3.

What it is for: the 64-bit rationals the arithmetic computes with overflow
in their own rounding and addition when a constant sits within a few units of
`i64::MIN` or `i64::MAX`, and the first of those crashes was found by hand
(2026-12-25; `agent/memory/studies/2026-12-25-near-limit-constants.md`).  The
regression file `nixie-solver/tests/near_limit_literal_regressions.rs` holds
the goals that stopped the tree then; this script says whether any still do.
"""
import os, random, subprocess, sys

B, OUT, N = sys.argv[1], sys.argv[2], int(sys.argv[3])
random.seed(int(sys.argv[4]) if len(sys.argv) > 4 else 1)
os.makedirs(OUT, exist_ok=True)
M = 2**63 - 1

def big():
    return random.choice([M, M - 1, M - 2, -M, -M + 1, 2**62, 2**62 + 1, -(2**62),
                          random.randint(M - 3000, M), random.randint(-M, -M + 3000),
                          random.randint(-2**40, 2**40), random.randint(-99, 99)])

def lin(k, nl):
    """A linear combination over k variables, optionally with one product."""
    terms = []
    for i in range(k):
        c = random.choice([1, -1, 2, 3, 5, 7, 9, -3, -7, 49, 51, 99])
        terms.append(f"(* {c} v{i})")
    if nl and k >= 2 and random.random() < 0.8:
        a, b = random.sample(range(k), 2)
        terms.append(f"(* {random.choice([1, -1, 2, 7, 51, 99])} v{a} v{b})")
    if random.random() < 0.3:
        terms.append(str(random.choice([1, -1, big()])))
    return "(+ " + " ".join(terms) + ")"

def goal(nl):
    k = random.randint(1, 4)
    logic = "QF_NIA" if nl else "QF_LIA"
    lines = [f"(declare-fun v{i} () Int)" for i in range(k)]
    for _ in range(random.randint(1, 5)):
        op = random.choice(["=", "<=", ">=", "<", ">"])
        lines.append(f"(assert ({op} {lin(k, nl)} {big()}))")
    if random.random() < 0.5:
        lines.append(f"(assert (>= v{random.randrange(k)} 0))")
    if random.random() < 0.3:
        x, y = random.sample(range(k), 2) if k >= 2 else (0, 0)
        lines.append(f"(assert (not (= v{x} v{y})))")
    if not nl and random.random() < 0.3:
        d = random.choice([2, 3, 7, 10])
        lines.append(f"(assert (= (div v{random.randrange(k)} {d}) {random.randint(-3, 3)}))")
    if random.random() < 0.3:
        lines.append(f"(assert (<= v0 {big()}))")
    return f"(set-logic {logic})\n" + "\n".join(lines) + "\n(check-sat)\n"

def run(path):
    try:
        p = subprocess.run(["timeout", "5", B, path], capture_output=True, text=True)
        return p.returncode, p.stderr
    except Exception as e:
        return 1, str(e)

from concurrent.futures import ThreadPoolExecutor
jobs = [(i, random.random() < 0.4) for i in range(N)]
texts = {i: goal(nl) for i, nl in jobs}
def one(i_nl):
    i, nl = i_nl
    path = os.path.join(OUT, f"g{i}.smt2")
    open(path, "w").write(texts[i])
    rc, err = run(path)
    if rc not in (0, 124) or "panicked" in err:
        first = [l for l in err.splitlines() if "panicked" in l][:1]
        return f"{path} rc={rc} {first[0][:90] if first else ''}"
    if not os.environ.get("KEEP_ALL"):
        os.remove(path)
    return None
with ThreadPoolExecutor(max_workers=8) as ex:
    for r in ex.map(one, jobs):
        if r:
            print(r, flush=True)
