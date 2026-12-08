#!/usr/bin/env python3
"""Fuzz of nixie's finite sets against a brute-force oracle (issue #194).

Generates small quantifier-free set formulas: three set variables, the
empty set, `set.union` / `set.inter` / `set.minus` to depth two, `=` and
`set.subset` atoms in both polarities under `and` / `or`, and a few
variables pinned to the empty set (the shape of issue #194). With `elems`
as the mode, two `Int` variables join as members and singletons.

The oracle needs no reference solver. Without cardinality, such a formula
is satisfiable iff it is with each of the seven Venn regions of three sets
holding at most one anonymous element, beside wherever the two named
elements sit (in one of eight regions each, equal or not): at most
2^7 * 72 assignments, each evaluated directly.

Protocol:
  - a decisive verdict that differs from the oracle's is a soundness
    failure (`WRONG`, exit 1);
  - `unknown` is counted per expected verdict, never a match;
  - a timeout (30 s) is counted as `timeout`.

A case the binary does not decide as the oracle does is left in
`<out>/<mode>/<seed>.smt2`.

Usage: python3 bench/differential/set_venn_fuzz.py [nixie] [N] [free|elems] [out-dir]
"""
import collections
import os
import random
import subprocess
import sys
from concurrent.futures import ThreadPoolExecutor

NIXIE = sys.argv[1] if len(sys.argv) > 1 else "target/release/nixie"
N = int(sys.argv[2]) if len(sys.argv) > 2 else 1000
MODE = sys.argv[3] if len(sys.argv) > 3 else "free"
OUT = sys.argv[4] if len(sys.argv) > 4 else "/tmp/set_venn_fuzz"
ELEMS = MODE == "elems"
VARS = ["p", "q", "r"]
TIMEOUT = 30


def term(rng, depth):
    if depth == 0 or rng.random() < 0.35:
        if ELEMS and rng.random() < 0.25:
            return ("single", rng.choice(["x", "y"]))
        return rng.choice(VARS + ["E"])
    op = rng.choice(["union", "inter", "minus"])
    return (op, term(rng, depth - 1), term(rng, depth - 1))


def atom(rng):
    if ELEMS and rng.random() < 0.3:
        a = ("member", rng.choice(["x", "y"]), term(rng, 2))
    else:
        a = (rng.choice(["=", "=", "subset"]), term(rng, 2), term(rng, 2))
    return ("not", a) if rng.random() < 0.5 else a


def formula(rng, depth=1):
    if depth == 0 or rng.random() < 0.6:
        return atom(rng)
    return (rng.choice(["and", "or"]), formula(rng, depth - 1), formula(rng, depth - 1))


def smt(t):
    if t == "E":
        return "(as set.empty (Set Int))"
    if isinstance(t, str):
        return t
    if t[0] == "single":
        return f"(set.singleton {t[1]})"
    if t[0] == "member":
        return f"(set.member {t[1]} {smt(t[2])})"
    op = {
        "union": "set.union",
        "inter": "set.inter",
        "minus": "set.minus",
        "subset": "set.subset",
    }.get(t[0], t[0])
    return "(" + op + " " + " ".join(smt(x) for x in t[1:]) + ")"


def ev(t, env):
    if t == "E":
        return frozenset()
    if isinstance(t, str):
        return env[t]
    op = t[0]
    if op == "not":
        return not ev(t[1], env)
    if op == "and":
        return ev(t[1], env) and ev(t[2], env)
    if op == "or":
        return ev(t[1], env) or ev(t[2], env)
    if op == "single":
        return frozenset([env[t[1]]])
    if op == "member":
        return env[t[1]] in ev(t[2], env)
    a, b = ev(t[1], env), ev(t[2], env)
    if op == "union":
        return a | b
    if op == "inter":
        return a & b
    if op == "minus":
        return a - b
    if op == "=":
        return a == b
    return a <= b


def oracle(asserts):
    places = [(None, None)]
    if ELEMS:
        places = [(rx, ry) for rx in range(8) for ry in list(range(8)) + ["same"]]
    for mask in range(1 << 7):
        live = [i + 1 for i in range(7) if mask >> i & 1]
        for rx, ry in places:
            env = {}
            for k, v in enumerate(VARS):
                points = {r for r in live if r >> k & 1}
                if rx is not None:
                    if rx >> k & 1:
                        points.add("x")
                    if ry != "same" and ry >> k & 1:
                        points.add("y")
                env[v] = frozenset(points)
            if rx is not None:
                env["x"] = "x"
                env["y"] = "x" if ry == "same" else "y"
            if all(ev(a, env) for a in asserts):
                return "sat"
    return "unsat"


def case(seed):
    rng = random.Random(seed)
    asserts = []
    for v in VARS:
        if rng.random() < 0.4:
            asserts.append(("=", v, "E") if rng.random() < 0.5 else ("=", "E", v))
    asserts += [formula(rng) for _ in range(rng.randint(1, 3))]
    text = "(set-logic ALL)\n(declare-fun x () Int)\n(declare-fun y () Int)\n"
    text += "".join(f"(declare-fun {v} () (Set Int))\n" for v in VARS)
    text += "".join(f"(assert {smt(a)})\n" for a in asserts) + "(check-sat)\n"
    return text, oracle(asserts)


def run(path):
    try:
        out = subprocess.run(
            [NIXIE, path], capture_output=True, text=True, timeout=TIMEOUT
        ).stdout
    except subprocess.TimeoutExpired:
        return "timeout"
    words = out.split()
    for verdict in ("unsat", "sat", "unknown"):
        if verdict in words:
            return verdict
    return "other"


def one(seed):
    text, want = case(seed)
    path = os.path.join(OUT, MODE, f"{seed}.smt2")
    with open(path, "w") as f:
        f.write(text)
    got = run(path)
    if got == want:
        os.remove(path)
    return seed, want, got


def main():
    os.makedirs(os.path.join(OUT, MODE), exist_ok=True)
    tally = collections.Counter()
    wrong = 0
    with ThreadPoolExecutor(6) as pool:
        for seed, want, got in pool.map(one, range(N)):
            tally[(want, got)] += 1
            if got in ("sat", "unsat") and got != want:
                wrong += 1
                print(f"WRONG seed {seed}: the oracle says {want}, nixie {got}")
    for (want, got), count in sorted(tally.items()):
        print(f"{want:>5} -> {got:<7} {count}")
    print(f"{N} cases ({MODE}), {wrong} wrong")
    sys.exit(1 if wrong else 0)


main()
