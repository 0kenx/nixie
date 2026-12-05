#!/usr/bin/env python3
"""The three incremental scripts of issue #72 (study
`agent/memory/studies/2026-11-30-perf-issues-71-83.md`), at a step count.

    growing  – LIA, one constraint and one `check-sat` per step; every
               check sees the whole context of the one before
    chain    – LIA, the growing context as one strict chain (issue #73's
               shape under the replay)
    assuming  – pure Boolean, `check-sat-assuming` after every step; every
               check is a `push`, an assertion and a `pop`
    pushpop  – LIA, a root assertion per step and a `(push)(assert)
               (check-sat)(pop)` probe on top of it

Usage: gen.py SCRIPT STEPS        (prints the script on stdout)
"""
import sys


def growing(n: int) -> str:
    out = ["(set-logic QF_LIA)"]
    for i in range(n):
        out.append(f"(declare-const x{i} Int)")
        out.append(f"(assert (>= x{i} {i}))")
        out.append("(check-sat)")
    return "\n".join(out) + "\n"


def chain(n: int) -> str:
    """The growing context whose every step is one more strict link of a
    chain: the replay of the k-th check re-pivots the whole chain (#73)."""
    out = ["(set-logic QF_LIA)", "(declare-const x0 Int)"]
    for i in range(1, n + 1):
        out.append(f"(declare-const x{i} Int)")
        out.append(f"(assert (>= x{i} (+ x{i-1} 1)))")
        out.append("(check-sat)")
    return "\n".join(out) + "\n"


def assuming(n: int) -> str:
    out = ["(set-logic QF_UF)"]
    for i in range(n):
        out.append(f"(declare-const p{i} Bool)")
        out.append(f"(declare-const q{i} Bool)")
    for i in range(n):
        out.append(f"(assert p{i})")
        out.append(f"(assert (=> p{i} q{i}))")
        out.append(f"(check-sat-assuming (q{i}))")
    return "\n".join(out) + "\n"


def pushpop(n: int) -> str:
    out = ["(set-logic QF_LIA)"]
    for i in range(n):
        out.append(f"(declare-const x{i} Int)")
        out.append(f"(assert (>= x{i} {i}))")
    for i in range(n):
        out.append("(push)")
        out.append(f"(assert (= x{i} {i}))")
        out.append("(check-sat)")
        out.append("(pop)")
    return "\n".join(out) + "\n"


if __name__ == "__main__":
    kind, n = sys.argv[1], int(sys.argv[2])
    print({"growing": growing, "chain": chain, "assuming": assuming, "pushpop": pushpop}[kind](n), end="")
