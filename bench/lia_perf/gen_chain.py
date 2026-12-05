#!/usr/bin/env python3
"""The private strict chain of issue #101, and its projected form.

`chain_{sat,unsat}_{n}.smt2`: `x0 + 2y >= 0`, `y <= 0`, `xi < x(i+1)` for
i < n, `xn <= B`, with `B = n` (sat) and `B = n - 1` (unsat).  Every
interior variable occurs only in its two edge constraints, so the chain is
one endpoint bound in disguise: `x0 + n <= xn`.

`proj_{sat,unsat}_{n}.smt2`: the same endpoint constraints and that single
row – the ceiling a projection could reach.

Usage: `python3 gen_chain.py [n ...]` (default 250 500 1000), in the
directory the files are wanted in.
"""
import sys

HEADER = "(set-logic QF_LIA)\n(declare-fun y () Int)"


def chain(n, b):
    lines = [HEADER] + [f"(declare-fun x{i} () Int)" for i in range(n + 1)]
    lines += ["(assert (>= (+ x0 (* 2 y)) 0))", "(assert (<= y 0))"]
    lines += [f"(assert (< x{i} x{i + 1}))" for i in range(n)]
    lines += [f"(assert (<= x{n} {b}))", "(check-sat)"]
    if b == n:
        lines.append(f"(get-value (y x0 x{n}))")
    return "\n".join(lines) + "\n"


def projected(n, b):
    lines = [
        HEADER,
        "(declare-fun x0 () Int)",
        f"(declare-fun x{n} () Int)",
        "(assert (>= (+ x0 (* 2 y)) 0))",
        "(assert (<= y 0))",
        f"(assert (<= (+ x0 {n}) x{n}))",
        f"(assert (<= x{n} {b}))",
        "(check-sat)",
    ]
    if b == n:
        lines.append(f"(get-value (y x0 x{n}))")
    return "\n".join(lines) + "\n"


def main():
    sizes = [int(a) for a in sys.argv[1:]] or [250, 500, 1000]
    for n in sizes:
        for tag, b in (("sat", n), ("unsat", n - 1)):
            with open(f"chain_{tag}_{n}.smt2", "w") as f:
                f.write(chain(n, b))
            with open(f"proj_{tag}_{n}.smt2", "w") as f:
                f.write(projected(n, b))


if __name__ == "__main__":
    main()
