#!/usr/bin/env python3
"""Seeded random integer product systems – the shapes of issue #100.

`system(seed)` returns an SMT-LIB QF_NIA text and, beside every constraint,
a Python predicate over the variable assignment, so a reported model can be
validated without a solver.  The shapes: signed edges (`u*v = c`, both
signs and zero), self-products (`u*u = c`), parallel edges (two constants on
one pair), cycles of length 2–4 with random parity, disconnected
components, and beside them linear bounds, one linear equation, and an
occasional product inequality (which the divisor split must leave alone).
With seed % 5 == 0 every variable is positive (issue #75's version).

Usage: `python3 gen_products.py SEED` prints the SMT-LIB text.
"""
import random


def system(seed):
    rng = random.Random(seed)
    n = rng.randint(2, 8)
    positive = seed % 5 == 0
    names = [f"x{i}" for i in range(n)]
    lines = ["(set-logic QF_NIA)"] + [f"(declare-const {v} Int)" for v in names]
    checks = []
    if positive:
        for v in names:
            lines.append(f"(assert (> {v} 0))")
            checks.append(lambda a, v=v: a[v] > 0)
    # Partition into components; each gets a connected graph of product edges.
    order = names[:]
    rng.shuffle(order)
    components = []
    while order:
        size = min(len(order), rng.randint(1, 4))
        components.append(order[:size])
        order = order[size:]

    def edge(u, v, c, exponent=1):
        lines.append(f"(assert (= (* {u} {v}) {c}))")
        if exponent == 1:
            checks.append(lambda a, u=u, v=v, c=c: a[u] * a[v] == c)
        else:
            checks.append(lambda a, u=u, c=c: a[u] * a[u] == c)

    for comp in components:
        k = len(comp)
        # A path, then the parity-random closing edge(s): a cycle of even
        # length needs the product of its constants positive; odd, any sign.
        consts = [rng.choice([-6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6]) for _ in range(max(k - 1, 0))]
        for i in range(k - 1):
            edge(comp[i], comp[i + 1], consts[i])
        if k >= 2 and rng.random() < 0.7:
            prod = 1
            for c in consts:
                prod *= c
            closing = rng.choice([-6, -5, -4, -3, -2, -1, 1, 2, 3, 4, 5, 6])
            if k % 2 == 0 and prod * closing < 0 and rng.random() < 0.5:
                closing = -closing  # make the even cycle satisfiable half the time
            edge(comp[0], comp[-1], closing)
        if k == 1 and rng.random() < 0.5:
            # A self-product on an isolated variable.
            edge(comp[0], comp[0], rng.choice([0, 1, 4, 9]), exponent=2)
        if k >= 2 and rng.random() < 0.3:
            # A parallel edge: a second constant on one pair.
            edge(comp[0], comp[1], rng.choice([-4, -1, 0, 1, 2, 6]))
    # Linear bounds on some variables.
    for v in names:
        if rng.random() < 0.4:
            lo = rng.randint(-6, 2)
            hi = lo + rng.randint(0, 8)
            lines.append(f"(assert (>= {v} {lo}))")
            lines.append(f"(assert (<= {v} {hi}))")
            checks.append(lambda a, v=v, lo=lo, hi=hi: lo <= a[v] <= hi)
    # One linear equation over two variables.
    if n >= 2 and rng.random() < 0.5:
        u, v = rng.sample(names, 2)
        k = rng.randint(-5, 5)
        lines.append(f"(assert (= (+ {u} {v}) {k}))")
        checks.append(lambda a, u=u, v=v, k=k: a[u] + a[v] == k)
    # An occasional product inequality: not a fixed product.
    if n >= 2 and rng.random() < 0.3:
        u, v = rng.sample(names, 2)
        k = rng.randint(-3, 3)
        lines.append(f"(assert (>= (* {u} {v}) {k}))")
        checks.append(lambda a, u=u, v=v, k=k: a[u] * a[v] >= k)
    lines.append("(check-sat)")
    lines.append("(get-value (" + " ".join(names) + "))")
    return "\n".join(lines) + "\n", checks, names


def validate(checks, names, text):
    """The assignment in a `get-value` reply, or `None` if it fails a check."""
    import re

    values = {name: int(v) for name, v in re.findall(r"\((x\d+) (-?\d+)\)", text)}
    if set(values) != set(names):
        return False
    return all(check(values) for check in checks)


if __name__ == "__main__":
    import sys

    print(system(int(sys.argv[1]))[0], end="")
