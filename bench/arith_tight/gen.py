#!/usr/bin/env python3
"""The reproducer of issue #118: a closed cycle of `≤` bounds whose members
are UF arguments, and its controls.

    cycle N        – x0 <= x1 <= ... <= x(n-1) <= x0, f(x0) /= f(x(n-1)):
                     unsat; every pair is model-equal and every equality is
                     proved by the tight cycle
    chain N        – the same without the closing edge: sat (the model's
                     equality is accidental; nothing may be merged)
    cycle_ctl N    – the cycle with unrelated variables pinned to the same
                     value: not in the component, not merged
    offset N       – a tight cycle with a nonzero offset (a fixed
                     difference, not an equality): sat

Usage: gen.py SCRIPT N        (prints the script on stdout)
"""
import sys


def declares(n: int, sort: str = "Int") -> str:
    return "".join(f"(declare-const x{i} {sort})\n" for i in range(n))


def cycle(n: int) -> str:
    return (
        "(set-logic QF_UFIDL)\n(declare-fun f (Int) Int)\n"
        + declares(n)
        + "".join(f"(assert (<= x{i} x{i + 1}))\n" for i in range(n - 1))
        + f"(assert (<= x{n - 1} x0))\n"
        + f"(assert (not (= (f x0) (f x{n - 1}))))\n(check-sat)\n"
    )


def chain(n: int) -> str:
    return (
        "(set-logic QF_UFIDL)\n(declare-fun f (Int) Int)\n"
        + declares(n)
        + "".join(f"(assert (<= x{i} x{i + 1}))\n" for i in range(n - 1))
        + f"(assert (not (= (f x0) (f x{n - 1}))))\n(check-sat)\n"
    )


def cycle_ctl(n: int) -> str:
    extra = min(n, 8)
    return (
        "(set-logic QF_UFIDL)\n(declare-fun f (Int) Int)\n"
        + declares(n)
        + "".join(f"(declare-const y{j} Int)\n" for j in range(extra))
        + "".join(f"(assert (<= y{j} 0))\n(assert (<= 0 y{j}))\n" for j in range(extra))
        + "(assert (<= x0 0))\n"
        + "".join(f"(assert (<= x{i} x{i + 1}))\n" for i in range(n - 1))
        + f"(assert (<= x{n - 1} x0))\n"
        + f"(assert (not (= (f x0) (f x{n - 1}))))\n(check-sat)\n"
    )


def offset(n: int) -> str:
    # x0 <= x1 <= x2 <= x0 + 1 with the difference fixed at 1: x2 = x0 + 1.
    return (
        "(set-logic QF_UFIDL)\n(declare-fun f (Int) Int)\n"
        + declares(n)
        + "(assert (<= x0 x1))\n(assert (<= x1 x2))\n"
        + "(assert (<= (- x2 x0) 1))\n(assert (>= (- x2 x0) 1))\n"
        + "(assert (not (= (f x0) (f x1))))\n(check-sat)\n"
    )


if __name__ == "__main__":
    kind, n = sys.argv[1], int(sys.argv[2])
    print({"cycle": cycle, "chain": chain, "cycle_ctl": cycle_ctl, "offset": offset}[kind](n), end="")
