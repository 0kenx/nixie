#!/usr/bin/env python3
"""Assert the features each direct consumer of `nixie-solver` resolves when
it is built alone (ADR 0020).

A package built with `-p` is resolved on its own (resolver 2): it gets only
the features its own dependency declarations ask for, which a `--workspace
--all-features` build never sees, because there every member's request is
unified onto the same library crates. The solver as shipped is `std` +
`nlsat` – without `nlsat` the honesty gate answers `unknown` for nonlinear
atoms, so a binary built without it is a different solver from the one the
workspace recipes make. The `[workspace.dependencies]` entry cannot carry
the two features for everyone (a workspace dependency's features are
additive: a member cannot opt out of them, and the `no_std` roots must), so
every consumer states them in its manifest and this gate reads back what
cargo resolved.

For every member that depends on `nixie-solver` (and for `nixie-solver`
itself), `cargo tree -e features -i nixie-solver` lists the features the
consumer's own resolution turns on; each must include `std` and `nlsat`,
except the declared `no_std` roots, which must resolve neither. The gate is
metadata only: it compiles nothing. `just member-check` runs it and then
builds every member alone.

    python3 scripts/member_features.py            # the assertion
"""
from __future__ import annotations

import json
import pathlib
import re
import subprocess
import sys

ROOT = pathlib.Path(__file__).resolve().parent.parent
SOLVER = "nixie-solver"
SHIPPED = {"std", "nlsat"}
# The roots of the `no_std` configuration: their graph turns no library
# crate's `std` feature on by design (`just verify` builds and runs the
# second one).
NO_STD_ROOTS = {"nixie-nostd-smoke"}
FEATURE = re.compile(r'^' + re.escape(SOLVER) + r' feature "([^"]+)"$', re.MULTILINE)


def members() -> list[dict]:
    out = subprocess.run(
        ["cargo", "metadata", "--format-version", "1", "--no-deps"],
        cwd=ROOT, capture_output=True, text=True, check=True,
    ).stdout
    return json.loads(out)["packages"]


def resolved(consumer: str) -> set[str]:
    """The features `nixie-solver` resolves to when `consumer` is built alone."""
    out = subprocess.run(
        ["cargo", "tree", "-p", consumer, "-e", "features", "-i", SOLVER, "--depth", "1", "--prefix", "none"],
        cwd=ROOT, capture_output=True, text=True, check=True,
    ).stdout
    return set(FEATURE.findall(out))


def main() -> int:
    pkgs = members()
    names = {p["name"] for p in pkgs}
    consumers = sorted(
        p["name"] for p in pkgs
        if any(d["name"] == SOLVER and d["kind"] is None for d in p["dependencies"])
    )
    if SOLVER in names:
        consumers.append(SOLVER)
    failed = False
    for c in consumers:
        feats = resolved(c)
        if c in NO_STD_ROOTS:
            ok = not (feats & SHIPPED)
            want = "neither `std` nor `nlsat`"
        else:
            ok = SHIPPED <= feats
            want = " and ".join(f"`{f}`" for f in sorted(SHIPPED))
        print(f"{c:18} nixie-solver features: {', '.join(sorted(feats)) or '–'}")
        if not ok:
            failed = True
            print(f"error: `{c}` built alone resolves nixie-solver without {want} – state the request in its manifest (ADR 0020, spec/system/engineering.md §1.7)", file=sys.stderr)
    if failed:
        return 1
    print(f"member features: {len(consumers)} direct consumers of nixie-solver resolve the solver as shipped (`std` + `nlsat`), the no_std roots excepted")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
