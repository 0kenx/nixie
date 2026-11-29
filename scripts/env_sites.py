#!/usr/bin/env python3
"""Census of the environment reads below the typed configuration (ADR 0028).

The typed `SolverConfig` is the library's interface and the variables are
the user's; the one environment read at a solver's construction is
`SolverConfig::from_env()`. Every other `env::{get, get_os, is_set}` call
site in a library crate's production code is a heuristic the typed
interface does not expose yet. This script counts them per crate and fails
when a crate's count rises above its recorded ceiling: a ratchet, so the
backlog can only shrink as a knob becomes a typed field. `just config-gate`
runs it with the ceilings recorded here.

    python3 scripts/env_sites.py
"""
from __future__ import annotations

import pathlib
import re
import sys

ROOT = pathlib.Path(__file__).resolve().parent.parent
# The ceilings at the time of the gate (ADR 0028): the count may fall freely.
CEILINGS = {"nixie-sat": 159, "nixie-solver": 116, "nixie-theories": 47, "nixie-core": 1}
READ = re.compile(r"\benv::(get|get_os|is_set)\(")
CRATES = ["nixie-sat", "nixie-solver", "nixie-theories", "nixie-core", "nixie-base", "nixie-math", "nixie-nlsat", "nixie-proof", "nixie-spacer", "nixie-opt"]


def sources(crate: str) -> list[pathlib.Path]:
    return [
        p for p in sorted((ROOT / crate / "src").rglob("*.rs"))
        if not p.name.endswith("tests.rs") and "/tests/" not in p.as_posix() and "_tests.rs" not in p.name
    ]


def main() -> int:
    failed = False
    total = 0
    for crate in CRATES:
        n = sum(len(READ.findall(p.read_text(encoding="utf-8", errors="replace"))) for p in sources(crate))
        total += n
        ceiling = CEILINGS.get(crate, 0)
        if n > ceiling:
            failed = True
            print(f"error: {crate} reads the environment at {n} production sites, above its ceiling of {ceiling} – a new read below the typed configuration is not added; make the knob a `SolverConfig` field read in `from_env` (spec/system/configuration.md §4)", file=sys.stderr)
        else:
            print(f"{crate:16} {n:4} environment reads below the configuration (ceiling {ceiling})")
    if failed:
        return 1
    print(f"config-gate: {total} environment reads below the typed configuration, none above its crate's ceiling")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
