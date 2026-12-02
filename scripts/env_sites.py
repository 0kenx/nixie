#!/usr/bin/env python3
"""Census of the environment reads below the typed configuration (ADR 0028).

The typed `SolverConfig` is the library's interface and the variables are
the user's; a crate declares every variable it reads as a row of a knob
table (`nixie_base::knob_table!` in a `knobs.rs` or `diagnostics.rs`), and
the front end fills the table from the environment at a solver's
construction (`from_env`). Any other `env::{get, get_os, is_set, get_str}`
call site in a library crate's production code is plumbing the typed
interface does not reach yet. This script counts those per crate and fails
when a crate's count rises above its recorded ceiling: a ratchet, so the
backlog can only shrink as the plumbing is threaded. `just config-gate`
runs it with the ceilings recorded here.

    python3 scripts/env_sites.py
"""
from __future__ import annotations

import pathlib
import re
import sys

ROOT = pathlib.Path(__file__).resolve().parent.parent
# The ceilings at the time of the gate (ADR 0028): the count may fall freely.
CEILINGS = {"nixie-sat": 0, "nixie-solver": 0, "nixie-theories": 0, "nixie-core": 0}
READ = re.compile(r"\benv::(get|get_os|is_set|get_str)\(")
TABLE_FILE = re.compile(r"^(knobs|diagnostics)\.rs$")
# A read inside one of these is the declared form: the table's `from_env`,
# or a typed override's.
FROM_ENV = re.compile(r"\b(from_env|with_env_overrides|apply)\b")
CRATES = ["nixie-sat", "nixie-solver", "nixie-theories", "nixie-core", "nixie-base", "nixie-math", "nixie-nlsat", "nixie-proof", "nixie-spacer", "nixie-opt"]


def sources(crate: str) -> list[pathlib.Path]:
    return [
        p for p in sorted((ROOT / crate / "src").rglob("*.rs"))
        if not p.name.endswith("tests.rs") and "/tests/" not in p.as_posix() and "_tests.rs" not in p.name
    ]


def plumbing_sites(path: pathlib.Path) -> list[tuple[int, str]]:
    """The reads of `path` outside a knob table and outside a `from_env`."""
    text = path.read_text(encoding="utf-8", errors="replace")
    if TABLE_FILE.match(path.name):
        return []
    found = []
    for m in READ.finditer(text):
        before = text[: m.start()]
        fns = re.findall(r"\n\s*(?:pub(?:\([^)]*\))?\s+)?(?:const\s+)?fn\s+(\w+)", before)
        enclose = fns[-1] if fns else "?"
        if enclose in ("from_env", "with_env_overrides", "apply"):
            continue
        line = text.count("\n", 0, m.start()) + 1
        found.append((line, enclose))
    return found


def main() -> int:
    failed = False
    total = 0
    for crate in CRATES:
        sites = [(p, line, enclose) for p in sources(crate) for line, enclose in plumbing_sites(p)]
        n = len(sites)
        total += n
        ceiling = CEILINGS.get(crate, 0)
        if n > ceiling:
            failed = True
            print(f"error: {crate} reads the environment at {n} production sites outside a knob table, above its ceiling of {ceiling} – a new read below the typed configuration is not added; declare the knob as a row of the crate's table (spec/system/configuration.md §4.7)", file=sys.stderr)
        else:
            print(f"{crate:16} {n:4} environment reads outside a knob table (ceiling {ceiling})")
        if n and "--list" in sys.argv:
            for p, line, enclose in sites:
                print(f"{'':16}   {p.relative_to(ROOT / crate / 'src')}:{line} in {enclose}")
    if failed:
        return 1
    print(f"config-gate: {total} environment reads outside a knob table, none above its crate's ceiling")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
