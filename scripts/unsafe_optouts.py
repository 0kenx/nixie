#!/usr/bin/env python3
"""Audit the `unsafe_code` opt-outs of the library crates (ADR 0024).

A library crate denies or forbids `unsafe_code` at its root. A file that
needs an `unsafe` block opts out with `#[allow(unsafe_code, reason = "…")]`
(`reason =` inside the attribute, as the lint rule of the engineering page
asks of every opt-out) and a safety comment on each block. The opt-outs
are an audited list, kept here: a file outside it fails the gate, and so
does an opt-out without a reason. `just unsafe-gate` runs this.

    python3 scripts/unsafe_optouts.py
"""
from __future__ import annotations

import pathlib
import re
import sys

ROOT = pathlib.Path(__file__).resolve().parent.parent
CRATES = ["nixie-base", "nixie-core", "nixie-math", "nixie-sat", "nixie-theories", "nixie-solver", "nixie-nlsat", "nixie-proof", "nixie-spacer", "nixie-opt"]
# The audited files: the SAT core's clause arena and the cursor, trail and
# session kernels that index it; each block states its invariant.
AUDITED = {
    "nixie-sat/src/memory.rs",
    "nixie-sat/src/trail.rs",
    "nixie-sat/src/trail_propagation.rs",
    "nixie-sat/src/solver/watch_cursor.rs",
    "nixie-sat/src/solver/list_kernel.rs",
    "nixie-sat/src/solver/session_kernel.rs",
}
ALLOW = re.compile(r"#!?\[allow\(([^]]*)\)\]", re.S)


def main() -> int:
    status = 0
    seen: set[str] = set()
    for crate in CRATES:
        for path in sorted((ROOT / crate / "src").rglob("*.rs")):
            rel = path.relative_to(ROOT).as_posix()
            if rel.endswith("tests.rs") or "/tests/" in rel:
                continue
            text = path.read_text(encoding="utf-8", errors="replace")
            for m in ALLOW.finditer(text):
                if "unsafe_code" not in m.group(1):
                    continue
                seen.add(rel)
                if rel not in AUDITED:
                    print(f"error: {rel} allows unsafe_code and is not on the audited list of scripts/unsafe_optouts.py (spec/system/engineering.md §3.6)", file=sys.stderr)
                    status = 1
                if not re.search(r"reason\s*=", m.group(1)):
                    line = text.count("\n", 0, m.start()) + 1
                    print(f"error: {rel}:{line}: an unsafe_code opt-out without a reason (spec/system/engineering.md §3.6)", file=sys.stderr)
                    status = 1
    for rel in sorted(AUDITED - seen):
        print(f"note: {rel} is on the audited list and no longer opts out – remove it from scripts/unsafe_optouts.py", file=sys.stderr)
    if status:
        return 1
    print(f"unsafe-gate: {len(seen)} files opt out of deny(unsafe_code), all audited, every opt-out with its reason")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
