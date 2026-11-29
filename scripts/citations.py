#!/usr/bin/env python3
"""Census of what production code cites as its rationale (ADR 0014).

A code comment states the invariant or the reason (the engineering page,
§6.4) and cites the decision record or the specification page that holds
the reason; a study or a handoff under `agent/memory/` is cited for the
measurement alone. This script counts, over the library crates' and the
bench crates' production sources (test modules excluded):

- the distinct `agent/memory/studies|handoffs/…md` paths cited, with the
  files that cite them;
- the distinct `spec/ADRs/…md` paths and `ADR NNNN` numbers cited, and the
  `spec/system/…md` pages.

`--fail-over N` fails when more than N distinct notes are cited (a ratchet:
the number may fall as conclusions move into decision records, never
rise). `just cite-gate` runs it with the recorded ceiling.

    python3 scripts/citations.py --fail-over 61
"""
from __future__ import annotations

import argparse
import collections
import pathlib
import re
import sys

ROOT = pathlib.Path(__file__).resolve().parent.parent
CRATES = [p for p in ROOT.iterdir() if p.is_dir() and (p / "Cargo.toml").exists() and (p / "src").is_dir()]
NOTE = re.compile(r"agent/memory/(?:studies|handoffs)/[A-Za-z0-9_./-]+\.md")
ADR_PATH = re.compile(r"spec/ADRs/[0-9]{4}-[a-z-]+\.md")
ADR_NUM = re.compile(r"\bADRs? [0-9]{4}\b")
PAGE = re.compile(r"spec/system/[a-z-]+\.md")


def sources(crate: pathlib.Path) -> list[pathlib.Path]:
    return [
        p for p in sorted((crate / "src").rglob("*.rs"))
        if not p.name.endswith("tests.rs") and "/tests/" not in p.as_posix() and "_tests.rs" not in p.name
    ]


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("--fail-over", type=int, default=None, help="exit 1 when more than N distinct notes are cited")
    ap.add_argument("--list", action="store_true", help="print every cited note with the files citing it")
    args = ap.parse_args()
    notes: dict[str, list[str]] = collections.defaultdict(list)
    adrs: set[str] = set()
    pages: set[str] = set()
    for crate in CRATES:
        for path in sources(crate):
            text = path.read_text(encoding="utf-8", errors="replace")
            for m in NOTE.finditer(text):
                notes[m.group(0)].append(f"{path.relative_to(ROOT).as_posix()}:{text.count(chr(10), 0, m.start()) + 1}")
            adrs.update(ADR_PATH.findall(text))
            adrs.update(f"ADR {n}" for n in ADR_NUM.findall(text) for n in [n[-4:]])
            pages.update(PAGE.findall(text))
    if args.list:
        for note, files in sorted(notes.items()):
            print(f"{note}\n    {' '.join(files)}")
    print(f"citations: {len(notes)} studies and handoffs cited for their measurements, {len(adrs)} decision records and {len(pages)} specification pages cited as the reason")
    if args.fail_over is not None and len(notes) > args.fail_over:
        print(f"error: {len(notes)} distinct notes cited by production code, above the ceiling of {args.fail_over} – fold the note's conclusion into the decision or the page it supports and cite that (spec/system/engineering.md §8.4)", file=sys.stderr)
        return 1
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
