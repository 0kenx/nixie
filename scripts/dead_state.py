#!/usr/bin/env python3
"""Struct fields that are written but never read (issue #134's census).

`dead_code` cannot see a field whose only uses are writes: `self.queue.clear()`
is a use, `self.counter += 1` is a use. So a vestige of a removed feature
survives every other gate – #134's sweep found eighteen: two Nelson-Oppen
bookkeeping containers the theory manager cleared on every reset and nothing
else, a slack counter the tableau incremented and reset and never read, an
infeasibility slot only ever set to `None`, two NLSAT evaluator caches never
filled, an MBQI lazy instantiator never consulted.

Two rules, each certain:

1. *cleared only* – every access to the field's name, anywhere in its crate
   (tests included), is `.clear()`. Clearing a container nothing reads is a
   no-op; the field is dead whatever the struct derives.
2. *assigned only, in a struct without `Debug`* – every access is an
   assignment (`=`, `+=`, ...). A field nobody reads is dead, unless the
   struct's `Debug` / formatting output is where it is read, which a name
   scan cannot see – so structs deriving `Debug` (and `*Stats`) are exempt.

A field of reference or pointer type is exempt from both: a write through an
alias reaches the thing it borrows, which its owner reads.

The tally is by name per crate, which is conservative: a dead field that
shares its name with a live field of another struct in the same crate is
masked, not reported. Anything else counts as a read: `.insert()` (its
return value may be the point), `.len()`, `.take()`, a bare access.

    python3 scripts/dead_state.py            # lists what it finds, exit 1 if any
"""
from __future__ import annotations

import collections
import pathlib
import re
import sys

ROOT = pathlib.Path(__file__).resolve().parent.parent
CRATES = ["nixie-sat", "nixie-core", "nixie-theories", "nixie-nlsat", "nixie-solver", "nixie-cli", "nixie"]
STRUCT = re.compile(
    r"^[ \t]*(?:pub(?:\([^)]*\))?[ \t]+)?struct[ \t]+([A-Z][A-Za-z0-9_]*)[ \t]*(?:<[^>{]*>)?[ \t]*\{", re.M
)
ACCESS = re.compile(r"\.\s*([a-z_][a-z0-9_]*)\b\s*(?:\.\s*([a-z_]+)\s*\(|\()?")
ASSIGN_TAIL = re.compile(r"\s*(?:\[[^\]]*\])?\s*(?:\+=|-=|\*=|\|=|&=|=)(?![=>])")


def crate_files(crate: str) -> list[pathlib.Path]:
    src = ROOT / crate / "src"
    return sorted(src.rglob("*.rs")) if src.is_dir() else []


def struct_bodies(text: str) -> list[tuple[str, str, bool]]:
    """`(name, body, debug)` for every braced struct in `text`; `debug` is
    whether a `Debug` derive sits directly above it."""
    out = []
    for m in STRUCT.finditer(text):
        i = m.end() - 1
        depth = 0
        j = i
        while j < len(text):
            if text.startswith("//", j):
                j = text.index("\n", j)
                continue
            c = text[j]
            if c == "{":
                depth += 1
            elif c == "}":
                depth -= 1
                if depth == 0:
                    break
            elif c in "<(":
                depth += 1
            elif c in ">)":
                depth -= 1
            j += 1
        above = text[max(0, m.start() - 400) : m.start()]
        derive = above.rfind("#[derive", 0, m.start())
        debug = derive >= 0 and "Debug" in above[derive:]
        out.append((m.group(1), text[i + 1 : j], debug))
    return out


def field_types(body: str) -> dict[str, str]:
    """The fields of a struct body by name, with their type text. A field
    whose type starts with `&` or `*const` / `*mut` is an alias: a write
    through it reaches something else, so the rules do not apply to it."""
    body = re.sub(r"//[^\n]*", "", body)
    body = re.sub(r"#\[[^\]]*\]", "", body)
    types: dict[str, str] = {}
    depth = 0
    cur = ""
    for c in body + ",":
        if c in "<([{":
            depth += 1
        elif c in ">)]}":
            depth -= 1
        if c == "," and depth == 0:
            m = re.match(r"\s*(?:pub(?:\([^)]*\))?\s+)?([a-z_][a-z0-9_]*)\s*:\s*(.+)$", cur, re.S)
            if m:
                types[m.group(1)] = m.group(2).strip()
            cur = ""
            continue
        cur += c
    return types


def tally(crate: str) -> dict[str, collections.Counter]:
    """Per field name in the crate: how many accesses of each kind
    (`clear`, `assign`, `read`). One pass over the crate's files."""
    kinds: dict[str, collections.Counter] = collections.defaultdict(collections.Counter)
    for path in crate_files(crate):
        code = re.sub(r"//[^\n]*", "", path.read_text(encoding="utf-8", errors="replace"))
        for m in ACCESS.finditer(code):
            name = m.group(1)
            # An assignment writes the field: `.name = x`, `.name += x`, an
            # index or a slice in between allowed; `==` is a comparison.
            is_assign = ASSIGN_TAIL.match(code, m.end()) is not None
            if m.group(2):
                kind = "clear" if m.group(2) == "clear" else "read"
            elif is_assign:
                kind = "assign"
            else:
                kind = "read"
            kinds[name][kind] += 1
    return kinds


def main() -> int:
    found = 0
    for crate in CRATES:
        kinds = tally(crate)
        for path in crate_files(crate):
            text = path.read_text(encoding="utf-8", errors="replace")
            for name, body, debug in struct_bodies(text):
                if name.endswith("Stats"):
                    continue
                for field, ty in field_types(body).items():
                    if ty.startswith("&") or ty.startswith("*"):
                        continue
                    counts = kinds.get(field)
                    if not counts:
                        continue
                    if set(counts) == {"clear"}:
                        why = "cleared, never read"
                    elif not debug and set(counts) == {"assign"}:
                        why = "assigned, never read"
                    else:
                        continue
                    found += 1
                    print(f"{path.relative_to(ROOT).as_posix()}: {name}.{field}: {why} ({dict(counts)})")
    if found:
        print(
            "error: a field is written but never read – delete it with its writes (scripts/dead_state.py)",
            file=sys.stderr,
        )
        return 1
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
