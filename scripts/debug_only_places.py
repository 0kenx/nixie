#!/usr/bin/env python3
"""The ledger of debug-only checks – `spec/system/verification.md` §2.7.

A `debug_assert!` compiles to nothing in an optimized build, and so does
the code behind `#[cfg(debug_assertions)]` (or guarded by
`cfg!(debug_assertions)`).  In a debug build a false check is a loud panic;
in a release build whatever the check feared simply happens.  The rule is
that a check whose failure would be a wrong verdict is an `assert!`, and a
`debug_assert!` stays only with a row saying what the worst outcome in a
release build is and what catches it.  The rows are the ledger,
`agent/memory/debug-only-ledger.md`; this script counts the places and
holds the ledger to them.  `just debug-only-gate` runs the check.

    python3 scripts/debug_only_places.py            # the check
    python3 scripts/debug_only_places.py --list     # the places, one per row
    python3 scripts/debug_only_places.py --skeleton # the ledger's rows, to fill in

A *place* is an item of a library crate's production code: the function that
holds the checks, or the nearest item for a `cfg` attribute on something
else.  Test code (a `tests.rs`, a `tests/` directory, a `#[cfg(test)]`
item) is not counted: a debug assertion in a test is an assertion.
"""

from __future__ import annotations

import pathlib
import re
import sys

ROOT = pathlib.Path(__file__).resolve().parent.parent
LEDGER = ROOT / "agent" / "memory" / "debug-only-ledger.md"
CRATES = [
    "nixie-base",
    "nixie-core",
    "nixie-math",
    "nixie-sat",
    "nixie-nlsat",
    "nixie-theories",
    "nixie-solver",
    "nixie-proof",
    "nixie-spacer",
    "nixie-opt",
]
KINDS = ("assert", "cfg")

ASSERT = re.compile(r"\bdebug_assert(?:_eq|_ne|_matches)?!")
# A `cfg(...)` / `cfg!(...)` whose condition turns on debug assertions,
# alone or inside `all(...)` / `any(...)`; `not(debug_assertions)` is the
# release-only twin and is not a debug-only place.
DEBUG_CFG = re.compile(r"cfg!?\(\s*(?:all|any)?\(?[^()]*\)?\s*\)")
NOT_DEBUG = re.compile(r"not\(\s*debug_assertions\s*\)")


def is_debug_cfg(text: str) -> bool:
    return "debug_assertions" in text and not NOT_DEBUG.search(text)
TEST_CFG = re.compile(r"#\[\s*cfg\(\s*(?:all\(\s*)?test\b")


def blank_comments(lines: list[str]) -> list[str]:
    """The lines with their comments blanked: `// …` and `/* … */`, outside
    string and character literals."""
    out: list[str] = []
    in_block = False
    for line in lines:
        kept = []
        at = 0
        quote = None
        while at < len(line):
            two = line[at : at + 2]
            char = line[at]
            if in_block:
                if two == "*/":
                    in_block = False
                    at += 2
                else:
                    at += 1
                continue
            if quote:
                if char == "\\":
                    kept.append(two)
                    at += 2
                    continue
                if char == quote:
                    quote = None
                kept.append(char)
                at += 1
                continue
            if two == "//":
                break
            if two == "/*":
                in_block = True
                at += 2
                continue
            if char in "\"'":
                quote = char
            kept.append(char)
            at += 1
        out.append("".join(kept))
    return out


def item_end(lines: list[str], at: int) -> int:
    """The last line of the item that starts at `at` (its brace closes, or
    the line ends with `;`)."""
    if "{" not in lines[at]:
        return at
    depth = 0
    for index in range(at, len(lines)):
        for char in lines[index]:
            if char == "{":
                depth += 1
            elif char == "}":
                depth -= 1
        if depth <= 0:
            return index
    return len(lines) - 1


def production_lines(text: str) -> list[tuple[int, str]]:
    """`(line number, code)` for the lines of production code: comments
    blanked, and every `#[cfg(test)]` item dropped with its body."""
    lines = blank_comments(text.split("\n"))
    keep = [True] * len(lines)
    for index, line in enumerate(lines):
        if not TEST_CFG.search(line):
            continue
        # The item follows the attribute: the next line that is not one.
        target = index + 1
        while target < len(lines) and lines[target].strip().startswith("#["):
            target += 1
        if target >= len(lines):
            continue
        for at in range(index, item_end(lines, target) + 1):
            keep[at] = False
    return [(index, line) for index, line in enumerate(lines) if keep[index]]


def is_test_file(rel: str) -> bool:
    name = rel.rsplit("/", 1)[-1]
    return (
        name in ("tests.rs", "test.rs")
        or name.endswith("_tests.rs")
        or "/tests/" in rel
        or rel.startswith("tests/")
    )


def item_name(line: str) -> tuple[str, str] | None:
    """`(kind, name)` of the item a line declares, if it declares one."""
    stripped = line.strip()
    head = re.match(
        r"(?:pub(?:\([^)]*\))?\s+)?(?:default\s+)?(?:const\s+)?(?:async\s+)?"
        r"(?:unsafe\s+)?(?:extern\s*\"[^\"]*\"\s+)?(fn|impl|mod|struct|enum|trait|const|static|type|macro_rules!)\b!?",
        stripped,
    )
    if not head:
        return None
    kind = head.group(1)
    rest = stripped[head.end() :]
    if kind == "impl":
        after_for = re.search(r"\bfor\s+([A-Za-z_]\w*)", rest)
        name = after_for.group(1) if after_for else None
        if name is None:
            first = re.match(r"\s*(?:<[^>]*>\s*)?([A-Za-z_]\w*)", rest)
            name = first.group(1) if first else "?"
        return kind, name
    match = re.match(r"\s+([A-Za-z_]\w*)", rest)
    return (kind, match.group(1)) if match else None


def enclosing(lines: list[tuple[int, str]], site: int, kind: str) -> str:
    """The item holding the site at `lines[site]`: its function for a check,
    the nearest item for an attribute."""
    site_indent = len(lines[site][1]) - len(lines[site][1].lstrip())
    for at in range(site, -1, -1):
        _, line = lines[at]
        declared = item_name(line)
        if declared is None:
            continue
        indent = len(line) - len(line.lstrip())
        if indent >= site_indent and not (kind == "cfg" and indent == site_indent and at == site):
            continue
        if kind == "assert" and declared[0] != "fn":
            continue
        return declared[1]
    return "<module level>"


def scan(with_sites: bool = False):
    places: dict[tuple[str, str, str, str], int] = {}
    sites: list[tuple[str, str, str, str, int, str]] = []
    for crate in CRATES:
        base = ROOT / crate / "src"
        if not base.is_dir():
            continue
        for path in sorted(base.rglob("*.rs")):
            rel = path.relative_to(ROOT / crate).as_posix()
            if is_test_file(rel):
                continue
            lines = production_lines(path.read_text(encoding="utf-8", errors="replace"))
            for index, (_, line) in enumerate(lines):
                for kind, pattern in (("assert", ASSERT), ("cfg", DEBUG_CFG)):
                    found = pattern.findall(line)
                    if kind == "cfg":
                        found = [text for text in found if is_debug_cfg(text)]
                    hits = len(found)
                    if hits:
                        key = (crate, rel, enclosing(lines, index, kind), kind)
                        places[key] = places.get(key, 0) + hits
                        if with_sites:
                            sites.append((*key, lines[index][0] + 1, line.strip()))
    return (places, sites) if with_sites else places


# ======== the ledger ========


def ledger_rows() -> dict[tuple[str, str, str, str], dict[str, str]]:
    rows: dict[tuple[str, str, str, str], dict[str, str]] = {}
    for line in LEDGER.read_text(encoding="utf-8").splitlines():
        if not line.startswith("| `"):
            continue
        cells = [cell.strip() for cell in line.strip().strip("|").split("|")]
        if len(cells) < 7:
            continue
        crate = cells[0].strip("`")
        file = cells[1].strip("`")
        item = cells[2].strip("`")
        # One letter classes both kinds; `A/B` classes the checks A and the
        # cfg sites B.
        letters = cells[5].split("/")
        letters = (letters + letters[:1])[: len(KINDS)]
        for kind, count, cls in zip(KINDS, (cells[3], cells[4]), letters):
            number = int(count) if count.isdigit() else 0
            key = (crate, file, item, kind)
            if number:
                rows[key] = {"count": number, "class": cls.strip(), "words": cells[6]}
    return rows


def check(places) -> int:
    status = 0
    rows = ledger_rows()
    for key in sorted(places):
        row = rows.get(key)
        if row is None:
            status = 1
            print(
                f"error: unrowed: `{key[0]}` `{key[1]}` `{key[2]}` {key[3]} × {places[key]} "
                "– add a row to agent/memory/debug-only-ledger.md (spec/system/verification.md §2.7)",
                file=sys.stderr,
            )
        elif int(row["count"]) != places[key]:
            status = 1
            print(
                f"error: count moved: `{key[0]}` `{key[1]}` `{key[2]}` {key[3]}: "
                f"{places[key]} in the tree, {row['count']} in the ledger – rewrite the row",
                file=sys.stderr,
            )
        if row is not None and not row["class"]:
            status = 1
            print(f"error: `{key[1]}` `{key[2]}` {key[3]}: a row with no class", file=sys.stderr)
    for key in sorted(rows):
        if key not in places:
            status = 1
            print(
                f"error: stale row: `{key[0]}` `{key[1]}` `{key[2]}` {key[3]} is in the ledger "
                "and not in the tree – remove the row",
                file=sys.stderr,
            )
    if status:
        return 1
    counted = sum(places.values())
    classes: dict[str, int] = {}
    for key, row in rows.items():
        classes[row["class"]] = classes.get(row["class"], 0) + int(row["count"])
    listed = ", ".join(f"{letter} {classes[letter]}" for letter in sorted(classes))
    print(
        f"debug-only-gate: {counted} debug-only places in {len(places)} items, every one row; "
        f"by class: {listed}"
    )
    return 0


def main() -> int:
    if "--sites" in sys.argv:
        _, sites = scan(with_sites=True)
        for crate, file, item, kind, number, code in sites:
            print(f"{crate}\t{file}:{number}\t{item}\t{kind}\t{code[:150]}")
        return 0
    places = scan()
    if "--list" in sys.argv:
        for key in sorted(places):
            print(f"{key[0]}\t{key[1]}\t{key[2]}\t{key[3]}\t{places[key]}")
        return 0
    if "--skeleton" in sys.argv:
        both: dict[tuple[str, str, str], dict[str, int]] = {}
        for (crate, file, item, kind), count in places.items():
            both.setdefault((crate, file, item), {"assert": 0, "cfg": 0})[kind] = count
        for (crate, file, item), counts in sorted(both.items()):
            print(f"| `{crate}` | `{file}` | `{item}` | {counts['assert']} | {counts['cfg']} |  |  |")
        return 0
    if not LEDGER.is_file():
        print(f"error: {LEDGER.relative_to(ROOT)} is missing", file=sys.stderr)
        return 1
    return check(places)


if __name__ == "__main__":
    raise SystemExit(main())
