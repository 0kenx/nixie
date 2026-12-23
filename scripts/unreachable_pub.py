#!/usr/bin/env python3
"""Unreachable-public-API report (issue #58).

`dead_code` cannot see a `pub` item that is reachable from a crate root:
to rustc it is used, whether or not anything outside the crate names it.
This script closes that gap heuristically. For every `pub` item defined in
the library crates (`pub fn`, `pub struct`, `pub enum`, `pub trait`, `pub
type`, `pub const`, `pub static`), it asks whether the item's name appears
anywhere *outside its own crate* – in another workspace crate's sources,
the benches, the fuzz targets, or the examples – or is re-exported under a
`pub use` that is itself named outside. A name that does neither is
"unreachable": exported, documented, and called by nothing the workspace
ships.

The method is a name scan, not a type-directed one: an item whose name is
also a common word (`new`, `check`, `Solver`) is never reported, because a
name that short is used somewhere by coincidence. One type-directed rule
closes the gap a name scan has by construction: a type that is the type
of a public field of a struct or enum another crate names is reached with
it (`SatKnobs::factor_sched: FreshSchedule` – the table is built by
literal in other crates, which never write the field type's name). Those
items are counted on the report's third line and not as unreachable. Names of eight
characters or more that are not referenced outside their crate are listed
with their crate and file; `--crates` lists per-crate counts; the exit
status is 0 unless `--fail-over N` is given and the count exceeds N (a
ratchet: the number may go down freely, never up).

A `pub mod` is the second line of the same report (ADR 0023): a module
whose name no other crate's sources name is a module no product reaches,
and the items inside it are counted on their own. The module count has its
own ceiling (`--fail-over-mods N`), and a module behind a `pub(crate)` or
`pub(super)` is not public API, so it is not counted. The same holds for an
item: `pub(crate)`, `pub(super)` and `pub(in ..)` are not public, `dead_code`
already audits them, and only an unrestricted `pub` is counted (issue #129).
The method is a name scan: a `pub mod` inside a private module is listed
with the rest, and the reader decides.

    python3 scripts/unreachable_pub.py               # the report
    python3 scripts/unreachable_pub.py --crates      # per-crate counts
    python3 scripts/unreachable_pub.py --fail-over 600 --fail-over-mods 200   # ratchet
"""
from __future__ import annotations

import argparse
import collections
import pathlib
import re
import sys

ROOT = pathlib.Path(__file__).resolve().parent.parent
def consumers() -> list[pathlib.Path]:
    """Every workspace member's directory (the manifest's parent), plus the
    fuzz targets: where an item may be used. `cargo metadata` is the list of
    members, so a member added anywhere under the tree (`bench/z3_parity`,
    a new front end) is a consumer from the day it is added; the directory
    heuristic that preceded it saw only the members at the root."""
    import json
    import subprocess
    try:
        out = subprocess.run(
            ["cargo", "metadata", "--format-version", "1", "--no-deps"],
            cwd=ROOT, capture_output=True, text=True, check=True,
        ).stdout
        dirs = sorted({(ROOT / pathlib.Path(p["manifest_path"]).resolve().parent).resolve()
                       for p in json.loads(out)["packages"]})
    except (OSError, subprocess.CalledProcessError, ValueError, KeyError):
        dirs = [p.resolve() for p in ROOT.iterdir() if p.is_dir() and (p / "Cargo.toml").exists()]
    return dirs + [ROOT / "fuzz"]


LIBRARY = [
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
# Only an unrestricted `pub` is public API.
ITEM = re.compile(
    r"^\s*pub\s+(?:async\s+|unsafe\s+|const\s+)*(fn|struct|enum|trait|type|const|static)\s+([A-Za-z_][A-Za-z0-9_]*)",
    re.MULTILINE,
)
MODULE = re.compile(r"^\s*pub\s+mod\s+([A-Za-z_][A-Za-z0-9_]*)", re.MULTILINE)
# A braced `pub struct` / `pub enum` whose body is scanned for public fields.
ITEM_BODY = re.compile(r"^\s*pub\s+(?:struct|enum)\s+([A-Za-z_][A-Za-z0-9_]*)[^{;]*\{", re.MULTILINE)
FIELD = re.compile(r"^\s*pub\s+(?:r#)?[A-Za-z_][A-Za-z0-9_]*\s*:\s*([A-Za-z_][A-Za-z0-9_]*)", re.MULTILINE)
MIN_LEN = 8
# Words that are too generic to be a usable signal even when long.
COMMON = {"iter_mut", "into_iter", "from_str", "to_string", "from_str_radix", "as_str", "default"}


def sources(root: pathlib.Path) -> list[pathlib.Path]:
    return [p for p in root.rglob("*.rs") if "target" not in p.parts and "/.git/" not in str(p)]


def field_types(text: str, reached: set[str]) -> set[str]:
    """The names that are the type of a public field of a braced `pub struct`
    or `pub enum` in `text` whose own name is reached (another crate names
    it): a type reached only so is reached with its struct."""
    names: set[str] = set()
    for m in ITEM_BODY.finditer(text):
        if m.group(1) not in reached:
            continue
        depth, i = 0, m.end() - 1
        while i < len(text) and depth >= 0:
            depth += {"{": 1, "}": -1}.get(text[i], 0)
            i += 1
        body = text[m.end():i]
        names.update(FIELD.findall(body))
    return names


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("--crates", action="store_true", help="print per-crate counts only")
    ap.add_argument("--fail-over", type=int, default=None, help="exit 1 when more than N items are unreachable")
    ap.add_argument("--fail-over-mods", type=int, default=None, help="exit 1 when more than N public modules are unreachable")
    args = ap.parse_args()

    # Every identifier each consumer's sources name, as a set: one pass per
    # crate, then an O(1) membership test per item (a regex scan per item over
    # every other crate's text is minutes; this is seconds).
    IDENT = re.compile(r"[A-Za-z_][A-Za-z0-9_]*")
    consumer_idents: dict[str, set[str]] = {}
    for c in consumers():
        if not c.exists():
            continue
        idents: set[str] = set()
        for p in sources(c):
            idents.update(IDENT.findall(p.read_text(encoding="utf-8", errors="replace")))
        consumer_idents[c.name] = idents

    report: list[tuple[str, str, str, str]] = []
    modules: list[tuple[str, str, str, str]] = []
    through_fields: list[tuple[str, str, str, str]] = []
    for crate in LIBRARY:
        croot = ROOT / crate
        if not croot.exists():
            continue
        files = sources(croot / "src")
        outside = set().union(*(v for k, v in consumer_idents.items() if k != crate))
        texts = [(p, p.read_text(encoding="utf-8", errors="replace")) for p in files]
        as_field: set[str] = set()
        for _, text in texts:
            as_field.update(field_types(text, outside))
        for p, text in texts:
            for m in ITEM.finditer(text):
                kind, name = m.group(1), m.group(2)
                if len(name) < MIN_LEN or name in COMMON or name in outside:
                    continue
                if name in as_field:
                    through_fields.append((crate, str(p.relative_to(ROOT)), kind, name))
                    continue
                report.append((crate, str(p.relative_to(ROOT)), kind, name))
            for m in MODULE.finditer(text):
                name = m.group(1)
                if len(name) < MIN_LEN or name in COMMON or name in outside:
                    continue
                modules.append((crate, str(p.relative_to(ROOT)), "mod", name))
    report.extend(modules)

    if args.crates:
        for crate, n in sorted(collections.Counter(r[0] for r in report).items()):
            print(f"{crate:16} {n}")
        return 0
    for crate, path, kind, name in sorted(report):
        print(f"{crate:16} {kind:6} {name:40} {path}")
    print(f"\n{len(report) - len(modules)} public items with a name of {MIN_LEN}+ characters that no other crate's sources name, and {len(modules)} public modules no other crate names.", file=sys.stderr)
    print(f"{len(through_fields)} reached only as the type of a public field of an item another crate names:" + ("" if not through_fields else "\n" + "\n".join(f"{crate:16} {kind:6} {name:40} {path}" for crate, path, kind, name in sorted(through_fields))))
    if args.fail_over is not None and len(report) - len(modules) > args.fail_over:
        print(f"error: {len(report) - len(modules)} unreachable public items, above the ceiling of {args.fail_over}", file=sys.stderr)
        return 1
    if args.fail_over_mods is not None and len(modules) > args.fail_over_mods:
        print(f"error: {len(modules)} public modules no other crate names, above the ceiling of {args.fail_over_mods}", file=sys.stderr)
        return 1
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
