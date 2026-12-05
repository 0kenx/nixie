#!/usr/bin/env python3
"""Census of the flat god structs' fields (ADR 0029 / issue #134).

Decision 0012 split the two large `impl Solver` blocks into child files
that open with `use super::*`; it split the files, not the responsibility,
and each `Solver` stayed one flat struct of fields that every continuation
file sees whole. This script counts, for each struct it knows – the two
`Solver`s and the five theory god structs of #134 (`TheoryManager`,
`EufSolver`, `BvSolver`, `Simplex`, `NlsatSolver`) – the fields, how many
are `pub(super)`/`pub(crate)` (seen by every continuation), how many are
private, and how many each continuation file references as `self.<field>`;
and how many fields exactly one file references – a component with one
owner, stored in the wrong struct. `--fail-over sat=29,solver=35,euf=37`
fails when a struct's field count or its `pub(super)` count rises above the
recorded ceiling (a ratchet: a component extracted moves fields out of the
struct and the number falls).

    python3 scripts/solver_fields.py --fail-over sat=29,solver=35 --fail-over-super sat=29,solver=32
"""
from __future__ import annotations

import argparse
import collections
import pathlib
import re
import sys

ROOT = pathlib.Path(__file__).resolve().parent.parent
# key -> (struct, file). The struct is declared as `pub struct X {`,
# `pub(crate) struct X<'a> {` or the like, once, in the file.
STRUCTS = {
    "sat": ("Solver", ROOT / "nixie-sat/src/solver/mod.rs"),
    "solver": ("Solver", ROOT / "nixie-solver/src/solver/mod.rs"),
    "theory_manager": ("TheoryManager", ROOT / "nixie-solver/src/solver/theory_manager.rs"),
    "euf": ("EufSolver", ROOT / "nixie-theories/src/euf/solver.rs"),
    "bv": ("BvSolver", ROOT / "nixie-theories/src/bv/solver.rs"),
    "simplex": ("Simplex", ROOT / "nixie-theories/src/arithmetic/simplex/mod.rs"),
    "nlsat": ("NlsatSolver", ROOT / "nixie-nlsat/src/solver/mod.rs"),
}
COMPONENT_CEILING = 40


def struct_body(text: str, struct: str) -> str:
    """The text between the braces of `struct`'s definition (doc comments stripped)."""
    m = re.search(r"\bstruct " + re.escape(struct) + r"(?:<[^>]*>)?\s*\{", text)
    if not m:
        raise SystemExit(f"struct {struct} not found")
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
                return text[i + 1 : j]
        elif c in "<(":
            depth += 1
        elif c in ">)":
            depth -= 1
        j += 1
    raise SystemExit(f"struct {struct} does not close")


FIELD = re.compile(r"^\s*((?:pub(?:\([^)]*\))?\s+)?[a-z_][a-z0-9_]*)\s*:\s*(?:.+,)?\s*$")


def fields_of(body: str) -> list[tuple[str, str]]:
    """The `(visibility, name)` of every field, splitting on the commas that
    separate fields (a type may span lines and hold commas of its own)."""
    # Doc comments and attributes go first: a brace or comma inside one is
    # prose or configuration, not a field.
    body = re.sub(r"//[^\n]*", "", body)
    body = re.sub(r"#\[[^\]]*(?:\][^\],)]*)?\]", "", body)
    out = []
    depth = 0
    cur = ""
    for c in body:
        if c in "<([{":
            depth += 1
        elif c in ">)]}":
            depth -= 1
        if c == "," and depth == 0:
            out.append(cur)
            cur = ""
            continue
        cur += c
    fields = []
    for f in out:
        f = re.sub(r"\s+", " ", f).strip()
        m = FIELD.match(f.strip() + ",")
        if not m:
            if f:
                raise SystemExit(f"unparsed field: {f!r}")
            continue
        vis = re.match(r"(pub(?:\([^)]*\))?\s+)?([a-z_][a-z0-9_]*)", m.group(1))
        fields.append(((vis.group(1) or "").strip(), vis.group(2)))
    return fields


def production_files(crate_src: pathlib.Path) -> list[pathlib.Path]:
    return [
        p for p in sorted(crate_src.rglob("*.rs"))
        if not p.name.endswith("tests.rs") and "/tests/" not in p.as_posix() and "_tests.rs" not in p.name
    ]


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("--fail-over", default=None, help="field-count ceilings, `sat=n,solver=n`")
    ap.add_argument("--fail-over-super", default=None, help="pub(super)/pub(crate) field ceilings, `sat=n,solver=n`")
    args = ap.parse_args()
    ceilings = dict(pair.split("=") for pair in args.fail_over.split(",")) if args.fail_over else {}
    super_ceilings = dict(pair.split("=") for pair in args.fail_over_super.split(",")) if args.fail_over_super else {}
    failed = False
    for key, (struct, path) in STRUCTS.items():
        crate = path.relative_to(ROOT).parts[0]
        name = f"{crate}::{struct}"
        text = path.read_text(encoding="utf-8", errors="replace")
        fields = fields_of(struct_body(text, struct))
        crate_src = ROOT / crate / "src"
        texts = {p: p.read_text(encoding="utf-8", errors="replace") for p in production_files(crate_src)}
        single = 0
        per_file: dict[str, int] = collections.Counter()
        for _, f in fields:
            pat = re.compile(r"self\." + re.escape(f) + r"\b")
            files = [p for p, t in texts.items() if pat.search(t)]
            if len(files) == 1:
                single += 1
                per_file[files[0].relative_to(crate_src).as_posix()] += 1
        n_super = sum(1 for v, _ in fields if v and v != "pub ")
        n_private = sum(1 for v, _ in fields if not v)
        ceiling = int(ceilings.get(key, 10**9))
        super_ceiling = int(super_ceilings.get(key, 10**9))
        flag = ""
        if len(fields) > ceiling or n_super > super_ceiling:
            failed = True
            flag = "  <-- above the ceiling"
        print(f"{name:20} fields {len(fields):4} (ceiling {ceiling}), pub(super)/pub(crate) {n_super:4} (ceiling {super_ceiling}), private {n_private:3}, referenced from one file {single:3}{flag}")
        for f, n in sorted(per_file.items(), key=lambda kv: -kv[1])[:8]:
            print(f"{'':20}   {n:3} in {f}")
    # ADR 0030: each `Solver`'s components live in its `solver::state`, and
    # none may exceed the ceiling of ADR 0029 rule 3.
    for state in (ROOT / "nixie-sat/src/solver/state.rs", ROOT / "nixie-solver/src/solver/state.rs"):
        if not state.exists():
            continue
        text = state.read_text(encoding="utf-8")
        for m in re.finditer(r"^pub\(crate\) struct (\w+) \{(.*?)^\}", text, re.M | re.S):
            n = len(re.findall(r"^    pub\([a-z]+\) [a-z_][a-z0-9_]*\s*:", m.group(2), re.M))
            over = n > COMPONENT_CEILING
            failed |= over
            print(f"{'':20}   component {state.parent.parent.parent.name}::{m.group(1):16} {n:3} fields{'  <-- above the ceiling of ' + str(COMPONENT_CEILING) if over else ''}")
    if failed:
        print("error: a god struct grew – a field joins the component that owns it (a struct with one file's fields, as `EufSolver::explain` or the `Solver`s' `solver::state`), never the flat struct (spec/system/sat-core.md §6, ADR 0029 / 0030)", file=sys.stderr)
        return 1
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
