#!/usr/bin/env python3
"""Generate the crate-and-dependency section of `spec/system/architecture.md`
from `cargo metadata` (issue #68).

Everything a reader can derive from the manifests – the member count, each
crate's workspace dependencies and its description, the intra-workspace
edges, the line counts, what a bare `cargo build` builds – is generated
here and written between `<!-- deps:begin -->` and `<!-- deps:end -->` in
that page. The prose around it cannot be derived and is kept by hand.

The page is normative, so the section states the workspace's shape – the
members, their roles, their workspace dependencies, what a bare build
builds – and nothing that describes the tree's current state (no line
counts, no test counts). `--check` fails when the page is stale, so the count and the table
match `cargo metadata` by construction (`just verify` runs it).

    python3 scripts/gen_architecture_deps.py            # rewrite the section
    python3 scripts/gen_architecture_deps.py --check    # fail if stale
"""
from __future__ import annotations

import argparse
import json
import pathlib
import re
import subprocess
import sys

ROOT = pathlib.Path(__file__).resolve().parent.parent
DOC = ROOT / "spec" / "system" / "architecture.md"
BEGIN = "<!-- deps:begin -->"
END = "<!-- deps:end -->"

# The product's shape, as groups of members: prose the manifests cannot
# carry. Every member must land in exactly one group; a new member without
# a group is an error, so the page never silently omits a crate.
GROUPS = [
    (
        "The solver",
        "The CDCL(T) solver and the libraries it is made of. A bare `cargo build` builds the rows marked `yes`; `nixie-nostd-smoke` is built by `just verify`.",
        ["nixie", "nixie-core", "nixie-math", "nixie-base", "nixie-time", "nixie-sat", "nixie-nlsat", "nixie-theories", "nixie-solver", "nixie-proof", "nixie-heap", "nixie-opt", "nixie-spacer", "nixie-ml", "nixie-nostd-smoke", "nixie-cli"],
    ),
    (
        "The TLA+ front end",
        "A separate product on the same solver: KerA-kernel IR, lowering, bounded model checking. Built on request (`cargo build -p nixie-tla-check`).",
        ["nixie-tla-syntax", "nixie-tla", "nixie-tla-explicit", "nixie-tla-check"],
    ),
    (
        "WebAssembly",
        "The `cdylib` a browser or Node loads (`just wasm`); built for `wasm32-unknown-unknown`, the one target on `nixie-time`'s frozen clock.",
        ["nixie-wasm"],
    ),
    (
        "Benchmark and competition tooling",
        "Harnesses, not the product: the SMT-COMP entry tooling, the regression and profiling harnesses, the Z3 differential suite, the obligation generator, and the shared loader for the external test corpora. Every bench crate is a workspace member so that all of them resolve against the one `Cargo.lock`.",
        ["nixie-smtcomp", "nixie-testcorpus", "bench-regression", "bench-profile", "nixie-z3-parity", "nixie-obligation"],
    ),
]

# One line per crate where the manifest description is missing or is the
# inherited generic one; the manifests' own descriptions are used otherwise.
DESCRIBE = {
    "nixie": "The meta-crate: one dependency, every library, `std` and `nlsat` on by default",
    "nixie-core": "Term language (AST, sorts, interner), SMT-LIB parser and printer, rewrite engine, tactics, e-matching, model construction, arithmetic quantifier elimination; re-exports `nixie-base`",
    "nixie-time": "Wasm-safe `std::time` drop-ins: the one place any library crate reads a clock",
    "nixie-base": "The base of the foundation: the environment snapshot, the `no_std` shims, the profiling counters, the error type",
    "nixie-nlsat": "NLSAT / CAD solver for nonlinear arithmetic",
    "nixie-solver": "CDCL(T) orchestration: the SAT core drives the theories, SMT-LIB execution, model construction",
    "nixie-sat": "CDCL SAT core",
    "nixie-theories": "Theory solvers: EUF, arithmetic, BV, arrays, strings, floats, datatypes, sets, bags, transcendentals (δ-sat)",
    "nixie-smtcomp": "SMT-COMP entry tooling: runner, resumption, predictors, reports",
    "nixie-testcorpus": "Shared loader for the external test corpora (a test helper, never shipped)",
    "nixie-ml": "Learned heuristics",
    "nixie-nostd-smoke": "The `no_std` configuration's smoke binary: runs the solver compiled without `std` (`just verify`)",
    "nixie-z3-parity": "The Z3 differential (parity) suite – `just parity`",
    "nixie-obligation": "The obligation generator and runner for the encode-depth benchmarks",
    "nixie-opt": "MaxSAT over CNF/WCNF (core-guided, hitting set, hybrid), the stack `nixie --maxsat` runs; OMT over SMT formulas is `nixie-solver`'s `Optimizer`",
}


def production_sources(member: dict) -> list[pathlib.Path]:
    """The member's Rust sources outside its test modules."""
    root = pathlib.Path(member["manifest_path"]).parent
    test_file = re.compile(r"(^|/)(tests\.rs|[^/]*_tests?\.rs)$|(^|/)tests?/")
    return [
        p for p in sorted(root.rglob("*.rs"))
        if "target" not in p.parts and not test_file.search(p.relative_to(root).as_posix())
    ]


def unreferenced_edges(meta: dict) -> list[tuple[str, str]]:
    """The workspace edges A → B no production file of A names (`nixie_b`).

    The table below is generated from the manifests, so it cannot drift from
    them; it can drift from the code when a manifest keeps an edge nothing
    uses (ADR 0015 §3: a dependency is declared with the reason it exists,
    and for a workspace edge the reason is a reference). A bench target and
    an example count as production here; a test module does not.
    """
    by_name = {p["name"]: p for p in meta["packages"]}
    bad = []
    for p in meta["packages"]:
        text = "\n".join(f.read_text(encoding="utf-8", errors="replace") for f in production_sources(p))
        for d in p["dependencies"]:
            if d["kind"] is not None or d["name"] not in by_name:
                continue
            ident = re.escape(d["name"].replace("-", "_"))
            if not re.search(r"\b" + ident + r"\b", text):
                bad.append((p["name"], d["name"]))
    return bad


def metadata() -> dict:
    out = subprocess.run(
        ["cargo", "metadata", "--format-version", "1", "--no-deps"],
        cwd=ROOT, capture_output=True, text=True, check=True,
    ).stdout
    return json.loads(out)


def workspace_deps(p, by_name):
    """A crate's normal workspace dependencies, optional ones marked."""
    deps = sorted(
        (d["name"], d.get("optional", False)) for d in p["dependencies"]
        if d.get("path") and d["kind"] is None and d["name"] in by_name
    )
    return [f"`{name}` (optional)" if opt else f"`{name}`" for name, opt in deps]


def render(meta: dict) -> str:
    pkgs = meta["packages"]
    by_name = {p["name"]: p for p in pkgs}
    default = {pathlib.PurePosixPath(m.removeprefix("path+file://").split("#")[0]).name for m in meta["workspace_default_members"]}
    members = sorted(by_name)
    grouped = [n for _, _, names in GROUPS for n in names]
    missing = [m for m in members if m not in grouped]
    unknown = [g for g in grouped if g not in by_name]
    if missing or unknown:
        raise SystemExit(f"spec/system/architecture.md: groups drift: members without a group {missing}; groups naming a non-member {unknown}")

    lines: list[str] = []
    lines.append(f"The workspace has **{len(members)} crates**. This section is generated by `scripts/gen_architecture_deps.py` from `cargo metadata`, and `just verify` fails when it is stale: the table cannot omit a crate or disagree with a manifest.")
    lines.append("")
    for title, prose, names in GROUPS:
        lines.append(f"### {title}")
        lines.append("")
        lines.append(prose)
        lines.append("")
        lines.append("| Crate | Role | Workspace dependencies | Default build |")
        lines.append("|---|---|---|---|")
        for n in names:
            p = by_name[n]
            deps = workspace_deps(p, by_name)
            desc = DESCRIBE.get(n) or p.get("description") or ""
            built = "yes" if n in default else "–"
            lines.append(f"| `{n}` | {desc} | {', '.join(deps) or '–'} | {built} |")
        lines.append("")
    # the edges, top to bottom: a crate's row lists the workspace crates it depends on
    lines.append("### The edges, bottom up")
    lines.append("")
    lines.append("A line `A → B, C` reads: `A` depends on `B` and `C` (normal dependencies only, optional ones marked; dev-dependencies and feature-conditional edges such as `nlsat` are in the manifests). `nixie-core → nixie-math` is for SMT-LIB `div`/`mod` semantics and `nixie-time` for the clock; nothing else in the foundation reaches upward.")
    lines.append("")
    order = ["nixie-time", "nixie-math", "nixie-base", "nixie-core", "nixie-sat", "nixie-nlsat", "nixie-proof", "nixie-theories", "nixie-solver", "nixie-heap", "nixie-spacer", "nixie-opt", "nixie-ml", "nixie-smtcomp", "nixie-testcorpus", "nixie", "nixie-cli", "nixie-wasm", "nixie-nostd-smoke", "nixie-tla-syntax", "nixie-tla", "nixie-tla-explicit", "nixie-tla-check", "bench-regression", "bench-profile", "nixie-z3-parity", "nixie-obligation"]
    assert sorted(order) == sorted(members), set(order) ^ set(members)
    for n in order:
        p = by_name[n]
        deps = workspace_deps(p, by_name)
        if deps:
            lines.append(f"- `{n}` → {', '.join(deps)}")
    lines.append("")
    return "\n".join(lines)


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("--check", action="store_true")
    args = ap.parse_args()
    meta = metadata()
    empty = unreferenced_edges(meta)
    if empty:
        for a, b in empty:
            print(f"error: `{a}` depends on `{b}` and no production file of `{a}` names `{b.replace('-', '_')}` – delete the edge, or keep it with the reason in its manifest comment and a reference (spec/system/engineering.md §4.4, ADR 0022)", file=sys.stderr)
        return 1
    section = render(meta)
    doc = DOC.read_text(encoding="utf-8")
    if BEGIN not in doc or END not in doc:
        print(f"error: {DOC.relative_to(ROOT)} lacks the {BEGIN}/{END} markers", file=sys.stderr)
        return 1
    head, rest = doc.split(BEGIN, 1)
    _, tail = rest.split(END, 1)
    new = f"{head}{BEGIN}\n\n{section}{END}{tail}"
    if args.check:
        if new != doc:
            print(f"error: {DOC.relative_to(ROOT)}'s crate section is stale – run `python3 scripts/gen_architecture_deps.py`", file=sys.stderr)
            return 1
        print("spec/system/architecture.md: crate section matches cargo metadata")
        return 0
    DOC.write_text(new, encoding="utf-8")
    print(f"wrote {DOC.relative_to(ROOT)}: crate section from cargo metadata")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
