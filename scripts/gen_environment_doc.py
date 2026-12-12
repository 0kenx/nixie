#!/usr/bin/env python3
"""Generate `agent/memory/guides/environment.md`: every environment variable
the library crates read, where, and how (issue #55, ADR 0028).

The page is a registry of the tree's current state, which is why it lives
under `agent/memory`; the normative rule it instantiates – one snapshot,
read before the first solve, unset without an operating system – is in
`spec/system/configuration.md`.

The library crates declare every variable they read as a row of a knob
table (`nixie_base::knob_table!` in a `knobs.rs` or `diagnostics.rs`), and
the only other reads are the typed overrides a `from_env` makes by hand.
The table's rows name the variable, the field it fills, its type, its
default and its rule; a read whose value is only tested for presence is a
switch ("set / unset"), one whose value is used is a value. A trace that
is only a `tracing` target reads nothing: the page lists the targets so a
former `NIXIE_*_TRACE` user finds the subscriber's form.

    python3 scripts/gen_environment_doc.py           # rewrite the page
    python3 scripts/gen_environment_doc.py --check   # fail if the page is stale
"""
from __future__ import annotations

import pathlib
import re
import sys

ROOT = pathlib.Path(__file__).resolve().parent.parent
CRATES = ["nixie-core", "nixie-math", "nixie-sat", "nixie-theories", "nixie-solver"]
OUT = ROOT / "agent" / "memory" / "guides" / "environment.md"
READ = re.compile(r'\benv::(get|get_os|is_set|get_str)\(\s*"([A-Za-z_][A-Za-z0-9_]*)"')
TABLE = re.compile(r"knob_table!\s*\{(.*?)\n\}\n", re.S)
STRUCT = re.compile(r"\bpub(?:\([^)]*\))?\s+struct (\w+) \{")  # a table the sweep made crate-private is still a table
ROW = re.compile(
    r'pub\s+(\w+):\s*([^=]+?)\s*=\s*"([A-Z][A-Z0-9_]+)"\s*,\s*(.*?)\s*,\s*(.*?)\s*;'
    r"\s*(?=\n\s*(?:///|\}\s*$|\n))",
    re.S,
)
TARGET = re.compile(r'target:\s*"(nixie_[a-z_]+(?:::[a-z_]+)*)"')
DIAGNOSTIC_NAME = re.compile(r"Diagnostics$")
# The typed overrides read by hand in a `from_env`: a typed field's variable.
TYPED = {"NIXIE_SMT_NO_INPROC", "NIXIE_SMT_INPROC_INT", "NIXIE_SAT_VMTF_FOCUS"}
DIAGNOSTIC = re.compile(r"(_TRACE|_STATS|_DEBUG|_DUMP|_VERBOSE|_PROBE|_PRINT|_LOG|_DIAG)")


def is_test_file(path: pathlib.Path) -> bool:
    return path.name.endswith("tests.rs") or "/tests/" in path.as_posix() or "_tests.rs" in path.name


def table_rows(text: str) -> list[tuple[str, str, str, str, str, str, str]]:
    """Every row of every table in `text`: (struct, field, type, variable, default, rule, extra reads)."""
    rows = []
    for table in TABLE.finditer(text):
        body = table.group(1)
        name = STRUCT.search(body)
        struct = name.group(1) if name else "?"
        for m in ROW.finditer(body):
            field, ty, var, default, rule = (g.strip() for g in m.groups())
            extra = sorted({v for v in re.findall(r'"(NIXIE_[A-Z0-9_]+)"', rule) if v != var})
            rows.append((struct, field, ty, var, default, rule, extra))
    return rows


def reads_in(path: pathlib.Path) -> list[tuple[str, str, str]]:
    """The hand-written reads of a production file: (function, name, how)."""
    text = path.read_text(encoding="utf-8", errors="replace")
    found = []
    for m in READ.finditer(text):
        before = text[: m.start()]
        fns = re.findall(r"\n\s*(?:pub(?:\([^)]*\))?\s+)?(?:const\s+)?fn\s+(\w+)", before)
        enclose = fns[-1] if fns else "?"
        rest = text[m.end(): m.end() + 40]
        kind = "switch" if re.match(r'\s*\)\s*\.(is_ok|is_some)\(\)', rest) or m.group(1) == "is_set" else "value"
        found.append((enclose, m.group(2), kind))
    return found


def main() -> int:
    # variable -> {where: set of (crate, file, how)}, with the list decided per variable
    sites: dict[str, dict[str, str]] = {}
    lists: dict[str, str] = {}
    rules: dict[str, str] = {}
    targets: set[str] = set()
    for crate in CRATES:
        for path in sorted((ROOT / crate / "src").rglob("*.rs")):
            if is_test_file(path):
                continue
            text = path.read_text(encoding="utf-8", errors="replace")
            rel = f"`{crate}/src/{path.relative_to(ROOT / crate / 'src')}`"
            targets.update(TARGET.findall(text))
            for struct, field, ty, var, default, rule, extra in table_rows(text):
                group = "typed" if struct.endswith("EnvOverrides") else ("diagnostic" if DIAGNOSTIC_NAME.search(struct) else "experiment switch")
                where = f"{rel} `{struct}.{field}` ({ty}, default `{default}`)"
                sites.setdefault(var, {})[where] = group
                lists[var] = group
                rules[var] = rule
                for other in extra:
                    sites.setdefault(other, {})[where] = lists.get(other, "experiment switch")
                    lists.setdefault(other, "experiment switch")
            for enclose, name, kind in reads_in(path):
                where = f"{rel} `{enclose}` ({kind})"
                group = "typed" if name in TYPED else ("diagnostic" if DIAGNOSTIC.search(name) else "experiment switch")
                sites.setdefault(name, {})[where] = group
                lists.setdefault(name, group)
    n_tables = sum(1 for c in CRATES for p in (ROOT / c / "src").rglob("*.rs") if not is_test_file(p) and TABLE.search(p.read_text(encoding="utf-8", errors="replace")))
    lines = [
        "# Environment variables",
        "",
        "> A guide under agent memory: a registry of the tree as it is, not a",
        "> specification. The rule it instantiates is in",
        "> [`spec/system/configuration.md`](../../../spec/system/configuration.md).",
        "",
        "Generated by `scripts/gen_environment_doc.py` from the knob tables",
        "(`knob_table!` in a crate's `knobs.rs` or `diagnostics.rs`) and the",
        "remaining hand-written reads – do not edit by hand; `just verify` fails",
        "when this page is stale.",
        "",
        "The library crates read the environment in **one place**: the snapshot",
        "in `nixie-base`'s `env` module, captured the first time anything asks",
        "and served from memory afterwards (no call site performs a `getenv`,",
        "so a probe consulted per propagation costs a hash lookup).",
        "Consequences:",
        "",
        "* Set a variable **before the first solve** of the process; one set",
        "  later is not seen. Every test that sets one does so first.",
        "* A variable is a **row of a knob table**: the row names the field it",
        "  fills, its type, its default and its rule. An experiment switch is",
        "  a field of the solver's own configuration (`nixie_sat::SatKnobs`,",
        "  carried by `nixie_sat::SolverConfig::knobs`; `nixie_solver::Knobs`",
        "  by `nixie_solver::SolverConfig`), read where it is used; the front",
        "  end that builds the user's run fills the table from the environment",
        "  (`SolverConfig::from_env`, `with_env_overrides`), so two solvers in",
        "  one process differ in any switch with no environment change. A",
        "  diagnostic (a dump, a counter a study arms, a content trace) is a",
        "  row of a crate's diagnostics table, read once per process.",
        "* A **trace** reads no variable: it is a `tracing` target the",
        "  subscriber enables (the list is below; the binary's `--verbosity`",
        "  or `RUST_LOG` picks the level and the target).",
        "* Without an operating system (`no_std`, `wasm32-unknown-unknown`) every",
        "  lookup answers *unset* and the table is its typed default.",
        "* A **switch** is read only for presence: unset is its default (off).",
        "  A **value** knob's default is the row's.",
        "",
        f"{len(sites)} variables, {sum(len(v) for v in sites.values())} read sites, {n_tables} knob tables, {len(targets)} tracing targets.",
        "",
        "## The three lists",
        "",
        "Every variable is in one of three lists (`spec/system/configuration.md` §4 states the rule):",
        "",
        "* **Typed** – a typed field's override, a row of an `*EnvOverrides`",
        "  table or a hand-written read in a `from_env`.",
        "* **Diagnostic** – a row of a diagnostics table: a dump, a counter a",
        "  study arms, a content trace.",
        "* **Experiment switch** – a row of a crate's knob table: a study's",
        "  arm, a knob whose measured effect is not yet a typed field. A",
        "  hand-written read outside a table is the plumbing that remains,",
        "  counted per crate by `just config-gate` and only allowed to shrink.",
        "",
        "| Variable | List | Read at |",
        "|---|---|---|",
    ]
    for name in sorted(sites, key=lambda n: (not n.startswith("NIXIE_"), n)):
        group = lists.get(name, "experiment switch")
        where = "; ".join(sites[name].keys())
        lines.append(f"| `{name}` | {group} | {where} |")
    lines += ["", "## The tracing targets", "", "A trace is a `tracing` event at a target; the binary picks the", "subscriber and the level (`--verbosity debug`, or `RUST_LOG=<target>=debug`", "for one target), so a target that is off evaluates nothing. The former", "`NIXIE_*_TRACE` variables are these:", ""]
    for t in sorted(targets):
        lines.append(f"* `{t}`")
    lines.append("")
    page = "\n".join(lines)
    if "--check" in sys.argv:
        current = OUT.read_text(encoding="utf-8") if OUT.exists() else ""
        if current != page:
            print(f"error: {OUT.relative_to(ROOT)} is stale – run `python3 scripts/gen_environment_doc.py`", file=sys.stderr)
            return 1
        print(f"agent/memory/guides/environment.md is up to date ({len(sites)} variables)")
        return 0
    OUT.write_text(page, encoding="utf-8")
    print(f"wrote {OUT.relative_to(ROOT)}: {len(sites)} variables, {sum(len(v) for v in sites.values())} read sites")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
