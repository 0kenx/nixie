#!/usr/bin/env python3
"""The ledger gate – `spec/system/soundness-ledger.md` rule 3.

The soundness ledger names the tests that hold each invariant, and the
soundness record under `agent/memory/` names the test that pins each wrong
answer.  A name is only worth what it points at: this gate fails on a row
that names no test, on a name whose function is not in the tree, and on a
record row whose study is missing.

A test is named as `cargo nextest` names it: the package, then the path
through the test binary and the modules, then the function –

    nixie-sat solver::retired_clause_tests::solve_never_publishes_…
    nixie-sat::integration drat_tracer_soundness::c7552_…
    nixie::front_page the_solver_graph_compiles_no_native_code

– and the gate checks the two ends: that the package is a member of the
workspace, and that `fn <function>` is in a source or test file of its
directory.  A name ending in `::*` names a module: its file must hold at
least one `#[test]`.  A name beginning with `…::` continues the module of
the name before it in the same cell.  Nothing else in a cell is read: prose
such as a recipe is left to the reader.
"""

from __future__ import annotations

import json
import re
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
LEDGER = ROOT / "spec" / "system" / "soundness-ledger.md"
RECORD = ROOT / "agent" / "memory" / "soundness-record.md"

TEST_NAME = re.compile(r"`([^`]+)`")
FN = r"\bfn\s+{name}\b"


def members() -> dict[str, Path]:
    """Package name -> its directory."""
    metadata = subprocess.run(
        ["cargo", "metadata", "--no-deps", "--format-version", "1"],
        capture_output=True,
        text=True,
        check=False,
        cwd=ROOT,
    )
    if metadata.returncode != 0:
        sys.exit(f"error: cargo metadata failed:\n{metadata.stderr[-2000:]}")
    packages = json.loads(metadata.stdout)["packages"]
    return {
        package["name"]: Path(package["manifest_path"]).parent for package in packages
    }


def rust_files(directory: Path) -> list[Path]:
    files: list[Path] = []
    for part in ("src", "tests"):
        base = directory / part
        if base.is_dir():
            files.extend(sorted(base.rglob("*.rs")))
    return files


def table_cells(line: str) -> list[str]:
    return [cell.strip() for cell in line.strip().strip("|").split("|")]


def split_name(raw: str) -> tuple[str, list[str]]:
    """`nixie-sat solver::a::b` or `nixie-sat::integration a::b` into its
    package and its path."""
    package, rest = re.split(r"::|\s+", raw, maxsplit=1)
    return package, [segment for segment in re.split(r"::|\s+", rest) if segment]


def names_in(cell: str) -> list[tuple[str, str, list[str]]]:
    """The test names of a table cell: the name as written, its package and
    its path, with `…::` continued from the name before it."""
    names: list[tuple[str, str, list[str]]] = []
    for raw in TEST_NAME.findall(cell):
        if raw.startswith("…::"):
            if not names:
                sys.exit(f"error: `{raw}` continues nothing")
            _, package, path = names[-1]
            continued = [segment for segment in raw[1:].split("::") if segment]
            names.append((raw, package, path[:-1] + continued))
        elif re.match(r"[a-z0-9-]+(::|\s)", raw) and "::" in raw:
            package, path = split_name(raw)
            names.append((raw, package, path))
    return names


def check_name(raw: str, package: str, path: list[str], directories: dict[str, Path]) -> str | None:
    if package not in directories:
        return f"`{raw}` names `{package}`, which is not a member of the workspace"
    files = rust_files(directories[package])
    if path[-1] == "*":
        module = path[-2] if len(path) > 1 else ""
        holders = [
            file
            for file in files
            if file.stem == module and "#[test]" in file.read_text(errors="replace")
        ]
        if not holders:
            return f"`{raw}`: no test file `{module}.rs` with a test in `{package}`"
        return None
    function = path[-1]
    if function == "*":
        return None
    pattern = re.compile(FN.format(name=re.escape(function)))
    if not any(pattern.search(file.read_text(errors="replace")) for file in files):
        return f"`{raw}`: no `fn {function}` in `{package}`"
    return None


def main() -> int:
    directories = members()
    failures: list[str] = []
    checked = 0

    # ---- the ledger: one row per invariant, each naming a test that exists
    for line in LEDGER.read_text().splitlines():
        if not re.match(r"\| I\d+ \|", line):
            continue
        cells = table_cells(line)
        names = names_in(cells[3])
        if not names:
            failures.append(f"ledger {cells[0]} names no test")
        for raw, package, path in names:
            checked += 1
            problem = check_name(raw, package, path, directories)
            if problem:
                failures.append(f"ledger {cells[0]}: {problem}")

    # ---- the record: a row per wrong answer, each with its study and its pin
    record = RECORD.read_text()
    for study in re.findall(r"`studies/([^`]+)`", record):
        checked += 1
        if not (ROOT / "agent" / "memory" / "studies" / study).is_file():
            failures.append(f"record: study `{study}` is not in the tree")
    for line in record.splitlines():
        if not re.match(r"\| R\d+ \|", line):
            continue
        cells = table_cells(line)
        names = names_in(cells[-1])
        if not names:
            failures.append(f"record {cells[0]} names no test")
        for raw, package, path in names:
            checked += 1
            problem = check_name(raw, package, path, directories)
            if problem:
                failures.append(f"record {cells[0]}: {problem}")

    for failure in failures:
        print(f"error: {failure}", file=sys.stderr)
    if failures:
        return 1
    rows = len(re.findall(r"^\| I\d+ \|", LEDGER.read_text(), flags=re.M))
    wrongs = len(re.findall(r"^\| R\d+ \|", record, flags=re.M))
    print(
        f"ledger-gate: {rows} invariants and {wrongs} wrong answers, "
        f"{checked} names, each a test in the tree"
    )
    return 0


if __name__ == "__main__":
    sys.exit(main())
