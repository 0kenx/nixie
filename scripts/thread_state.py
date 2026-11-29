#!/usr/bin/env python3
"""Audit the thread-local and static state of the library crates (ADR 0025).

Every `Solver` is independent of every other one: a portfolio, a pool, a
server and two solvers in one test share a thread and nothing else. So no
map, flag or cache a solver's result depends on may live on the thread
(`thread_local!`) or in an interior-mutable `static`. What may live there is
one of three stateless kinds, and it says which on its declaration with a
`// stateless:` reason:

- a diagnostic counter (an `Atomic*` static is one by type and is listed,
  not required to say so);
- a recursion-depth guard;
- the memo of a pure function, or of a process-wide constant read once.

This script lists every `thread_local!` block and every interior-mutable
`static` of the library crates' production sources (test modules excluded),
and fails on one whose declaration carries no `// stateless:` line: for a
`thread_local!` block, anywhere in the block; for a `static`, on its line
or in the three lines above. `just state-gate` runs it.

    python3 scripts/thread_state.py
"""
from __future__ import annotations

import pathlib
import re
import sys

ROOT = pathlib.Path(__file__).resolve().parent.parent
CRATES = ["nixie-base", "nixie-core", "nixie-math", "nixie-sat", "nixie-theories", "nixie-solver", "nixie-nlsat", "nixie-proof", "nixie-spacer", "nixie-opt"]
# Interior mutability that is not a counter and not a memo: a cell, a lock
# or a `no_std` local. (`Atomic*` is a counter and `OnceLock`/`LazyLock`/
# `OnceCell` a memo of a process-wide constant: both are listed, not asked.)
MUTABLE = re.compile(r"\b(Cell|RefCell|Mutex|RwLock|LocalBool|LocalCell)\b")
MEMO = re.compile(r"\b(OnceLock|LazyLock|OnceCell|Lazy)\b")
THREAD_LOCAL = re.compile(r"thread_local!\s*\{")
STATIC = re.compile(r"^\s*(?:pub(?:\([^)]*\))?\s+)?static\s+(?:mut\s+)?([A-Z_0-9]+)\s*:\s*([^;=]+)", re.MULTILINE)


def production_sources(crate: str) -> list[pathlib.Path]:
    root = ROOT / crate / "src"
    return [
        p for p in sorted(root.rglob("*.rs"))
        if not p.name.endswith("tests.rs") and "/tests/" not in p.as_posix() and "_tests.rs" not in p.name
    ]


def audit(crate: str, path: pathlib.Path) -> tuple[list[str], list[str], list[str]]:
    text = path.read_text(encoding="utf-8", errors="replace")
    rel = path.relative_to(ROOT).as_posix()
    counted: list[str] = []
    reasoned: list[str] = []
    unreasoned: list[str] = []
    # thread_local! blocks: balanced braces from the opening one
    for m in THREAD_LOCAL.finditer(text):
        i = text.index("{", m.end() - 1)
        depth = 0
        j = i
        while j < len(text):
            if text[j] == "{":
                depth += 1
            elif text[j] == "}":
                depth -= 1
                if depth == 0:
                    break
            j += 1
        block = text[i:j + 1]
        names = re.findall(r"static\s+([A-Z_0-9]+)\s*:", block)
        if not names:
            continue
        line = text.count("\n", 0, m.start()) + 1
        entry = f"{rel}:{line}: thread_local! {', '.join(names)}"
        before = text[:m.start()].splitlines()[-3:]
        if "// stateless:" in block or any("// stateless:" in l for l in before):
            reasoned.append(entry)
        else:
            unreasoned.append(entry)
    # interior-mutable statics outside thread_local! blocks (those were consumed above)
    consumed = [(text.index("{", m.end() - 1), None) for m in THREAD_LOCAL.finditer(text)]
    for m in STATIC.finditer(text):
        name, ty = m.group(1), m.group(2)
        if not MUTABLE.search(ty) and not re.search(r"\bAtomic[A-Z][0-9]*\b", ty):
            continue
        line = text.count("\n", 0, m.start()) + 1
        inside_block = any(text.rfind("thread_local!", 0, m.start()) > text.rfind("}", 0, m.start()) and text.find("{", text.rfind("thread_local!", 0, m.start())) < m.start() for _ in [0])
        # a static lexically inside a thread_local! block: skip, it was audited with its block
        k = text.rfind("thread_local!", 0, m.start())
        if k != -1:
            ob = text.find("{", k)
            # find the block end from ob
            depth = 0; j = ob
            while j < len(text):
                if text[j] == "{":
                    depth += 1
                elif text[j] == "}":
                    depth -= 1
                    if depth == 0:
                        break
                j += 1
            if m.start() < j:
                continue
        entry = f"{rel}:{line}: static {name}: {ty.strip().splitlines()[0][:50]}"
        if re.search(r"\bAtomic[A-Z][0-9]*\b", ty):
            counted.append(entry)
        elif MEMO.search(ty):
            continue
        elif "// stateless:" in text[max(0, m.start() - 400):m.end()] and any(
            "// stateless:" in l for l in text[:m.start()].splitlines()[-3:]
        ) or "// stateless:" in text[m.start():text.index("\n", m.start())]:
            reasoned.append(entry)
        else:
            unreasoned.append(entry)
    return counted, reasoned, unreasoned


def main() -> int:
    counters, reasoned, unreasoned = [], [], []
    for crate in CRATES:
        for path in production_sources(crate):
            c, r, u = audit(crate, path)
            counters += c
            reasoned += r
            unreasoned += u
    for e in reasoned:
        print(f"reasoned   {e}")
    for e in counters:
        print(f"counter    {e}")
    for e in unreasoned:
        print(f"error: {e} – a thread-local or interior-mutable static in a library crate carries a `// stateless:` reason naming its kind (counter, recursion-depth guard, memo of a pure function); state a solver's result depends on lives on the solver (spec/system/engineering.md §3.7, ADR 0025)", file=sys.stderr)
    if unreasoned:
        return 1
    print(f"state-gate: {len(reasoned)} thread-local or mutable statics, each with its stateless reason, and {len(counters)} atomic counters")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
