#!/usr/bin/env python3
"""Move fields of a flat `Solver` struct into component structs (ADR 0029).

A one-shot refactoring tool, kept for the next split: given a mapping
`component -> [field, …]`, it

* cuts the fields (with their doc comments and attributes) out of
  `pub struct Solver { … }` and writes one struct per component into the
  state module, leaving `component: state::Component` in their place;
* regroups the constructor's struct literal and the exhaustive destructuring
  census (`let Solver { a: _, … } = self;`) the same way;
* rewrites `self.<field>` to `self.<component>.<field>` inside every
  `impl … Solver` block of the crate, and `solver.<field>` everywhere.

It changes no expression other than the path to a field, so the compiler is
the check: a path it got wrong does not type-check, in either direction.

    python3 scripts/componentize.py <plan.py>

The plan is a Python file defining `CRATE_SRC`, `STRUCT_FILE`, `STATE_FILE`,
`STATE_MOD`, `COMPONENTS` (name -> (TypeName, doc, [fields])), `LITERALS`
(a list of (file, opening line regex)) and `PATTERNS` (likewise).
"""
from __future__ import annotations

import pathlib
import re
import sys

ROOT = pathlib.Path(__file__).resolve().parent.parent


def split_entries(body: str, comments_trail: bool) -> list[dict]:
    """Split the text between a struct/literal/pattern's braces into entries.

    Each entry is `{"name", "text"}`; `text` is the entry's full lines,
    including the comment and attribute lines that belong to it. With
    `comments_trail`, a comment-only line belongs to the entry before it
    (the census's style); otherwise it leads the entry after it.
    """
    lines = body.split("\n")
    entries: list[dict] = []
    lead: list[str] = []
    i = 0
    head = re.compile(r"^\s*(?:pub(?:\([^)]*\))?\s+)?([a-z_][a-z0-9_]*)\s*(:|,\s*(?://.*)?$)")
    while i < len(lines):
        line = lines[i]
        stripped = line.strip()
        if stripped == "":
            lead.append(line)
            i += 1
            continue
        if stripped.startswith("//"):
            if comments_trail and entries and not lead:
                entries[-1]["text"] += "\n" + line
            else:
                lead.append(line)
            i += 1
            continue
        if stripped.startswith("#["):
            lead.append(line)
            # an attribute may span lines
            depth = line.count("[") - line.count("]")
            while depth > 0:
                i += 1
                lead.append(lines[i])
                depth += lines[i].count("[") - lines[i].count("]")
            i += 1
            continue
        m = head.match(line)
        if not m:
            raise SystemExit(f"cannot parse entry line: {line!r}")
        name = m.group(1)
        chunk = [line]
        depth = balance(line)
        while depth > 0 or not ends_entry(chunk[-1]):
            i += 1
            chunk.append(lines[i])
            depth += balance(lines[i])
        entries.append({"name": name, "text": "\n".join(lead + chunk)})
        lead = []
        i += 1
    tail = "\n".join(lead)
    return entries, tail


def strip_code(line: str) -> str:
    """The line without string literals and `//` comments (for bracket counts)."""
    out = []
    i = 0
    in_str = False
    while i < len(line):
        c = line[i]
        if in_str:
            if c == "\\":
                i += 2
                continue
            if c == '"':
                in_str = False
            i += 1
            continue
        if c == '"':
            in_str = True
            i += 1
            continue
        if c == "'" and i + 2 < len(line) and (line[i + 2] == "'" or (line[i + 1] == "\\" and "'" in line[i + 2 : i + 5])):
            j = line.index("'", i + 2 if line[i + 1] != "\\" else i + 3)
            i = j + 1
            continue
        if line.startswith("//", i):
            break
        out.append(c)
        i += 1
    return "".join(out)


def balance(line: str) -> int:
    code = strip_code(line)
    return sum(code.count(o) for o in "([{") - sum(code.count(c) for c in ")]}")


def ends_entry(line: str) -> bool:
    code = strip_code(line).rstrip()
    return code.endswith(",")


def find_block(text: str, opener: re.Pattern) -> tuple[int, int, str]:
    """The (start, end) of the text between the braces of the block whose
    opening line matches `opener`, and the indentation of its closing brace."""
    m = opener.search(text)
    if not m:
        raise SystemExit(f"block not found: {opener.pattern}")
    line_start = text.rfind("\n", 0, m.end() - 1) + 1
    indent = re.match(r"\s*", text[line_start:]).group(0)
    start = text.index("\n", m.end() - 1) + 1
    close = re.compile(r"^" + re.escape(indent) + r"\}", re.M)
    end = close.search(text, start).start()
    return start, end, indent


def regroup(text: str, opener: re.Pattern, comps: dict, owner: dict, render, comments_trail: bool) -> str:
    start, end, indent = find_block(text, opener)
    entries, tail = split_entries(text[start:end].rstrip("\n"), comments_trail)
    inner = indent + "    "
    out: list[str] = []
    grouped: dict[str, list[dict]] = {c: [] for c in comps}
    placed: set[str] = set()
    for e in entries:
        c = owner.get(e["name"])
        if c is None:
            out.append(e["text"])
            continue
        grouped[c].append(e)
        if c not in placed:
            placed.add(c)
            out.append(("\0", c))
    final: list[str] = []
    for item in out:
        if isinstance(item, tuple):
            c = item[1]
            final.append(render(c, grouped[c], inner))
        else:
            final.append(item)
    body = "\n".join(final)
    if tail.strip():
        body += "\n" + tail
    return text[:start] + body + "\n" + text[end:]


def reindent(block: str, extra: str) -> str:
    return "\n".join((extra + l) if l.strip() else l for l in block.split("\n"))


def main() -> int:
    plan: dict = {}
    exec(pathlib.Path(sys.argv[1]).read_text(), plan)
    src = ROOT / plan["CRATE_SRC"]
    struct_file = ROOT / plan["STRUCT_FILE"]
    state_file = ROOT / plan["STATE_FILE"]
    state_mod = plan["STATE_MOD"]
    comps: dict = plan["COMPONENTS"]
    owner = {f: c for c, (_, _, fields) in comps.items() for f in fields}
    outside = plan.get("WIDE", set())

    # 1. the struct
    text = struct_file.read_text()
    start, end, _ = find_block(text, re.compile(r"^pub struct Solver \{", re.M))
    entries, _ = split_entries(text[start:end].rstrip("\n"), comments_trail=False)
    names = {e["name"] for e in entries}
    missing = set(owner) - names
    if missing:
        raise SystemExit(f"not fields of Solver: {sorted(missing)}")
    by_comp: dict[str, list[dict]] = {c: [] for c in comps}
    for e in entries:
        if e["name"] in owner:
            by_comp[owner[e["name"]]].append(e)

    def render_struct_field(c: str, _es: list[dict], inner: str) -> str:
        ty, doc, _ = comps[c]
        return f"{inner}/// {doc}\n{inner}pub(super) {c}: {state_mod}::{ty},"

    text = regroup(text, re.compile(r"^pub struct Solver \{", re.M), comps, owner, render_struct_field, False)
    struct_file.write_text(text)

    # 2. the state module
    parts = [plan["STATE_HEADER"].rstrip() + "\n"]
    for c, (ty, doc, _) in comps.items():
        fields = []
        for e in by_comp[c]:
            t = e["text"]
            vis = "pub(crate)" if e["name"] in outside else "pub(super)"
            t = re.sub(
                r"^(\s*)(?:pub(?:\([^)]*\))?\s+)?(" + re.escape(e["name"]) + r"\s*:)",
                lambda m: f"{m.group(1)}{vis} {m.group(2)}",
                t,
                count=1,
                flags=re.M,
            )
            fields.append(t)
        parts.append(f"/// {doc}\n#[derive(Debug)]\npub(crate) struct {ty} {{\n" + "\n".join(fields) + "\n}\n")
    state_file.write_text("\n".join(parts))

    # 3. literals and patterns
    for kind, trail in (("LITERALS", False), ("PATTERNS", True)):
        for rel, opener in plan.get(kind, []):
            p = ROOT / rel
            t = p.read_text()
            prefix = plan["STATE_PATH"].get(rel, state_mod)

            def render(c: str, es: list[dict], inner: str, prefix=prefix) -> str:
                ty = comps[c][0]
                body = "\n".join(reindent(e["text"], "    ") for e in es)
                return f"{inner}{c}: {prefix}::{ty} {{\n{body}\n{inner}}},"

            p.write_text(regroup(t, re.compile(opener, re.M), comps, owner, render, trail))

    # 4. the uses
    impl_head = re.compile(r"^(\s*)impl(?:<[^>]*>)?\s+(?:[A-Za-z_:<>' ,]+\s+for\s+)?((?:[a-z_]+::)*)Solver\b[^\n]*\{\s*$")
    any_field = "|".join(sorted(map(re.escape, owner), key=len, reverse=True))
    self_use = re.compile(r"\bself\.(" + any_field + r")\b(?!\s*\()")
    solver_use = re.compile(r"\b(solver|self\.solver|ctx\.solver|context\.solver)\.(" + any_field + r")\b(?!\s*\()")
    changed = 0
    for p in sorted(src.rglob("*.rs")):
        if p == state_file:
            continue
        lines = p.read_text().split("\n")
        close = None
        out = []
        for line in lines:
            if close is None:
                m = impl_head.match(line)
                if m:
                    close = m.group(1) + "}"
            in_impl = close is not None
            new = line
            if in_impl:
                new = self_use.sub(lambda m: f"self.{owner[m.group(1)]}.{m.group(1)}", new)
            new = solver_use.sub(lambda m: f"{m.group(1)}.{owner[m.group(2)]}.{m.group(2)}", new)
            if in_impl and line.rstrip() == close and not line.startswith(close + " "):
                close = None
            out.append(new)
        joined = "\n".join(out)
        if joined != "\n".join(lines):
            p.write_text(joined)
            changed += 1
    print(f"componentize: {len(owner)} fields into {len(comps)} components; {changed} files rewritten")
    return 0


if __name__ == "__main__":
    sys.exit(main())
