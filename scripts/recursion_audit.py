#!/usr/bin/env python3
"""The recursion audit: every recursion in the library crates, seen.

A walker that recurses on its input goes as deep as the input, and a stack
that runs out ends the process – `abort`, not a panic, and never `unknown`.
`spec/system/solver.md` makes a budget end in a verdict; nothing asked which
walkers spend the stack.  This does.

It reads the MIR of the unoptimized build of every library crate (nothing is
inlined away there), takes the call graph of each crate – a call to a function
defined in the same crate, matched by its definition path – and finds the
cycles.  A function on a cycle recurses.  Each one must then be one of:

* `budget`  it checks the stack budget before it recurses: its body calls a
            function named in `BUDGET_CALLS` before any call into the cycle;
            or every path back to it passes such a check – a closure is
            covered by the function that creates it, a function by its
            partner in a mutual recursion – which the audit decides from the
            graph, with the checking members taken out;
* `capped`  a depth cap small enough to bound the stack on every stack the
            solver runs on holds it; the line names the cap and its value.
            A cap that bounds only work – the parser's 2^16 levels – is no
            excuse: such a recursion checks the budget;
* `structural`  its depth is a logarithm or a small constant of the input;
* `derive`  a derived implementation on a type whose depth is the data's, and
            the data's depth is capped;
* `dispatch`  not a recursion in fact: two definitions the MIR names alike,
            a constructor, a constant's evaluation;
* `follow-up`  a recursion still unchecked, with the issue that tracks it.

The classes are kept in `scripts/recursion_allowed.txt`, one line per function,
named `crate::module::Type::method` (a trait impl's: `Type[path::Trait]::method`,
the trait as it is written;
a closure's: its function's name and `::{closure#N}`) – by what it is, not
by the line its impl block stands on.
The gate (`just recursion-gate`) fails on a recursion with no line, on a line
that excuses nothing, and on a `budget` line whose function neither calls a
budget nor is covered by a check on every path back to it.  `--list` prints
the recursions with their lines.

What the audit does not see: a call through a trait object, a function pointer
or a boxed closure has no definition path in the MIR.  Those sites are counted
and printed, so the blind spot is a number and not a hope.

Usage:
    recursion_audit.py            the gate (emits the MIR first)
    recursion_audit.py --list     the recursions, one line each
    recursion_audit.py --no-emit  do not run cargo; read the MIR that is there
"""

from __future__ import annotations

import argparse
import pathlib
import re
import subprocess
import sys
import time

ROOT = pathlib.Path(__file__).resolve().parent.parent
ALLOWED = ROOT / "scripts" / "recursion_allowed.txt"

# The library crates: every `nixie*` package with a library target, minus the
# crates that exist to be test inputs and harnesses.
NOT_PRODUCTION = {
    "nixie-testcorpus",  # the corpus the tests read
    "nixie-z3-parity",  # the differential's harness
    "nixie-obligation",  # the obligation bench's harness
}

# A call ending in one of these is a check of the stack budget
# (`nixie_base::stack`).  Matched from the end: the MIR prints a definition
# path trimmed – `StackBudget::can_recurse` where the call was written
# `nixie_base::stack::StackBudget::can_recurse` – and no other type of the
# tree has these names.
BUDGET_CALLS = (
    "StackBudget::can_recurse",
    "StackBudget::remaining_bytes",
)

CLASSES = ("budget", "capped", "structural", "derive", "dispatch", "follow-up")

HDR = re.compile(r"^fn (.+?)\((?:_\d|\))")
SEG = r"(?:[A-Za-z_]\w*|\{closure#\d+\}|<impl at [^>]*>)"
GARGS = r"(?:::<(?:[^<>()]|<[^<>()]*>)*>)*"  # generic arguments after a segment: `::<'_>`, `::<T, U>`
# A definition path right before a `(`: segments joined by `::`, each possibly
# followed by its generic arguments.  Preceded by anything but an identifier
# character, `:` or `>`, so `<K as Clone>::clone(` – a dispatch, which has no
# definition path – does not match.
CALL = re.compile(r"(?<![:\w:>])(" + SEG + GARGS + r"(?:::" + SEG + GARGS + r")*)\(")
DISPATCH = re.compile(r"<(?:[A-Za-z_][\w:]*|dyn [^>]*?)(?:<[^<>]*>)? as [A-Za-z_][\w:]*>::[A-Za-z_]\w*\(")
BB = re.compile(r"^\s*bb\d+: \{")
# A closure is named by its source location where its parent creates it and in
# its own header; the two are matched to add the edge "creates, so may call".
CLOSURE_AT = re.compile(r"\{closure@[^}]*\}")
# Statement keywords the CALL pattern would otherwise take for a callee.
STOP = {
    "assert", "switchInt", "drop", "drop_and_replace", "StorageLive",
    "StorageDead", "FakeRead", "Deinit", "discriminant", "unreachable",
}


def library_crates(target_dir: pathlib.Path) -> list[str]:
    """The audited crates, in workspace order."""
    done = subprocess.run(
        ["cargo", "metadata", "--no-deps", "--format-version", "1"],
        cwd=ROOT, capture_output=True, text=True, check=True,
        env={**__import__("os").environ, "CARGO_TARGET_DIR": str(target_dir)},
    )
    import json
    meta = json.loads(done.stdout)
    names = []
    for package in meta["packages"]:
        if not package["name"].startswith("nixie") or package["name"] in NOT_PRODUCTION:
            continue
        if any("lib" in (target.get("kind") or []) for target in package["targets"]):
            names.append(package["name"])
    return names


def emit_mir(crate: str, target_dir: pathlib.Path) -> None:
    """`cargo rustc -- --emit=mir` for one crate; a fresh unit costs a check.

    The target directory is named, so the dev shell's cargo shim builds this
    outside the shared slot pool (ADR 0033): the audit reads the MIR back from
    the directory it named, and a pooled build keeps its intermediates in the
    pool, where no other command of the tree reads them."""
    subprocess.run(
        ["cargo", "rustc", "-p", crate, "--lib", "--all-features", "--", "--emit=mir"],
        cwd=ROOT, check=True, capture_output=True, text=True,
        env={**__import__("os").environ, "CARGO_TARGET_DIR": str(target_dir)},
    )


def mir_file(crate: str, target_dir: pathlib.Path, since: float) -> pathlib.Path:
    """The MIR cargo just wrote for `crate`, or the newest one it wrote before."""
    stem = crate.replace("-", "_")
    found = []
    for pattern in (f"build/{crate}/*/out/{stem}-*.mir", f"deps/{stem}-*.mir"):
        found += [p for p in target_dir.glob(f"debug/{pattern}")]
    found = [p for p in found if p.name.startswith(stem + "-")]
    if not found:
        raise SystemExit(f"recursion-audit: no MIR for `{crate}` – run without --no-emit")
    newest = max(found, key=lambda p: p.stat().st_mtime)
    return newest


class Body:
    __slots__ = ("key", "calls", "blocks", "shim")

    def __init__(self, key: str) -> None:
        self.key = key
        self.calls: list[str] = []  # callee definition paths, in body order
        self.blocks = 0  # basic blocks: a constructor's body has exactly one
        self.shim = False


GENERIC = re.compile(r"::<(?:[^<>()]|<[^<>()]*>)*>")
# A call spelled with the impl block itself: `m::<impl parser::Parser<'_>>::f`.
IMPL_FORM = re.compile(r"::<impl ((?:[A-Za-z_]\w*::)*[A-Z]\w*)(?:<[^<>]*>)?>")
IMPL_AT = re.compile(r"<impl at ([^>]+)>")


def skeleton(path: str) -> tuple[str, ...]:
    """The path's segments without its generic arguments and impl blocks."""
    return tuple(seg for seg in GENERIC.split(path) for seg in seg.split("::") if seg)


_SOURCE_LINES: dict[str, list[str]] = {}


def impl_head(key: str) -> tuple[str, str | None] | None:
    """The type an impl-block header in `key` is for, and the trait it is
    for when it is one: `(Type, None)` for `impl Type`, `(Type, Tr)` for
    `impl Tr for Type` – read from the source line the header's
    `<impl at …>` points at."""
    at = IMPL_AT.search(key)
    if not at:
        return None
    place = at.group(1).split(":")[0]
    line_no = int(at.group(1).split(":")[1])
    if place not in _SOURCE_LINES:
        source = ROOT / place
        _SOURCE_LINES[place] = source.read_text(errors="replace").split("\n") if source.exists() else []
    lines = _SOURCE_LINES[place]
    text = " ".join(lines[line_no - 1:line_no + 12])
    head = re.search(r"\bimpl\b[^{]*", text)
    if not head:
        return None
    head = head.group(0)
    after_for = re.search(r"\bfor\s+([A-Za-z_]\w*)", head)
    if after_for:
        trait = re.search(r"\bimpl\s*(?:<[^<>]*>\s*)?((?:[A-Za-z_]\w*::)*[A-Z]\w*)\s+for\b", head)
        return after_for.group(1), (trait.group(1) if trait else None)
    plain = re.search(r"\bimpl\s*(?:<[^<>]*>\s*)?(?:const\s+)?(?:[A-Za-z_]\w*::)*([A-Z]\w*)", head)
    return (plain.group(1), None) if plain else None


def impl_type(key: str) -> str | None:
    head = impl_head(key)
    return head[0] if head else None


def stable_key(key: str) -> str:
    """A function's name in the ledger: its module, its impl's type (with the
    trait where there is one) and the method – not the impl block's line.

    The MIR names an impl block by where it stands, `<impl at file:line>`, so
    a key holding the line moves whenever anything above it does: three
    times on the day the ledger was written, a line shift in a TLA+ file
    left every function under it stale.  A type and a method do not move.
    """
    match = re.match(r"^(.*?)::<impl at [^>]*>(.*)$", key)
    if not match:
        return key
    module, rest = match.group(1), match.group(2)
    head = impl_head(key)
    if head is None:
        return key
    typ, trait = head
    label = f"{typ}[{trait}]" if trait else typ
    return f"{module}::{label}{rest}"


def parse_mir(path: pathlib.Path) -> tuple[dict[str, Body], int, int]:
    """The bodies of one crate's MIR, its dispatch sites and its external calls."""
    copies: dict[str, list[Body]] = {}  # a body is printed again under "MIR FOR CTFE"
    closures: dict[str, list[str]] = {}  # source location -> the closures defined there
    created: dict[int, list[str]] = {}  # id(body) -> locations of closures it creates
    dispatch = external = ambiguous = 0
    current: Body | None = None
    with open(path, errors="replace") as handle:
        for line in handle:
            head = HDR.match(line)
            if head:
                key = head.group(1).strip()
                current = Body(key)
                copies.setdefault(key, []).append(current)
                if "::{closure#" in key:
                    # The first location on the line is the closure's own (its
                    # `self` parameter's type); a later one is a closure it
                    # returns or captures, which has – or gets – a line of its own.
                    own = CLOSURE_AT.search(line)
                    if own:
                        closures.setdefault(own.group(0), []).append(key)
                continue
            stripped = line.lstrip()
            if current is None or stripped.startswith(("//", "let ", "debug ", "scope ")):
                continue  # a comment, a local or its type – a type can name a function
            if BB.match(line):
                current.blocks += 1
                continue
            dispatch += len(DISPATCH.findall(line))
            for loc in CLOSURE_AT.findall(line):
                created.setdefault(id(current), []).append(loc)
            for match in CALL.finditer(line):
                callee = match.group(1)
                if callee in STOP:
                    continue
                current.calls.append(callee)
    bodies = {key: Body(key) for key in copies}
    for key, parts in copies.items():
        bodies[key].shim = all(
            part.blocks == 1 and len(part.calls) == 1 and skeleton(part.calls[0]) == skeleton(key)
            for part in parts)
        for part in parts:
            bodies[key].calls.extend(part.calls)
            bodies[key].calls.extend(k for loc in created.get(id(part), ()) for k in closures.get(loc, ()))
            bodies[key].blocks = max(bodies[key].blocks, part.blocks)
    # A callee names a body exactly, as closures and most calls do.  A call
    # that names a type (`m::T::f`) is a method call: the MIR prints the
    # receiver's type where the method's header names its impl block, so its
    # header is the impl block of that type with that method, wherever each
    # of the two is written – the type read from the source line the header's
    # `<impl at …>` points at.  A call along modules only (`m1::m2::f`) is a
    # free function: its header, which names no impl block, is the tail of
    # the call's path, as the MIR prints one of the two trimmed.
    by_name: dict[str, list[str]] = {}
    by_type: dict[tuple[str, str], list[str]] = {}
    for key in bodies:
        by_name.setdefault(skeleton(key)[-1], []).append(key)
        kind = impl_type(key)
        if kind:
            by_type.setdefault((kind, skeleton(key)[-1]), []).append(key)
    # `T::f` is the inherent method when the type has one; a trait impl's
    # forwarder of the same name (`impl Tr for T { fn f() { T::f(self) } }`)
    # is reached only by a dispatch, which the MIR spells `<T as Tr>::f`.
    inherent = {k for k in bodies if impl_head(k) is not None and impl_head(k)[1] is None}

    # A call into another crate is spelled from that crate's name; the
    # crate's own paths are trimmed and never start with it.  A crate's name
    # is snake_case, as a module's is, and every module of the crate heads a
    # header; a local type's name heads calls but never a header.  So a
    # snake_case first segment that calls use and no header does is another
    # crate's name – `nixie_sat::Solver::with_config` is the SAT crate's
    # `Solver`, not a method of a local type called `Solver`.
    local_roots = {skeleton(k)[0] for k in bodies}
    foreign_roots = {skeleton(c)[0] for parts in copies.values() for part in parts for c in part.calls
                     if skeleton(c)[0] not in local_roots and not skeleton(c)[0][:1].isupper()}

    def targets_for(callee: str) -> list[str]:
        if callee in bodies:
            return [callee]
        call = skeleton(IMPL_FORM.sub(r"::\1", callee))
        if call[0] in foreign_roots:
            return []
        if any(seg[:1].isupper() for seg in call):
            if len(call) < 2:
                return []
            found = by_type.get((call[-2], call[-1]), [])
            return sorted(k for k in found if k in inherent) or sorted(found)
        return sorted(k for k in by_name.get(call[-1], ())
                      if "<impl at" not in k and call[-len(skeleton(k)):] == skeleton(k))

    resolved: dict[str, Body] = {}
    for body in bodies.values():
        new = Body(body.key)
        new.blocks = body.blocks
        new.shim = body.shim
        for callee in body.calls:
            targets = targets_for(callee)
            if not targets:
                # A call into another crate: kept by name – a budget check is
                # one – and no cycle can pass through it.
                external += 1
                new.calls.append(callee)
                continue
            ambiguous += len(targets) > 1
            new.calls.extend(targets)
        resolved[body.key] = new
    return resolved, dispatch, external


def cycles(bodies: dict[str, Body]) -> list[list[str]]:
    """Tarjan's strongly connected components, those with a cycle in them.

    A constructor's shim is left out: one block, whose one call is the
    constructor itself.  A tail call is not that: it sits in a block of a
    conditional, so the body has more than one.
    """
    bodies = {k: b for k, b in bodies.items() if isinstance(b, Body) and not b.shim}
    index: dict[str, int] = {}
    low: dict[str, int] = {}
    on: set[str] = set()
    stack: list[str] = []
    out: list[list[str]] = []
    counter = [0]
    neighbours = {k: [c for c in b.calls if c in bodies] for k, b in bodies.items()}
    sys.setrecursionlimit(max(10000, 10 * len(bodies)))

    def strong(vertex: str) -> None:
        index[vertex] = low[vertex] = counter[0]
        counter[0] += 1
        stack.append(vertex)
        on.add(vertex)
        for next_vertex in neighbours[vertex]:
            if next_vertex not in index:
                strong(next_vertex)
                low[vertex] = min(low[vertex], low[next_vertex])
            elif next_vertex in on:
                low[vertex] = min(low[vertex], index[next_vertex])
        if low[vertex] == index[vertex]:
            component = []
            while True:
                member = stack.pop()
                on.discard(member)
                component.append(member)
                if member == vertex:
                    break
            if len(component) > 1 or vertex in neighbours[vertex]:
                out.append(sorted(component))

    for vertex in list(bodies):
        if vertex not in index:
            strong(vertex)
    return out


def checks_budget(body: Body, component: list[str]) -> bool:
    """A budget call before any call back into the cycle."""
    members = set(component)
    for callee in body.calls:
        if callee in members:
            return False
        if callee.endswith(BUDGET_CALLS):
            return True
    return False


def still_recurses_without(bodies: dict[str, Body], member: str, checking: set[str]) -> bool:
    """Whether `member` is on a cycle once every checking member is left out.

    A member that does not check itself is covered when this is `false` and
    some other member of its cycle does check: every path back to it passes
    a check, and the walk stops there.  A closure is covered by the function
    that creates it; a function by its partner in a mutual recursion.
    """
    if not checking:
        return True
    seen: set[str] = set()
    pending = [c for c in bodies[member].calls if c not in checking]
    while pending:
        callee = pending.pop()
        if callee == member:
            return True
        if callee in seen or callee not in bodies:
            continue
        seen.add(callee)
        pending.extend(c for c in bodies[callee].calls if c not in checking)
    return False


def read_allowed() -> dict[str, tuple[str, str]]:
    lines: dict[str, tuple[str, str]] = {}
    for raw in ALLOWED.read_text().splitlines():
        line = raw.strip()
        if not line or line.startswith("#"):
            continue
        match = re.match(r"^(.+?)\s*=\s*([a-z-]+)\s*:\s*(.+)$", line)
        if not match or match.group(2) not in CLASSES:
            raise SystemExit(f"recursion-audit: a line of {ALLOWED.name} is not "
                             f"`crate::path = class: reason`: {line!r}")
        crate, _, rest = match.group(1).partition("::")
        lines[f"{crate}::{rest}"] = (match.group(2), match.group(3))
    return lines


def audit(crates: list[str], target_dir: pathlib.Path, emit: bool) -> tuple[list[str], list[str], str, dict[str, tuple[bool, str]]]:
    """(findings, listing, summary, states) over the crates.

    A finding is a red line; `states` maps every key on a cycle to whether the
    budget guards it – its own check or another member's – and the words for it.
    """
    allowed = read_allowed()
    findings: list[str] = []
    listing: list[str] = []
    used: set[str] = set()
    functions = cycles_seen = members = budget_checked = dispatch_sites = external_calls = 0
    by_class: dict[str, int] = {name: 0 for name in CLASSES}
    states: dict[str, tuple[bool, str]] = {}
    for crate in crates:
        since = time.time()
        if emit:
            emit_mir(crate, target_dir)
        bodies, dispatch, external = parse_mir(mir_file(crate, target_dir, since))
        dispatch_sites += dispatch
        external_calls += external
        functions += len(bodies)
        prefix = crate.replace("-", "_") + "::"
        for component in cycles(bodies):
            cycles_seen += 1
            spelled = " <-> ".join(prefix + m for m in component)
            checking = {m for m in component if checks_budget(bodies[m], component)}
            for member in component:
                members += 1
                key = prefix + stable_key(member)
                checked = member in checking
                budget_checked += checked
                if not checked and checking and not still_recurses_without(bodies, member, checking):
                    guard = prefix + stable_key(sorted(checking)[0])
                    state = f"guarded by `{guard}`'s check"
                    covered = True
                else:
                    guard = None
                    state = "checks the budget" if checked else "recurses with no budget"
                    covered = checked
                states[key] = (covered, state)
                line = allowed.get(key)
                if line is None:
                    findings.append(f"unexcused: `{key}` {state} (cycle: {spelled}) "
                                    f"– add a line to scripts/recursion_allowed.txt")
                    listing.append(f"{key} = {'budget' if covered else 'follow-up'}: {state}  # unexcused")
                    continue
                used.add(key)
                cls, reason = line
                by_class[cls] += 1
                if cls == "budget" and not covered:
                    findings.append(f"says budget, checks none: `{key}` has a `budget` line but calls none "
                                    f"of {', '.join(BUDGET_CALLS)} before it recurses, and no other member "
                                    f"of its cycle checks on its behalf")
                if cls != "budget" and cls != "follow-up" and checked:
                    findings.append(f"line behind the code: `{key}` is `{cls}` but checks "
                                    f"the budget – make the line `budget`")
                listing.append(f"{key} = {cls}: {reason}")
    for key in sorted(set(allowed) - used):
        findings.append(f"stale: `{key}` has a line and no longer recurses – drop the line")
    summary = (f"recursion-audit: {len(crates)} crates, {functions} functions, "
               f"{cycles_seen} cycles holding {members} functions: {budget_checked} check the budget, "
               + ", ".join(f"{by_class[name]} {name}" for name in CLASSES)
               + f"; {dispatch_sites} dispatch sites and {external_calls} calls into other crates "
                 f"are outside the graph")
    return findings, sorted(listing), summary, states


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    parser.add_argument("--list", action="store_true", help="print every recursion with its line")
    parser.add_argument("--no-emit", action="store_true", help="do not run cargo")
    parser.add_argument("--target-dir", default=None, help="cargo's target directory")
    args = parser.parse_args()
    import os
    target_dir = pathlib.Path(args.target_dir or os.environ.get("CARGO_TARGET_DIR") or ROOT / "target")
    findings, listing, summary, _ = audit(library_crates(target_dir), target_dir, emit=not args.no_emit)
    if args.list:
        print("\n".join(listing))
    for finding in findings:
        print("error: " + finding, file=sys.stderr)
    print(summary, file=sys.stderr if args.list else sys.stdout)
    return 1 if findings else 0


if __name__ == "__main__":
    sys.exit(main())
