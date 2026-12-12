#!/bin/sh
# The sweep tools of `2026-12-11-issue-129-items-half.md` (issue #129, the
# items half), as that session left them. Session-local by design: they take
# the worktree as an argument and keep their journals under /tmp/nixie-129.
#
#     sh 2026-12-11-issue-129-items-half.tools.sh /tmp/nixie-129
#
# then read the handoff's "how to continue" before running `run.sh`: the
# scratch directory is hard-coded (/tmp/nixie-129), the worktree is
# NIXIE_SWEEP_WORKTREE, and `plan-*.json` is not among these files –
# `census.py` writes what a plan is cut from. One compile per iteration: the
# harness unit's verdict is a cache read (chk.sh).
set -eu
out="${1:-/tmp/nixie-129}"
mkdir -p "$out"

# The tools of the #129 items half as they stand at the end of the second half
# (all ten library crates).  `sh` this file into an existing directory:
#   mkdir -p /tmp/nixie-129 && sh 2026-12-11-issue-129-items-half.tools.sh /tmp/nixie-129
# then read the handoff's "how to continue" and "what the tools got wrong"
# before running anything: the scratch directory is hard-coded
# (/tmp/nixie-129), the worktree is NIXIE_SWEEP_WORKTREE (default
# /media/data/proj/nixie-wt-129), and every tool is session-local.
#
#   census.py mkroots.py rootreach.py   classify: what production reaches
#   run.sh chk.sh narrow.py usefix.py dead.py fix.py   the loop (one compile, two verdicts)
#   post.py librebuild.py restore.py prune.py fieldgate.py docfix.py   the by-hand passes
#   verify.sh test_tools.py produse.py

cat > "$out/census.py" <<'TOOL_0_END'
#!/usr/bin/env python3
"""Exploratory census for issue #129's items half.

For every `pub` item the ratchet reports (name of 8+ characters that no
other crate's sources name), record its position and who names it:
  - `src`:   occurrences of the identifier elsewhere in the crate's `src/`
  - `own`:   occurrences in the crate's `tests/`, `benches/`, `examples/`
  - `md`:    occurrences in any `*.md` under the repository (guides, spec,
             READMEs), i.e. the documented surface
  - `doc`:   occurrences in doc comments of any crate's `.rs` (rustdoc
             examples and links)
Writes `/tmp/nixie-129/census.json`.
"""
from __future__ import annotations

import json
import pathlib
import re
import sys

ROOT = pathlib.Path(sys.argv[1] if len(sys.argv) > 1 else ".").resolve()
LIBRARY = [
    "nixie-base", "nixie-core", "nixie-math", "nixie-sat", "nixie-nlsat",
    "nixie-theories", "nixie-solver", "nixie-proof", "nixie-spacer", "nixie-opt",
]
# Exactly what scripts/unreachable_pub.py scans (as of its #129 fix): every
# workspace member's directory and the fuzz targets.
import json, subprocess
_meta = json.loads(subprocess.run(["cargo", "metadata", "--format-version", "1", "--no-deps"], cwd=ROOT, capture_output=True, text=True, check=True).stdout)
CONSUMERS = sorted({(ROOT / pathlib.Path(p["manifest_path"]).resolve().parent).resolve() for p in _meta["packages"]}) + [ROOT / "fuzz"]
ITEM = re.compile(
    r"^(\s*)pub\s+(?:async\s+|unsafe\s+|const\s+)*(fn|struct|enum|trait|type|const|static)\s+([A-Za-z_][A-Za-z0-9_]*)",
    re.MULTILINE,
)
MODULE = re.compile(r"^\s*pub\s+mod\s+([A-Za-z_][A-Za-z0-9_]*)", re.MULTILINE)
IDENT = re.compile(r"[A-Za-z_][A-Za-z0-9_]*")
MIN_LEN = 8
COMMON = {"iter_mut", "into_iter", "from_str", "to_string", "from_str_radix", "as_str", "default"}


def sources(root: pathlib.Path) -> list[pathlib.Path]:
    if not root.exists():
        return []
    return [p for p in root.rglob("*.rs") if "target" not in p.parts and "/.git/" not in str(p)]


def idents_of(files) -> set[str]:
    out: set[str] = set()
    for p in files:
        out.update(IDENT.findall(p.read_text(encoding="utf-8", errors="replace")))
    return out


def main() -> None:
    crate_files = {c.name: sources(c) for c in CONSUMERS if c.exists()}
    consumer_idents = {name: idents_of(files) for name, files in crate_files.items()}

    md_idents: set[str] = set()
    for p in ROOT.rglob("*.md"):
        parts = p.parts
        if "target" in parts or "/.git/" in str(p) or "node_modules" in parts or parts[len(ROOT.parts)] in {
            "outputs", "precompile", "tmp", "target-bench", "bench", "satcomp2024", "satcomp2025", "satlib",
        }:
            continue
        try:
            md_idents.update(IDENT.findall(p.read_text(encoding="utf-8", errors="replace")))
        except OSError:
            pass

    # Doc comments of every .rs file under the repository (rustdoc examples).
    doc_idents: set[str] = set()
    doc_line = re.compile(r"^\s*///|^\s*//!|^\s*/\*|^\s*\*")
    for p in ROOT.rglob("*.rs"):
        parts = p.parts
        if "target" in parts or "/.git/" in str(p) or parts[len(ROOT.parts)] in {
            "outputs", "precompile", "tmp", "target-bench",
        }:
            continue
        for line in p.read_text(encoding="utf-8", errors="replace").splitlines():
            if doc_line.match(line):
                doc_idents.update(IDENT.findall(line))

    rows = []
    for crate in LIBRARY:
        croot = ROOT / crate
        if not croot.exists():
            continue
        src = sources(croot / "src")
        own = sources(croot / "tests") + sources(croot / "benches") + sources(croot / "examples")
        outside = set().union(*(v for k, v in consumer_idents.items() if k != crate))
        src_text = {p: p.read_text(encoding="utf-8", errors="replace") for p in src}
        own_text = {p: p.read_text(encoding="utf-8", errors="replace") for p in own}
        # Name -> number of files of the crate's own src naming it.
        src_naming: dict[str, int] = {}
        for p, text in src_text.items():
            for n in set(IDENT.findall(text)):
                src_naming[n] = src_naming.get(n, 0) + 1
        own_naming: dict[str, int] = {}
        for p, text in own_text.items():
            for n in set(IDENT.findall(text)):
                own_naming[n] = own_naming.get(n, 0) + 1
        for p, text in src_text.items():
            rel = str(p.relative_to(ROOT))
            for m in ITEM.finditer(text):
                kind, name = m.group(2), m.group(3)
                if len(name) < MIN_LEN or name in COMMON or name in outside:
                    continue
                occurrences = len(re.findall(r"(?<![A-Za-z0-9_])" + re.escape(name) + r"(?![A-Za-z0-9_])", text))
                # the position of the keyword, not of the match: `^\s*` starts
                # at a blank line above an undocumented item, one line too high
                kw = text.rfind("pub", 0, m.start(2))
                line_start = text.rfind("\n", 0, kw) + 1
                line = text.count("\n", 0, kw) + 1
                rows.append({
                    "crate": crate, "path": rel, "line": line, "col": kw - line_start + 1,
                    "kind": kind, "name": name,
                    "src_files": src_naming.get(name, 0),       # files of own src naming it (incl. its own)
                    "own_files": own_naming.get(name, 0),       # own tests/benches/examples naming it
                    "md": name in md_idents, "doc": name in doc_idents,
                    "occ": occurrences,                         # occurrences in the defining file
                })
            for m in MODULE.finditer(text):
                name = m.group(1)
                if len(name) < MIN_LEN or name in COMMON or name in outside:
                    continue
                line = text.count("\n", 0, m.start()) + 1
                rows.append({
                    "crate": crate, "path": rel, "line": line, "col": 1, "kind": "mod", "name": name,
                    "src_files": src_naming.get(name, 0), "own_files": own_naming.get(name, 0),
                    "md": name in md_idents, "doc": name in doc_idents, "occ": 0,
                })
    out = pathlib.Path("/tmp/nixie-129/census.json")
    out.write_text(json.dumps(rows))
    print(f"{len(rows)} rows -> {out}")


if __name__ == "__main__":
    main()
TOOL_0_END
chmod +x "$out/census.py"

cat > "$out/mkroots.py" <<'TOOL_1_END'
#!/usr/bin/env python3
"""mkroots.py CRATE MODNAME – a ROOTS.json for rootreach.py from the paths other
crates' production code names (`nixie_theories::a::b::Name`).  A segment that is a
type of the crate is a root with all its inherent methods, a free function a
function root; a name defined in more than one file is tied to the file under
the module the path names, and is dropped when that module does not define it."""
import json, pathlib, re, sys
crate, modname = sys.argv[1], sys.argv[2]
skip = {'target', crate, 'outputs', 'precompile', 'tmp', 'node_modules', '.git', 'agent', 'spec', 'scripts', 'docs'}
files = []
for d in pathlib.Path('.').iterdir():
    if d.is_dir() and d.name not in skip:
        files += [p for p in d.rglob('*.rs') if not p.name.endswith('tests.rs') and 'tests' not in p.parts and 'benches' not in p.parts and 'examples' not in p.parts]
uses = set()
IDENT = re.compile(r"[A-Za-z_][A-Za-z0-9_]*")


def parse_use(text, pos, prefix, out):
    """The item paths of the use-tree that starts at `pos` (after `modname::`),
    with `prefix` before them: a path, `path::{..}`, `{..}` and nesting."""
    n = len(text)
    while pos < n and text[pos] in " \t\n":
        pos += 1
    if pos >= n:
        return
    if text[pos] == "{":
        depth, k, item = 0, pos, ""
        while k < n:
            ch = text[k]
            if ch == "{":
                depth += 1
                if depth > 1:
                    item += ch
            elif ch == "}":
                depth -= 1
                if depth == 0:
                    break
                item += ch
            elif ch == "," and depth == 1:
                if item.strip():
                    parse_use(item, 0, prefix, out)
                item = ""
            elif depth >= 1:
                item += ch
            k += 1
        if item.strip():
            parse_use(item, 0, prefix, out)
        return
    m = re.match(r"[A-Za-z_][A-Za-z0-9_]*", text[pos:])
    if not m:
        return
    seg = m.group(0)
    pos += len(seg)
    while pos < n and text[pos] in " \t\n":
        pos += 1
    if text.startswith("::", pos):
        pos2 = pos + 2
        while pos2 < n and text[pos2] in " \t\n":
            pos2 += 1
        if pos2 < n and text[pos2] == "{":
            parse_use(text, pos2, prefix + seg + "::", out)
        else:
            parse_use(text, pos + 2, prefix + seg + "::", out)
        return
    if text[pos:pos + 1] == "*":
        out.add(prefix + "*")
        return
    out.add(prefix + seg)


for p_ in files:
    t = p_.read_text(errors="replace")
    for m in re.finditer(r"\b" + modname + r"::", t):
        parse_use(t, m.end(), "", uses)
defs = {}
for p in (pathlib.Path(crate) / 'src').rglob('*.rs'):
    if p.name.endswith('tests.rs'): continue
    rel = str(p.relative_to(pathlib.Path(crate) / 'src'))
    t = p.read_text(errors='replace')
    for m in re.finditer(r'(?m)^(\s*)(?:pub(?:\([^)]*\))?\s+)?(struct|enum|trait|fn)\s+([A-Za-z_][A-Za-z0-9_]*)', t):
        defs.setdefault(m.group(3), []).append((m.group(2), rel, m.group(1) == ''))
types, fns = {}, {}
for path in sorted(uses):
    segs = path.split('::')
    mod_segs = []
    for s in segs:
        # a module segment: a directory or file of the crate
        if (pathlib.Path(crate) / 'src' / s).is_dir() or (pathlib.Path(crate) / 'src' / (s + '.rs')).exists():
            mod_segs.append(s)
            continue
        if s in defs:
            cands = defs[s]
            if len(cands) > 1 and mod_segs:
                pref = '/'.join(mod_segs)
                cands = [c for c in cands if c[1].startswith(pref + '/') or c[1] == pref + '.rs' or c[1].split('/')[0] == mod_segs[0]]
            if len(cands) != 1:
                print('  dropped (ambiguous):', path, [c[1] for c in defs[s]][:4]); continue
            kind, rel, top = cands[0]
            if kind == 'fn':
                if top: fns[s] = rel
                else: print('  not a free function:', path)
            else:
                types[s] = rel
# a module another crate names as a whole (a glob re-export hides its items
# from the scan): every public type and function of it is a root
mods = set()
# a wholesale import: `use nixie_theories::a::b;` or `use nixie_theories::a::b::*;`
for p_ in files:
    for m in re.finditer(r'\b(?:pub(?:\([^)]*\))?\s+)?use\s+' + modname + r'::((?:[A-Za-z_]\w*::)*[A-Za-z_]\w*)(?:::\s*\*)?\s*;', p_.read_text(errors='replace')):
        mods.add(m[1])
for mod in sorted(mods):
    d = pathlib.Path(crate) / 'src' / mod
    members = ([d] if d.is_file() else [d / 'mod.rs'] + [q for q in d.glob('*.rs')]) 
    for q in members:
        if not q.exists() or q.name.endswith('tests.rs'): continue
        t = q.read_text(errors='replace')
        for m in re.finditer(r'(?m)^\s*pub(?:\([^)]*\))?\s+(struct|enum|trait|fn)\s+([A-Za-z_][A-Za-z0-9_]*)', t):
            n = m.group(2)
            cands = [c for c in defs.get(n, []) if c[1] == str(q.relative_to(pathlib.Path(crate) / 'src'))]
            if len(cands) == 1:
                (types if m.group(1) != 'fn' else fns)[n] = cands[0][1]
    print('  module', mod, 'expanded')
T = [[n, str(pathlib.Path(crate) / 'src' / f)] if len(defs[n]) > 1 else n for n, f in sorted(types.items())]
F = [[n, str(pathlib.Path(crate) / 'src' / f)] if len(defs[n]) > 1 else n for n, f in sorted(fns.items())]
json.dump({"all": T, "fn": F}, open(f'/tmp/nixie-129/roots-{crate}.json', 'w'), indent=1)
print(len(T), 'types,', len(F), 'functions;', sum(1 for x in T + F if isinstance(x, list)), 'tied to a file')
TOOL_1_END
chmod +x "$out/mkroots.py"

cat > "$out/rootreach.py" <<'TOOL_2_END'
#!/usr/bin/env python3
"""rootreach.py CRATE ROOTS.json – what production reaches in a crate, by the compiler.

A one-off analysis compile (not the loop's).  In a scratch worktree the crate is
copied as it stands in the sweep worktree, its root is made private (`pub mod` ->
`mod`, `pub use` -> `pub(crate) use`), so that nothing is exported and rustc's
`dead_code` no longer counts exports as live; and the items other crates'
production code names are seeded as live with `#[allow(dead_code)]` (rustc seeds
such items into its liveness worklist).  The compile's `dead_code` diagnostics
then name every item production cannot reach, exactly.

ROOTS.json:
  {"Type":   [name, ...]                      the type (and nothing of it) is live
   "fn":     [name, ...]                      a free function is live
   "method": {Type: [method, ...]}            only these methods of the type's
                                             inherent impls are live
   "all":    [Type, ...]}                     the type and every method of its
                                             inherent impls are live

Writes /tmp/nixie-129/rootreach-<crate>.json and prints a table.
"""
import collections, json, os, pathlib, re, shutil, subprocess, sys

sys.path.insert(0, "/tmp/nixie-129")
import produse, fix  # noqa: E402

crate = sys.argv[1]
roots = json.load(open(sys.argv[2]))
W = pathlib.Path("/media/data/proj/nixie-wt-129")
S = pathlib.Path("/tmp/nixie-129/scratch")
T = pathlib.Path("/tmp/nixie-129")
if S.exists():
    subprocess.run(["git", "worktree", "remove", "--force", str(S)], cwd=W, check=True, capture_output=True)
subprocess.run(["git", "worktree", "add", "--detach", str(S), "HEAD"], cwd=W, check=True, capture_output=True)
try:
    dst = S / crate
    shutil.rmtree(dst)
    shutil.copytree(W / crate, dst, ignore=shutil.ignore_patterns("target"))

    src = dst / "src"
    lib = src / "lib.rs"
    text = lib.read_text()
    # the root's own declarations only: a `pub mod` nested in one of them is
    # crate-visible already, and must stay so for the crate's own code
    text = re.sub(r"^pub mod ", "mod ", text, flags=re.M)
    text = re.sub(r"^pub use ", "pub(crate) use ", text, flags=re.M)
    lib.write_text(text)

    seeded = []

    def seed_item(src_text, rel, line_no, what):
        lines = src_text.split("\n")
        j = line_no - 1
        while j > 0 and re.match(r"\s*(#\[|///|//)", lines[j - 1]):
            j -= 1
        indent = re.match(r"\s*", lines[j]).group(0)
        lines.insert(j, f"{indent}#[allow(dead_code)]  // rootreach seed: {what}")
        seeded.append(f"{rel}:{j + 1} {what}")
        return "\n".join(lines)

    def impl_methods(t, name, p, only):
        for im in list(re.finditer(r"^\s*impl\s*(?:<[^>]*>\s+)?" + re.escape(name) + r"\b[^{;]*\{", t, re.M))[::-1]:
            depth, k = 0, im.end() - 1
            while k < len(t):
                if t[k] == "{":
                    depth += 1
                elif t[k] == "}":
                    depth -= 1
                    if depth == 0:
                        break
                k += 1
            body = t[im.end():k]
            base = t.count("\n", 0, im.end())
            fns = [fm for fm in re.finditer(r"^\s*(?:pub(?:\([^)]*\))?\s+)?(?:const\s+)?(?:async\s+)?(?:unsafe\s+)?fn\s+([A-Za-z_][A-Za-z0-9_]*)", body, re.M)]
            for fm in reversed(fns):
                if only is not None and fm.group(1) not in only:
                    continue
                ln2 = base + body.count("\n", 0, fm.start()) + 1
                t = seed_item(t, str(p.relative_to(dst)), ln2, f"method {name}::{fm.group(1)}")
        return t

    files = sorted(src.rglob("*.rs"))
    texts = {p: p.read_text() for p in files}
    pairs = []
    for kind, names in roots.items():
        if kind == "method":
            pairs += [("method", n, set(ms)) for n, ms in names.items()]
        elif kind == "all":
            pairs += [("method", n, None) for n in names]
        else:
            pairs += [(kind, n, None) for n in names]
    for kind, name, methods in pairs:
        where = None
        if isinstance(name, list):
            name, where = name[0], name[1]
        for p in list(texts):
            if where and str(p) != where:
                continue
            t = texts[p]
            for m in list(re.finditer(r"^\s*(?:pub(?:\([^)]*\))?\s+)?(struct|enum|fn|trait)\s+" + re.escape(name) + r"\b", t, re.M))[::-1]:
                if (m.group(1) == "fn") != (kind == "fn"):
                    continue
                t = seed_item(t, str(p.relative_to(dst)), t.count("\n", 0, m.start()) + 1, f"{kind} {name}")
            texts[p] = t
        if kind == "method":
            # the type's inherent impls live in many files of the crate
            # (`impl Solver` fills a dozen): every one of them is walked
            for p in list(texts):
                texts[p] = impl_methods(texts[p], name, p, methods)
    for p, t in texts.items():
        if p.read_text() != t:
            p.write_text(t)
    (T / f"rootreach-seeded-{crate}.txt").write_text("\n".join(seeded) + "\n")

    env = dict(os.environ, CARGO_INCREMENTAL="0", CARGO_TARGET_DIR=str(W / "target"))
    r = subprocess.run(["cargo", "check", "-p", crate, "--all-features", "--lib", "--message-format=json"], cwd=S, capture_output=True, text=True, env=env)
    (T / f"rootreach-{crate}.jsonl").write_text(r.stdout)
    (T / f"rootreach-{crate}.err").write_text(r.stderr)
    dead, errs, dead_names = collections.defaultdict(set), [], collections.defaultdict(set)

    def key(file_name):
        return re.sub(r"^.*?" + re.escape(crate) + r"/src/", "", file_name)

    for raw in r.stdout.splitlines():
        try:
            m = json.loads(raw)
        except json.JSONDecodeError:
            continue
        if m.get("reason") != "compiler-message":
            continue
        d = m["message"]
        code = (d.get("code") or {}).get("code")
        if r.returncode != 0 and d["level"] == "error":
            errs.append((d["message"][:120], d["spans"][0]["file_name"] if d["spans"] else "", d["spans"][0]["line_start"] if d["spans"] else 0))
            continue
        if code == "dead_code":
            for s_ in d["spans"]:
                if s_["is_primary"]:
                    dead[key(s_["file_name"])].add(s_["line_start"])
                    for n_ in re.findall(r"`([^`]+)`", d["message"]):
                        dead_names[key(s_["file_name"])].add(n_.split("::")[-1])
    print(f"exit {r.returncode}; errors {len(errs)}; dead diagnostics {sum(len(v) for v in dead.values())} in {len(dead)} files; seeds {len(seeded)}")
    for e in errs[:8]:
        print("  ERROR", e)
    ITEM = re.compile(r"^\s*(?:pub(?:\([^)]*\))?\s+)?(?:default\s+|const\s+|async\s+|unsafe\s+)*(fn|struct|enum|trait|type|const|static|mod|union)\s+([A-Za-z_][A-Za-z0-9_]*)", re.M)
    mods = collections.defaultdict(lambda: {"live": [], "dead": [], "pre_allowed": 0})
    for p in files:
        rel = str(p.relative_to(src))
        if p.name == "tests.rs" or "tests" in p.parts[len(src.parts):-1] or rel == "lib.rs":
            continue
        t = texts[p]
        top = rel.split("/")[0] if "/" in rel else rel[:-3]
        blk = produse.blank(t)
        spans = produse.test_regions(blk, fix.blocks(blk))
        mask = bytearray(len(blk))
        for a_, b_ in spans:
            mask[a_:b_] = b"\1" * (b_ - a_)
        mods[top]["pre_allowed"] += len(re.findall(r"#\[allow\(dead_code\)\](?!  // rootreach)", t))
        dl, dn = dead.get(rel, set()), dead_names.get(rel, set())
        for m in ITEM.finditer(t):
            ln = t.count("\n", 0, m.start()) + 1
            if mask[m.start()] or m.group(1) == "mod":
                continue
            (mods[top]["dead"] if (ln in dl or m.group(2) in dn) else mods[top]["live"]).append(m.group(2))
    print(f"{'module':16}{'live':>5}{'dead':>5}{'preAllow':>9}  verdict | what is live")
    out = {}
    for top, v in sorted(mods.items()):
        v_ = "UNREACHED" if not v["live"] else ("mostly dead" if len(v["dead"]) > 2 * len(v["live"]) else "reached")
        print(f"{top:16}{len(v['live']):>5}{len(v['dead']):>5}{v['pre_allowed']:>9}  {v_:11} | {', '.join(sorted(set(v['live'])))[:120]}")
        out[top] = {"live": sorted(set(v["live"])), "dead": sorted(set(v["dead"])), "pre_allowed": v["pre_allowed"]}
    json.dump(out, open(T / f"rootreach-{crate}.json", "w"), indent=1)
finally:
    subprocess.run(["git", "worktree", "remove", "--force", str(S)], cwd=W, check=True, capture_output=True)
TOOL_2_END
chmod +x "$out/rootreach.py"

cat > "$out/run.sh" <<'TOOL_3_END'
#!/usr/bin/env bash
# run.sh CRATE PLAN.json – the narrowing loop for one crate: one real edit per compile.
set -uo pipefail
c="$1"; plan="$2"
T=/tmp/nixie-129
W="${NIXIE_SWEEP_WORKTREE:-/media/data/proj/nixie-wt-129}"
cd "$W" || exit 1
step() { "$@" > $T/step.out 2>&1; local rc=$?; tail -n 2 $T/step.out; [ $rc = 0 ] || { echo "TOOL FAILURE ($rc): $*"; cat $T/step.out | tail -5; exit 1; }; return 0; }
if [ "${3:-}" != "resume" ]; then
  step python3 $T/narrow.py rewrite . "$plan"
  : > $T/$c.kept
  # every registry is this crate's: a hand-deleted name of another crate must not
  # make the repair pass delete a test here that happens to name it
  rm -f $T/kept-$c.json $T/gated-names.txt $T/dead-names.txt; : > $T/gone-names.txt; python3 $T/usefix.py journal-clear
fi
for i in $(seq 1 60); do
  $T/chk.sh "$c" > $T/run.state || { echo "check tool failure"; exit 1; }
  sig=$(git diff HEAD -- "$c" | sha1sum | cut -c1-12)
  echo "[$i] $(head -1 $T/run.state) $(tail -n +2 $T/run.state | tr '\n' ' ' | cut -c1-150)"
  j=$T/$c.jsonl
  errs=$(grep -c '"level":"error"' $j)
  cp -f $j $T/iter-$c-$i.jsonl
  if [ -n "${NIXIE_SWEEP_TRACE:-}" ]; then echo "    trace: $(grep -n "$NIXIE_SWEEP_TRACE" $W/$NIXIE_SWEEP_TRACE_FILE 2>/dev/null | cut -c1-110 | tr '\n' ' ')"; fi
  dsig=$(grep '"level":"error"\|"level":"warning"' $j | python3 -c "
import sys, json
out = []
for raw in sys.stdin:
    try: m = json.loads(raw)
    except Exception: continue
    d = m['message']
    for s in d['spans']:
        if s['is_primary']: out.append((s['file_name'], d['message'][:60], (d.get('code') or {}).get('code') or ''))
print('\n'.join(map(str, sorted(set(out)))))" | sha1sum | cut -c1-12)
  if [ -n "${lastd:-}" ] && [ "$dsig" = "$lastd" ] && [ $i -gt 1 ]; then echo "NO PROGRESS: the diagnostics are those of the previous compile"; break; fi
  if [ -n "${last:-}" ] && [ "$sig" = "$last" ] && [ $i -gt 1 ]; then echo "NO PROGRESS: the last step changed nothing"; break; fi
  lastd=$dsig
  if [ -s $T/pruned.jsonl ]; then
     pr=$(step python3 $T/usefix.py promote . "$plan" $T/kept-$c.json)
     case "$pr" in "promoted 0 "*) ;; *) continue ;; esac
  fi
  if grep -q '"E0603"\|"E0624"\|private_interfaces\|private_bounds' $j; then
     step python3 $T/narrow.py keep-public . "$plan" $j "$c"; continue
  fi
  if grep -q '"E0364"\|"E0365"' $j; then step python3 $T/usefix.py apply . $j; continue; fi
  if [ "$errs" != "0" ]; then
     step python3 $T/fix.py enclosing . $j "$c/src"
     step python3 $T/fix.py empties . $(git diff --name-only -- "$c")
     continue
  fi
  if grep -q 'unexpected_cfgs' $j; then echo "unexpected_cfgs in the build: a gate names a cfg the crate does not have"; python3 $T/narrow.py diag $j --crate "$c" | grep -A3 unexpected_cfgs | head -6; break; fi
  if grep -q 'unused_imports\|"dead_code"' $j; then
     # one compile, two verdicts read back from cargo's cache: see chk.sh.
     # a leaf unused in both units is pruned; unused in the plain unit alone,
     # the tests reach it, and it is gated behind cfg(test)
     if grep -q 'unused_imports' $j; then
        u=$(python3 $T/usefix.py unused . $j $T/$c.test.jsonl 2>&1 | tail -1) || true
        case "$u" in "use statements touched: 0") ;; *) echo "    $u"; continue ;; esac
        n=$(python3 $T/usefix.py gate-unused . $j $T/$c.test.jsonl 2>&1 | tail -1) || true
        case "$n" in "gated 0 "*) ;; *) echo "    $n"; continue ;; esac
     fi
     if grep -q '"dead_code"' $j; then
       step python3 $T/dead.py list $j "$c/src" $T/$c.test.jsonl > /dev/null
       read -r nd nc nm nu < <(python3 -c "import json;print(len(json.load(open('$T/dead-list.json'))), len(json.load(open('$T/cfg-list.json'))), len(json.load(open('$T/manual-list.json'))), len({k[3] for k in json.load(open('$T/unreached-list.json'))}))")
       echo "    dead: $nd even with the tests, $nc live only for the tests, $nm fields/variants by hand; $nu raised by the harness unit alone (left: public items nothing reaches)"
       if [ -n "${NIXIE_SWEEP_STOP_AT:-}" ]; then cp -f $j $T/stop-$c.jsonl; echo "STOPPED ON REQUEST at $NIXIE_SWEEP_STOP_AT (log: $T/stop-$c.jsonl)"; break; fi
       # dead even with the tests goes first: an item still standing must not
       # be left naming one that is already behind cfg(test)
       if [ "$nd" != "0" ]; then
         step python3 $T/dead.py apply . $T/dead-list.json --only item
         step python3 $T/fix.py empties . $(git diff --name-only -- "$c")
         continue
       fi
       if [ "$nc" != "0" ]; then step python3 $T/dead.py cfgtest . $T/cfg-list.json; continue; fi
       if [ "$nm" != "0" ]; then
         python3 -c "import json;[print('   ',t,m,f'{f}:{l}') for t,m,f,l,c in json.load(open('$T/manual-list.json'))]" | head -40
         echo "STOP: only fields/variants remain (by hand)"; break
       fi
       echo "CLEAN after $i compiles ($nu public items nothing in the crate reaches are left as they are: $T/unreached-list.json)"; break
     fi
     continue
  fi
  echo "CLEAN after $i compiles"; break
done
[ $i -lt 60 ] || echo "GAVE UP after 60 compiles"
python3 $T/narrow.py diag $j --crate "$c" | grep '^=='

exit 0
TOOL_3_END
chmod +x "$out/run.sh"

cat > "$out/chk.sh" <<'TOOL_4_END'
#!/usr/bin/env bash
# chk.sh CRATE [extra cargo args] – ONE compile per iteration, then two cache reads.
#
#   1. `cargo check --all-targets` compiles the crate as its plain unit and
#      again as the unit-test harness:        -> /tmp/nixie-129/<CRATE>.jsonl
#   2. when that compile is green, asking for the lib as the harness alone
#      (`--lib --profile test`) is the same unit that compile just built, so
#      cargo replays its recorded diagnostics from the cache in a fraction of
#      a second and runs no compiler:  -> <CRATE>.test.jsonl
#      (The plain unit is a different unit under `--lib` alone, so it is not
#      asked for: its verdict is read from the compile itself.)
# The two verdicts decide (dead.py): a diagnostic that appears twice in the
# compile was raised by both units -> dead even with the tests -> delete. One
# that appears once and is in the harness log was raised by the harness alone
# -> a public item nothing in the crate reaches -> left, listed. One that
# appears once and is not -> the plain unit alone -> reached by the tests
# only -> cfg(test).
set -uo pipefail
c="$1"; shift
cd "${NIXIE_SWEEP_WORKTREE:-/media/data/proj/nixie-wt-129}"
T=/tmp/nixie-129
CARGO_INCREMENTAL=0 cargo check -p "$c" --all-features --all-targets --message-format=json "$@" 2>$T/$c.err > $T/$c.jsonl
rc=$?
echo "exit=$rc $(tail -1 $T/$c.err | cut -c1-100)"
python3 $T/narrow.py diag $T/$c.jsonl --crate "$c" | grep '^=='
if [ "$rc" = 0 ] && [ -z "${NIXIE_SWEEP_NO_REPLAY:-}" ]; then
  # one cache read: the harness unit is fresh, its warnings are replayed, no
  # rustc runs. `--no-default-features` is not given: same features as the build.
  s0=$SECONDS
  CARGO_INCREMENTAL=0 cargo check -p "$c" --all-features --lib --profile test --message-format=json 2>/dev/null > $T/$c.test.jsonl
  if grep -q '"fresh":false' $T/$c.test.jsonl || [ $((SECONDS - s0)) -gt 2 ]; then
    echo "NOTE: the cache read was not a replay ($((SECONDS - s0)) s): $T/$c.err"
  fi
fi
exit 0
TOOL_4_END
chmod +x "$out/chk.sh"

cat > "$out/narrow.py" <<'TOOL_5_END'
#!/usr/bin/env python3
"""Compiler-driven narrowing tools for issue #129's items half (session-local).

  narrow.py rewrite  ROOT  PLAN.json        `pub` -> `pub(crate)` at (path, line)
  narrow.py diag    LOG.jsonl [--crate X]   summarise cargo's JSON diagnostics
  narrow.py delete  ROOT  SPANS.json        delete whole items at (path, line)
  narrow.py protect_insert ...              (unused)
"""
from __future__ import annotations

import collections
import json
import pathlib
import re
import sys


# ---------------------------------------------------------------- Rust scanner
def _tokens(text: str):
    """Yield (index, char) for every character of `text` that is code, skipping
    comments and literals.  Enough of Rust to find an item's end: line and
    nested block comments, strings, raw strings, byte strings, char literals
    (a leading quote that does not close within a few characters is a lifetime)."""
    i, n = 0, len(text)
    while i < n:
        c = text[i]
        if c == "/" and i + 1 < n and text[i + 1] == "/":
            j = text.find("\n", i)
            i = n if j < 0 else j
            continue
        if c == "/" and i + 1 < n and text[i + 1] == "*":
            depth, i = 1, i + 2
            while i < n and depth:
                if text.startswith("/*", i):
                    depth, i = depth + 1, i + 2
                elif text.startswith("*/", i):
                    depth, i = depth - 1, i + 2
                else:
                    i += 1
            continue
        if c == "r" and (i == 0 or not (text[i - 1].isalnum() or text[i - 1] == "_")) and re.match(r'r#*"', text[i:]):
            m = re.match(r'r(#*)"', text[i:])
            end = text.find('"' + m.group(1), i + len(m.group(0)))
            i = n if end < 0 else end + 1 + len(m.group(1))
            continue
        if c in 'br' and re.match(r'b?r#*"', text[i:]) and (i == 0 or not (text[i - 1].isalnum() or text[i - 1] == "_")):
            m = re.match(r'b?r(#*)"', text[i:])
            end = text.find('"' + m.group(1), i + len(m.group(0)))
            i = n if end < 0 else end + 1 + len(m.group(1))
            continue
        if c == '"' or (c == "b" and text.startswith('b"', i) and (i == 0 or not (text[i - 1].isalnum() or text[i - 1] == "_"))):
            start = i + (1 if c == "b" else 0)
            j = start + 1
            while j < n and text[j] != '"':
                j += 2 if text[j] == "\\" else 1
            yield_start = i
            i = j + 1
            # strings are not brackets: skip entirely
            # (the caller only needs brackets, `;` and `{`)
            del yield_start
            continue
        if c == "'":
            # char literal: closes within 12 characters (allows '\u{1F600}')
            j = i + 1
            if j < n and text[j] == "\\":
                j += 2
            else:
                j += 1
            if j < n and text[j] == "'":
                i = j + 1
                continue
            if text.startswith("'\\u{", i):
                k = text.find("}", i)
                if k > 0 and k - i < 12 and k + 1 < n and text[k + 1] == "'":
                    i = k + 2
                    continue
            # a lifetime: the quote is code, the identifier is code
            yield i, c
            i += 1
            continue
        yield i, c
        i += 1


OPEN = {"(": ")", "[": "]", "{": "}"}


def item_end(text: str, start: int) -> int:
    """Index one past the last character of the item whose first token (`pub`,
    an attribute or a doc comment) starts at `start`.  The item ends at the `;`
    that closes its declaration or at the `}` that matches its first brace at
    bracket depth zero."""
    depth = 0
    for i, c in _tokens(text[start:]):
        if c in "([":
            depth += 1
        elif c in ")]":
            depth -= 1
        elif c == ";" and depth == 0:
            return start + i + 1
        elif c == "{" and depth == 0:
            d = 1
            j = i + 1
            for k, e in _tokens(text[start + j:]):
                if e in OPEN:
                    d += 1
                elif e in ")}]":
                    d -= 1
                if d == 0:
                    end = start + j + k + 1
                    # `const X: T = S { .. };` closes with a semicolon
                    # after the brace
                    while end < len(text) and text[end] in " \t":
                        end += 1
                    if end < len(text) and text[end] == ";":
                        end += 1
                    return end
            return len(text)
    return len(text)


SECTION = re.compile(r"//\s*(?:=+|[-=─]{2,}).*")


def _balance(line: str) -> int:
    """Opening minus closing brackets among the code characters of `line`."""
    b = 0
    for _, c in _tokens(line):
        if c in "([{":
            b += 1
        elif c in ")]}":
            b -= 1
    return b


ENDS_ITEM = re.compile(r"[}\])];?")


def item_start(text: str, kw: int) -> int:
    """Index of the first line of the item's preamble – its attributes (also
    multi-line ones), doc comments and plain comments – directly above the
    item's first keyword at `kw`.  A blank line, a section header or the end
    of the previous item (`}`, `]`, `)`, `;` at the line start) ends it; a
    line of code that is not inside one of the item's attributes ends it too."""
    lines = text[:kw].split("\n")
    item_line = len(lines) - 1
    above = []
    idx = item_line - 1
    while idx >= 0:
        s = lines[idx].strip()
        if not s or SECTION.match(s) or s.startswith("//!"):
            # an inner doc comment belongs to the module, never to the item
            break
        if s[0] in "}]" or s.startswith(";"):
            break
        if s[0] == ")":
            # `)]` right above the item closes one of its attributes unless
            # no `#[` opens above it before the previous item ends
            j, found = idx - 1, False
            while j >= 0:
                t = lines[j].strip()
                if not t or SECTION.match(t) or t[0] in "}]" or t.startswith(";") or t.startswith("//"):
                    break
                if t.startswith("#[") or t.startswith("#!["):
                    found = True
                    break
                j -= 1
            if not found:
                break
        above.append(idx)
        idx -= 1
    first = item_line
    in_attr = 0
    run_start = None
    for i in reversed(above):  # top down
        s = lines[i].strip()
        if in_attr > 0:
            in_attr += _balance(s)
            is_pre = True
        elif s.startswith("#[") or s.startswith("#!["):
            in_attr = _balance(s)
            is_pre = True
        elif s.startswith("//"):
            is_pre = True
        else:
            # code outside an attribute: not this item's preamble
            in_attr = 0
            is_pre = False
        # the preamble is the run of such lines that reaches the item
        run_start = (run_start if run_start is not None else i) if is_pre else None
    if run_start is not None:
        first = run_start
    if first == item_line:
        return kw
    return len("\n".join(lines[:first])) + 1


def delete_items(root: pathlib.Path, spans: list[tuple[str, int]]) -> dict:
    """Delete the whole item (attributes, doc comments, body) whose `pub`
    keyword begins `line` (1-based) of `path`.  Returns what was deleted."""
    by_file = collections.defaultdict(list)
    for path, line in spans:
        by_file[path].append(line)
    done = {}
    for path, lines in by_file.items():
        p = root / path
        text = p.read_text(encoding="utf-8")
        offsets, pos = [], 0
        for ln in text.split("\n"):
            offsets.append(pos)
            pos += len(ln) + 1
        # Resolve from the bottom so earlier offsets stay valid.
        cuts = []
        for line in sorted(set(lines), reverse=True):
            line_text = text[offsets[line - 1]: offsets[line] - 1 if line < len(offsets) else len(text)]
            m = re.match(r"^(\s*)(pub(?:\([^)]*\))?)\b", line_text)
            if not m:
                raise SystemExit(f"delete: {path}:{line}: no `pub` at line start: {line_text!r}")
            kw = offsets[line - 1] + len(m.group(1))
            start = item_start(text, kw)
            end = item_end(text, kw)
            # The item must be alone on its first line and its last line.
            before = text[offsets[line - 1]:kw]
            if before.strip():
                raise SystemExit(f"delete: {path}:{line}: `pub` is not first on its line")
            after = text[end:text.find("\n", end) if text.find("\n", end) >= 0 else len(text)]
            if after.strip() and not after.strip().startswith("//"):
                raise SystemExit(f"delete: {path}:{line}: code follows the item on its last line: {after!r}")
            # Extend to whole lines.
            s = text.rfind("\n", 0, start) + 1
            e = text.find("\n", end)
            e = len(text) if e < 0 else e + 1
            # A blank line on both sides: drop one.
            prev_end = s - 1
            drop_blank = False
            if text[s:e].endswith("\n\n") is False and e < len(text) and text[e:e + 1] == "\n" and (s == 0 or text[s - 2:s] == "\n\n"):
                drop_blank = True
            cuts.append((s, e, drop_blank, text[s:e]))
        for s, e, drop_blank, body in cuts:
            if drop_blank:
                e += 1
            text = text[:s] + text[e:]
            done.setdefault(path, []).append(body)
        p.write_text(text, encoding="utf-8")
    return done


# -------------------------------------------------------------------- rewrite
def rewrite(root: pathlib.Path, plan: list[dict]) -> int:
    by_file = collections.defaultdict(list)
    for r in plan:
        by_file[r["path"]].append(r)
    n = 0
    for path, rows in by_file.items():
        p = root / path
        lines = p.read_text(encoding="utf-8").split("\n")
        for r in sorted(rows, key=lambda r: -r["line"]):
            line = lines[r["line"] - 1]
            m = re.match(r"^(\s*)pub(\s+)((?:async\s+|unsafe\s+|const\s+)*)(%s)\s+%s\b" % (r["kind"], re.escape(r["name"])), line)
            if not m:
                m2 = re.match(r"^(\s*)(pub(?:\([^)]*\))?)\s+(.*)$", line)
                raise SystemExit(f"rewrite: {path}:{r['line']}: expected `pub {r['kind']} {r['name']}`, found {line!r}")
            lines[r["line"] - 1] = f"{m.group(1)}pub(crate){m.group(2)}{m.group(3)}{m.group(4)} {r['name']}" + line[m.end():]
            n += 1
        p.write_text("\n".join(lines), encoding="utf-8")
    return n


# -------------------------------------------------------------------- revert
def revert(root: pathlib.Path, plan: list[dict], names: set[str]) -> list[str]:
    """Back to `pub` for the plan's rows whose name is in `names` (the compiler
    said the item is used from outside the crate, or sits in the signature of
    an item that still is).  Returns the (path, name) pairs reverted."""
    done = []
    by_file = collections.defaultdict(set)
    for r in plan:
        if r["name"] in names:
            by_file[r["path"]].add((r["kind"], r["name"]))
    for path, keys in by_file.items():
        p = root / path
        text = p.read_text(encoding="utf-8")
        for kind, name in keys:
            pat = re.compile(r"^(\s*)pub\(crate\)(\s+((?:async\s+|unsafe\s+|const\s+)*%s\s+%s)\b)" % (kind, re.escape(name)), re.M)
            new, n = pat.subn(lambda m: f"{m.group(1)}pub{m.group(2)}", text)
            if n:
                text = new
                done.append((path, name))
        p.write_text(text, encoding="utf-8")
    return done


def keep_public(root: pathlib.Path, plan: list[dict], log: pathlib.Path, crate: str) -> None:
    """Names the compiler says must stay public: E0603/E0624 inside the crate's
    own tests, benches, examples and binaries, and the types `private_interfaces`
    / `private_bounds` name in the signature of an item that is still public."""
    names = set()
    with log.open(encoding="utf-8", errors="replace") as f:
        for raw in f:
            try:
                m = json.loads(raw)
            except json.JSONDecodeError:
                continue
            if m.get("reason") != "compiler-message":
                continue
            d = m["message"]
            code = (d.get("code") or {}).get("code") or ""
            msg = d["message"]
            if not any(s["file_name"].startswith(crate) for s in d["spans"]):
                continue
            # a public function whose return type is private is a hard error rustc
            # reports without a code: "type `nixie_sat::memory::ClauseView<'_>` is private"
            if code in ("E0603", "E0624", "-", ""):
                m2 = re.match(r"[a-z ]+ `([^`]+)` is private", msg)
                if m2:
                    # `nixie_sat::memory::ClauseView<'_>` is private: the name, without the path or the generic
                    names.add(re.sub(r"<.*$", "", m2.group(1).split("::")[-1]))
            if code in ("private_interfaces", "private_bounds"):
                for m2 in re.finditer(r"(?:type|trait) `(?:[\w:]+::)?([A-Za-z_][A-Za-z0-9_]*)`", msg):
                    names.add(m2.group(1))
    done = revert(root, plan, names)
    kept = sorted(set(n for _, n in done))
    print("kept public:", kept)
    kf = pathlib.Path(f"/tmp/nixie-129/kept-{crate}.json")
    allkept = set(json.loads(kkf.read_text())) if (kkf := kf).exists() else set()
    allkept.update(kept)
    kf.write_text(json.dumps(sorted(allkept)))
    missing = sorted(names - {n for _, n in done})
    if missing:
        print("  named but not in the plan:", missing)
    if not done:
        print("  nothing to revert: the compiler names an item the plan did not narrow")
        sys.exit(3)


# ---------------------------------------------------------------------- diag
def diag(log: pathlib.Path, crate: str | None = None) -> None:
    kinds = collections.defaultdict(list)
    with log.open(encoding="utf-8", errors="replace") as f:
        for raw in f:
            try:
                m = json.loads(raw)
            except json.JSONDecodeError:
                continue
            if m.get("reason") != "compiler-message":
                continue
            d = m["message"]
            code = (d.get("code") or {}).get("code") or "-"
            prim = [s for s in d["spans"] if s["is_primary"]]
            if not prim:
                continue
            s = prim[0]
            if crate and not s["file_name"].startswith(crate):
                continue
            if s["file_name"].startswith("/"):
                continue  # registry
            kinds[code].append((s["file_name"], s["line_start"], d["message"], [c["message"] for c in d.get("children", [])][:2]))
    for code, items in sorted(kinds.items(), key=lambda kv: -len(kv[1])):
        print(f"== {code}: {len(items)}")
        for path, line, msg, kids in sorted(items)[:400]:
            extra = ""
            if kids:
                extra = " | " + kids[0]
            print(f"   {path}:{line}: {msg[:150]}{extra[:200]}")


def main() -> None:
    cmd = sys.argv[1]
    if cmd == "rewrite":
        root = pathlib.Path(sys.argv[2])
        plan = json.loads(pathlib.Path(sys.argv[3]).read_text())
        print("rewrote", rewrite(root, plan))
    elif cmd == "delete":
        root = pathlib.Path(sys.argv[2])
        spans = [tuple(x) for x in json.loads(pathlib.Path(sys.argv[3]).read_text())]
        done = delete_items(root, spans)
        for path, bodies in done.items():
            print(f"deleted {len(bodies)} item(s) from {path}")
    elif cmd == "revert":
        root = pathlib.Path(sys.argv[2])
        plan = json.loads(pathlib.Path(sys.argv[3]).read_text())
        print("reverted:", sorted({n for _, n in revert(root, plan, {r["name"] for r in plan})}))
    elif cmd == "keep-public":
        root = pathlib.Path(sys.argv[2])
        plan = json.loads(pathlib.Path(sys.argv[3]).read_text())
        keep_public(root, plan, pathlib.Path(sys.argv[4]), sys.argv[5])
    elif cmd == "diag":
        crate = None
        args = sys.argv[2:]
        if "--crate" in args:
            i = args.index("--crate")
            crate = args[i + 1]
            del args[i:i + 2]
        diag(pathlib.Path(args[0]), crate)
    else:
        raise SystemExit(__doc__)


if __name__ == "__main__":
    main()
TOOL_5_END
chmod +x "$out/narrow.py"

cat > "$out/usefix.py" <<'TOOL_6_END'
#!/usr/bin/env python3
"""`use` statement surgery (session-local, issue #129).

  usefix.py apply ROOT LOG.jsonl        E0364/E0365: the `pub use` that re-exports a
                                         now-`pub(crate)` item becomes `pub(crate) use`
                                         with every leaf kept, and is journaled
  usefix.py promote ROOT KEPT.json      journaled statements: leaves whose item stayed
                                         public go back under `pub use`
  usefix.py unused ROOT LOG.jsonl       remove the leaves rustc reports unused; an
                                         emptied statement goes with its attributes
  usefix.py journal-clear
"""
from __future__ import annotations

import collections
import json
import pathlib
import re
import sys

sys.path.insert(0, "/tmp/nixie-129")
from narrow import _tokens, item_start  # noqa: E402

USE_START = re.compile(r"(?m)^([ \t]*)(pub(?:\([^)]*\))?)?([ \t]*)use([ \t])")
USE_KW = re.compile(r"(pub(?:\([^)]*\))?)?([ \t]*)use([ \t])")


class Tree:
    def __init__(self, kind, name=None, alias=None, prefix=(), children=None, start=0, end=0):
        self.kind = kind  # 'leaf' | 'glob' | 'group'
        self.name = name  # last path segment for a leaf, None for a group/glob
        self.alias = alias
        self.prefix = list(prefix)  # path segments before the name / brace group
        self.children = children or []
        self.start, self.end = start, end

    def leaves(self):
        if self.kind == "leaf":
            yield self
        for c in self.children:
            yield from c.leaves()


TOK = re.compile(r"::|[A-Za-z_][A-Za-z0-9_]*|[{}*,;]|\s+")


def tokenize(text, start, end):
    out, i = [], start
    while i < end:
        m = TOK.match(text, i)
        if not m:
            raise SystemExit(f"usefix: cannot tokenize use statement at {start}: {text[i:i + 30]!r}")
        if not m.group().isspace():
            out.append((m.start(), m.end(), m.group()))
        i = m.end()
    return out


def is_ident(tok):
    return bool(re.match(r"[A-Za-z_]", tok)) and tok != "as"


def parse(text, kw):
    """Parse the `use` statement whose visibility or `use` keyword is at `kw`.
    Returns (tree, match, index_of_semicolon)."""
    m = USE_KW.match(text, kw)
    if not m:
        raise SystemExit(f"usefix: no use keyword at {kw}")
    use_kw = kw + len(m.group(1) or "") + len(m.group(2))
    depth, end = 0, None
    for i, c in _tokens(text[use_kw:]):
        if c in "{([":
            depth += 1
        elif c in ")}]":
            depth -= 1
        elif c == ";" and depth == 0:
            end = use_kw + i
            break
    if end is None:
        raise SystemExit(f"usefix: no `;` ends the use statement at {kw}")
    toks = tokenize(text, m.end(), end)
    pos = 0

    def peek(k=0):
        j = pos + k
        return toks[j][2] if j < len(toks) else None

    def parse_path():
        nonlocal pos
        segs = []
        if peek() == "::":
            segs.append("::")
            pos += 1
        while True:
            if is_ident(peek()) and peek(k=1) == "::" and is_ident(peek(k=2)):
                segs.append(peek())
                pos += 2
                continue
            if is_ident(peek()):
                segs.append(peek())
                pos += 1
            break
        return segs

    def parse_tree():
        nonlocal pos
        start = toks[pos][0]
        prefix = parse_path()
        if peek() == "::" and peek(k=1) == "*":
            t = Tree("glob", prefix=prefix, start=start, end=toks[pos + 1][1])
            pos += 2
            return t
        if peek() == "::" and peek(k=1) == "{":
            pos += 2
            t = Tree("group", prefix=prefix, start=start)
            while peek() not in (None, "}"):
                t.children.append(parse_tree())
                if peek() == ",":
                    pos += 1
            pos += 1  # `}`
            t.end = toks[pos - 1][1]
            return t
        alias = None
        if peek() == "as":
            alias = peek(k=1)
            pos += 2
        t = Tree("leaf", name=prefix[-1], alias=alias, prefix=prefix[:-1], start=start, end=toks[pos - 1][1])
        return t

    root = Tree("group", start=use_kw, end=end)
    if peek() == "{":
        pos += 1
        while peek() not in (None, "}"):
            root.children.append(parse_tree())
            if peek() == ",":
                pos += 1
    else:
        root.children.append(parse_tree())
    return root, m, end


def split_preamble(pre: str):
    """The lines above a statement: (comment lines, attribute lines)."""
    comments = [l for l in pre.split("\n") if l.strip()]
    attrs = [l for l in comments if l.strip().startswith("#[")]
    docs = [l for l in comments if not l.strip().startswith("#[")]
    return docs, attrs


def full(leaf) -> str:
    """Identity of a leaf: its full path, with the alias."""
    s = "::".join(leaf.prefix + [leaf.name])
    return s + (f" as {leaf.alias}" if leaf.alias else "")


def render(tree):
    def path(segs):
        if segs and segs[0] == "::":
            return "::" + "::".join(segs[1:])
        return "::".join(segs)

    if tree.kind == "leaf":
        s = path(tree.prefix + [tree.name])
        return s + (f" as {tree.alias}" if tree.alias else "")
    if tree.kind == "glob":
        return path(tree.prefix) + "::*"
    if not tree.prefix and len(tree.children) == 1:
        return render(tree.children[0])
    inner = ", ".join(render(c) for c in tree.children)
    if tree.prefix:
        return path(tree.prefix) + "::{" + inner + "}"
    return "{" + inner + "}"


def prune(tree, drop_positions):
    """Remove the leaves whose `start` is in `drop_positions`.  Returns True
    when the tree itself became empty."""
    if tree.kind == "leaf":
        return tree.start in drop_positions
    if tree.kind == "glob":
        return False
    tree.children = [c for c in tree.children if not prune(c, drop_positions)]
    return not tree.children


def partition(tree, keep):
    """Copy of `tree` with only the leaves for which keep(leaf) is True; None
    when nothing is kept."""
    if tree.kind == "leaf":
        return tree if keep(tree) else None
    if tree.kind == "glob":
        return tree
    kids = [partition(c, keep) for c in tree.children]
    kids = [k for k in kids if k]
    if not kids:
        return None
    t = Tree("group", prefix=tree.prefix, children=kids, start=tree.start, end=tree.end)
    return t


def find_statement(text, offset):
    """(kw, root, end) of the `use` statement containing `offset`, or None."""
    best = None
    for m in USE_START.finditer(text):
        kw = m.start() + len(m.group(1))
        if kw > offset:
            break
        try:
            root, _, end = parse(text, kw)
        except (SystemExit, IndexError):
            continue
        if kw <= offset <= end:
            best = (kw, root, end)
    return best


def leaf_at(root, offset):
    for leaf in root.leaves():
        if leaf.start <= offset < leaf.end + 1 or (offset < leaf.start and False):
            return leaf
    # the whole statement, or a prefix: no single leaf
    return None


JOURNAL = pathlib.Path("/tmp/nixie-129/pruned.jsonl")


def process(root_dir: pathlib.Path, rel: str, actions, mode="prune") -> None:
    """actions: list of (offset, 'drop-unused' | 'narrowed').

    mode "narrow": every statement with a `narrowed` leaf becomes `pub(crate) use`
    with all its leaves kept, and is journaled for `promote`.
    mode "prune": the leaves marked `drop-unused` are removed; an emptied
    statement goes with its attributes and doc comments.
    mode "split": the leaves marked `gate-leaf` move to a statement of their
    own behind `#[cfg(test)]`; the others stay where they were, visible to
    a build without the tests.  A statement whose every leaf is marked is
    gated whole."""
    p = root_dir / rel
    text = p.read_text(encoding="utf-8")
    by_stmt = collections.defaultdict(list)
    for offset, what in actions:
        found = find_statement(text, offset)
        if not found:
            print(f"  usefix: no use statement at {rel}:{offset} for {what}")
            continue
        kw, root, end = found
        by_stmt[kw].append((offset, what))
    for kw in sorted(by_stmt, reverse=True):
        items = by_stmt[kw]
        text = p.read_text(encoding="utf-8")
        tree, m, end = parse(text, kw)
        if mode == "narrow":
            if text.startswith("pub(crate) use", kw):
                continue
            if not text.startswith("pub use", kw):
                print(f"  usefix: {rel}: statement at {kw} is not `pub use`: {text[kw:kw + 20]!r}")
                continue
            text = text[:kw] + "pub(crate) " + text[m.start(3) - 0:] if False else text[:kw] + "pub(crate) " + text[kw + len(m.group(1) or ""):].lstrip()
            with JOURNAL.open("a") as fh:
                fh.write(json.dumps({"path": rel, "tree": render(tree)}) + "\n")
            p.write_text(text, encoding="utf-8")
            print(f"  narrowed use statement {rel}")
            continue
        if mode == "split":
            leaves = list(tree.leaves())
            gate = set()
            for offset, what in items:
                leaf = next((l for l in leaves if l.start <= offset <= l.end), None)
                if leaf is not None:
                    gate.add(leaf.start)
            if not gate:
                continue
            if len(gate) >= len(leaves):
                at = item_start(text, kw)
                indent = re.match(r"[ \t]*", text[text.rfind("\n", 0, at) + 1:at]).group()
                above = text[text.rfind("\n", 0, at - 1) + 1:at].strip() if at else ""
                if above != "#[cfg(test)]":
                    text = text[:at] + indent + "#[cfg(test)]\n" + text[at:]
                    p.write_text(text, encoding="utf-8")
                    print(f"  gated use statement {rel}")
                continue
            keep = partition(tree, lambda l: l.start not in gate)
            move = partition(tree, lambda l: l.start in gate)
            vis = re.match(r"(?:pub(?:\([^)]*\))?\s+)?", text[kw:]).group(0)
            at = item_start(text, kw)
            indent = re.match(r"[ \t]*", text[text.rfind("\n", 0, at) + 1:at]).group()
            text = text[:kw] + text[kw:m.end()] + render(keep) + ";" + text[end + 1:]
            eol = text.find("\n", kw)
            eol = len(text) if eol < 0 else eol + 1
            text = text[:eol] + indent + "#[cfg(test)]\n" + indent + vis + "use " + render(move) + ";\n" + text[eol:]
            p.write_text(text, encoding="utf-8")
            print(f"  split use statement {rel}: {render(move)} behind cfg(test)")
            continue
        # prune
        leaves = list(tree.leaves())
        drop = set()
        for offset, what in items:
            if what != "drop-unused":
                continue
            leaf = next((l for l in leaves if l.start <= offset <= l.end), None)
            if leaf is None:
                if not leaves or offset <= leaves[0].start:
                    s = item_start(text, kw)
                    e = text.find("\n", end)
                    e = len(text) if e < 0 else e + 1
                    text = text[:s] + text[e:]
                    print(f"  removed whole use statement {rel}")
                    p.write_text(text, encoding="utf-8")
                    tree = None
                    break
                continue
            drop.add(leaf.start)
        if tree is None:
            continue
        if not drop:
            continue
        remaining = [l for l in leaves if l.start not in drop]
        if not remaining and tree.children and all(c.kind == "glob" for c in tree.children) and all(
            c.prefix and c.prefix[-1] == "prelude" for c in tree.children
        ):
            # a `prelude::*` glob is unused under `std` only: it becomes the
            # crate's `no_std` form instead of being deleted
            indent = re.match(r"[ \t]*", text[text.rfind("\n", 0, kw) + 1:kw]).group()
            new_lines = "".join(f'#[cfg(not(feature = "std"))]\n{indent}use {render(c)};\n' for c in tree.children)
            s_ = item_start(text, kw)
            e_ = text.find("\n", end)
            e_ = len(text) if e_ < 0 else e_ + 1
            text = text[:s_] + new_lines + text[e_:]
            print(f"  prelude glob -> no_std form in {rel}")
            p.write_text(text, encoding="utf-8")
            continue
        if not remaining:
            s = item_start(text, kw)
            e = text.find("\n", end)
            e = len(text) if e < 0 else e + 1
            text = text[:s] + text[e:]
            print(f"  removed emptied use statement {rel}")
        else:
            new = partition(tree, lambda l: l.start not in drop)
            text = text[:kw] + text[kw:m.end()] + render(new) + ";" + text[end + 1:]
            print(f"  pruned use statement {rel}")
        p.write_text(text, encoding="utf-8")


def preamble_of(text: str, kw: int) -> str:
    """The comment and attribute lines directly above the statement at `kw`."""
    return text[item_start(text, kw):kw]


def promote(root: pathlib.Path, narrowed: set[str]) -> int:
    """For every journaled `pub use` tree, the statements that are its
    remnants – `pub use` and `pub(crate) use` statements whose leaves all
    come from that tree – are rebuilt as one `pub use` of the leaves whose
    item is public (never narrowed, or narrowed and reverted), in the
    original shape and order, and one `pub(crate) use` of the rest, where
    the first remnant stood.  Idempotent; run after every compile."""
    if not JOURNAL.exists():
        return 0
    by_path = collections.defaultdict(list)
    with JOURNAL.open() as fh:
        for raw in fh:
            rec = json.loads(raw)
            by_path[rec["path"]].append(rec["tree"])
    total = 0
    for rel, origs in by_path.items():
        p = root / rel
        if not p.exists():
            continue
        text = p.read_text(encoding="utf-8")
        changed = False
        for original in origs:
            orig_tree, _, _ = parse("use " + original + ";", 0)
            ids = [full(l) for l in orig_tree.leaves()]
            remnants = []
            for mm in re.finditer(r"(?m)^[ \t]*(pub(?:\(crate\))?)[ \t]+use[ \t]", text):
                kw = mm.start() + len(re.match(r"[ \t]*", mm.group()).group())
                try:
                    tree, m, end = parse(text, kw)
                except (SystemExit, IndexError):
                    continue
                leaves = list(tree.leaves())
                if not leaves:
                    continue
                rendered = [full(l) for l in leaves]
                if not all(r in ids for r in rendered):
                    continue
                # a sibling statement with leaves from other modules is not a remnant
                if not set(rendered) <= set(ids):
                    continue
                remnants.append((kw, m, end, rendered, text.startswith("pub use", kw)))
            if not remnants:
                continue
            present = [r for _, _, _, rendered, _ in remnants for r in rendered]
            present_set = set(present_set) if False else set(present)

            def is_public(ident: str) -> bool:
                return re.sub(r" as .*$", "", ident).split("::")[-1] not in narrowed

            public_ids = {r for r in ids if r in present_set and is_public(r)}
            rest_ids = present_set - public_ids
            if not public_ids:
                continue
            pub_t = partition(orig_tree, lambda l: full(l) in public_ids)
            cr_t = partition(orig_tree, lambda l: full(l) in rest_ids)
            want = ["pub use " + render(pub_t) + ";"] + (["pub(crate) use " + render(cr_t) + ";"] if cr_t else [])
            current = []
            for kw, m, end, rendered, is_pub in remnants:
                tree, _, _ = parse(text, kw)
                current.append(("pub use " if is_pub else "pub(crate) use ") + render(tree) + ";")
            if sorted(current) == sorted(want) and len(current) == len(want):
                continue
            first = min(remnants, key=lambda r: r[0])
            first_text, first = text, first  # (the text the remnants were parsed from)
            indent = re.match(r"[ \t]*", text[text.rfind("\n", 0, first[0]) + 1:first[0]]).group()
            s_ = None
            for kw, m, end, _, _ in sorted(remnants, reverse=True):
                a_ = item_start(text, kw)
                e_ = text.find("\n", end)
                e_ = len(text) if e_ < 0 else e_ + 1
                s_ = a_
                text = text[:a_] + text[e_:]
            # the statement's own comment and attributes stay: the comment
            # once, every attribute before each statement it gated
            pre = text[s_:remnants[0][0]] if False else preamble_of(first_text, first[0])
            docs, attrs = split_preamble(pre)
            head = "".join(d + "\n" for d in docs)
            attr = "".join(indent + a.strip() + "\n" for a in attrs)
            body = "".join(attr + w + "\n" for w in want)
            text = text[:s_] + head + body + text[s_:]
            changed = True
            total += 1
        if changed:
            p.write_text(text, encoding="utf-8")
    return total


def unused_counts(log: pathlib.Path):
    """{(file, line, col): how many units of the crate reported the leaf
    unused}.  2: unused even with the tests (the plain unit and the test
    unit); 1: unused by the plain unit alone, so the tests use it."""
    out = collections.Counter()
    with log.open(encoding="utf-8", errors="replace") as f:
        for raw in f:
            try:
                m = json.loads(raw)
            except json.JSONDecodeError:
                continue
            if m.get("reason") != "compiler-message":
                continue
            d = m["message"]
            if (d.get("code") or {}).get("code") != "unused_imports":
                continue
            for sp in d["spans"]:
                if sp["is_primary"] and not sp["file_name"].startswith("/"):
                    out[(sp["file_name"], sp["line_start"], sp["column_start"])] += 1
    return out


def unused_positions(log: pathlib.Path):
    """{(file, line, col)}: every leaf rustc reported unused, once or twice."""
    return set(unused_counts(log))


def gate_unused(root: pathlib.Path, all_targets: pathlib.Path, argv_plain: str, argv_harness: str = '') -> int:
    """Imports unused without the unit tests but used with them get
    `#[cfg(test)]`: a leaf of a mixed statement is split off.  A `prelude::*`
    glob also serves the `no_std` build, so it is gated with
    `any(test, not(feature = "std"))`."""
    # the leaves unused in the plain unit and used in the harness unit: the
    # tests alone reach them (two cache reads after the one compile)
    # the plain unit's verdict is in the count (both units -> twice), the
    # harness unit's in the one cache read that follows the compile
    counts = unused_counts(all_targets)
    harness = unused_positions(pathlib.Path(argv_harness)) if argv_harness else set()
    plain = {k for k, n in counts.items() if n >= 2} | {k for k, n in counts.items() if n == 1 and k not in harness}
    lib_only = (plain - harness) if argv_harness else {k for k, n in counts.items() if n == 1}
    by_file = collections.defaultdict(set)
    for f_, l, c in lib_only:
        by_file[f_].add((l, c))
    n = 0
    std_feature = {}
    for rel, positions in sorted(by_file.items()):
        p = root / rel
        if not p.exists():
            continue
        crate = rel.split("/")[0] if not str(rel).startswith(str(root)) else pathlib.Path(rel).relative_to(root).parts[0]
        if crate not in std_feature:
            toml = root / crate / "Cargo.toml"
            std_feature[crate] = bool(toml.exists() and re.search(r"(?m)^std\s*=", toml.read_text(encoding="utf-8", errors="replace")))
        has_std = std_feature[crate]
        # bottom-up in one pass: an edit leaves every earlier position valid
        for _ in range(200):
            text = p.read_text(encoding="utf-8")
            offs, pos = [], 0
            for ln in text.split("\n"):
                offs.append(pos)
                pos += len(ln) + 1
            stmts = {}
            owner = {}
            for (l, c) in positions:
                if l - 1 >= len(offs):
                    continue
                off = offs[l - 1] + c - 1
                while off < len(text) and text[off] in " \t":
                    off += 1
                found = find_statement(text, off)
                if not found:
                    continue
                kw, tree, end = found
                owner[(l, c)] = kw
                if text[max(0, text.rfind("\n", 0, kw)):kw].strip().endswith("cfg(test)]") or text[max(0, text.rfind("\n", 0, kw)):kw].strip().endswith('feature = "std"))]'):
                    continue
                leaf = next((x for x in tree.leaves() if x.start <= off <= x.end), None)
                stmts.setdefault(kw, set()).add(leaf.start if leaf else -1)
            if not stmts:
                break
            kw = max(stmts)
            text = p.read_text(encoding="utf-8")
            tree, m, end = parse(text, kw)
            leaves = list(tree.leaves())
            gated = [x for x in leaves if x.start in stmts[kw] or -1 in stmts[kw]]
            if not leaves:
                # a glob statement (or one whose leaves all live in nested globs)
                if tree.children and -1 in stmts[kw]:
                    indent = re.match(r"[ \t]*", text[text.rfind("\n", 0, kw) + 1:kw]).group()
                    s_ = item_start(text, kw)
                    e_ = text.find("\n", end)
                    e_ = len(text) if e_ < 0 else e_ + 1
                    attr = ('#[cfg(any(test, not(feature = "std")))]\n' if has_std else "#[cfg(test)]\n") + indent
                    text = text[:s_] + attr + text[s_:e_] + text[e_:]
                    p.write_text(text, encoding="utf-8")
                    n += 1
                    positions = {(a, b) for (a, b) in positions if not (s_ <= offs[min(len(offs), a) - 1] + b - 1 <= e_) and a - 1 < len(offs)}
                    continue
                break
            if not gated:
                break
            indent = re.match(r"[ \t]*", text[text.rfind("\n", 0, kw) + 1:kw]).group()
            is_prelude_glob = tree.children and all(c.kind == "glob" and c.prefix and c.prefix[-1] == "prelude" for c in tree.children)
            # a `prelude::*` glob also serves the `no_std` build, where the
            # crate has a `std` feature to turn off
            prelude_gate = '#[cfg(any(test, not(feature = "std")))]\n' if (is_prelude_glob and has_std) else "#[cfg(test)]\n"
            attr = prelude_gate + indent
            rest = [x for x in leaves if x not in gated]
            new = ""
            if rest:
                cr = partition(tree, lambda x: x in rest)
                new += text[kw:m.end()] + render(cr) + ";\n" + indent
            gt = partition(tree, lambda x: x in gated)
            new += attr + text[kw:m.end()] + render(gt) + ";\n"
            s_ = item_start(text, kw)
            e_ = text.find("\n", end)
            e_ = len(text) if e_ < 0 else e_ + 1
            docs, attrs = split_preamble(text[s_:kw])
            head = "".join(d + "\n" for d in docs) + "".join(indent + a.strip() + "\n" for a in attrs)
            text = text[:s_] + head + new + text[e_:]
            p.write_text(text, encoding="utf-8")
            n += 1
            # the gate moved this statement a line down: its own positions
            # would now land on the statement above it, so they are forgotten
            positions = {q for q in positions if owner.get(q) != kw}
            # bottom-up, the positions above are still valid: the next statement
    return n


def collect(log: pathlib.Path, include_narrowed: bool):
    """Returns {file: [(line, col, what)]}."""
    out = collections.defaultdict(list)
    unused, reexport = [], []
    with log.open(encoding="utf-8", errors="replace") as f:
        for raw in f:
            try:
                m = json.loads(raw)
            except json.JSONDecodeError:
                continue
            if m.get("reason") != "compiler-message":
                continue
            d = m["message"]
            code = (d.get("code") or {}).get("code") or ""
            if code == "unused_imports" and not include_narrowed:
                for sp in d["spans"]:
                    if sp["is_primary"] and not sp["file_name"].startswith("/"):
                        unused.append((sp["file_name"], sp["line_start"], sp["column_start"]))
            elif code in ("E0364", "E0365") and include_narrowed:
                for sp in d["spans"]:
                    if sp["is_primary"] and not sp["file_name"].startswith("/"):
                        reexport.append((sp["file_name"], sp["line_start"], sp["column_start"]))
    for f_, l, c in reexport:
        out[f_].append(((l, c), "narrowed"))
    for f_, l, c in unused:
        out[f_].append(((l, c), "drop-unused"))
    return out


def main() -> None:
    cmd = sys.argv[1]
    if cmd == "journal-clear":
        JOURNAL.unlink(missing_ok=True)
        return
    root, log = pathlib.Path(sys.argv[2]), pathlib.Path(sys.argv[3])
    if cmd == "gate-std":
        print("gated", gate_std(root, log), "import(s) used under std only")
        return
    if cmd == "gate-unused":
        print("gated", gate_unused(root, pathlib.Path(sys.argv[3]), sys.argv[4]), "import(s) used only by tests")
        return
    if cmd == "promote":
        plan = json.loads(pathlib.Path(sys.argv[3]).read_text())
        kept = set(json.loads(pathlib.Path(sys.argv[4]).read_text())) if pathlib.Path(sys.argv[4]).exists() else set()
        narrowed = {r["name"] for r in plan} - kept
        print("promoted", promote(root, narrowed), "re-exports")
        return
    files = collect(log, include_narrowed=(cmd == "apply"))
    if cmd in ("unused", "gate-unused"):
        # one compile, two cache reads: PLAIN.log and TEST.log follow the log
        test_l = pathlib.Path(sys.argv[4])
        ut = unused_positions(test_l)
        counts = unused_counts(log)
        up = {k for k, n in counts.items() if n >= 2} | {k for k, n in counts.items() if n == 1 and k not in ut}
        if cmd == "unused":
            twice = up & ut          # unused in both units: pruned
            for f_ in list(files):
                files[f_] = [((l, c), w) for ((l, c), w) in files[f_] if (f_, l, c) in twice]
                if not files[f_]:
                    del files[f_]
        else:
            raise SystemExit("use fix.py gate-unused: call gate-unused through gate_unused()")
    print("use statements touched:", len(files))
    for rel, actions in sorted(files.items()):
        text = (root / rel).read_text(encoding="utf-8")
        line_off, pos = [], 0
        for ln in text.split("\n"):
            line_off.append(pos)
            pos += len(ln) + 1
        resolved = []
        for (l, c), what in actions:
            off = line_off[l - 1] + c - 1
            while off < len(text) and text[off] in " \t":
                off += 1
            resolved.append((off, what))
        process(root, rel, resolved, mode=("narrow" if cmd == "apply" else "prune"))



def gate_std(root: pathlib.Path, log: pathlib.Path) -> int:
    """Imports the `no_std` build reports unused are used under `std` only:
    `#[cfg(any(test, feature = "std"))]` goes above them."""
    poss = unused_positions(log)
    by_file = collections.defaultdict(set)
    for f_, l, c in poss:
        by_file[f_].add((l, c))
    n = 0
    for rel, ps in sorted(by_file.items()):
        p = root / rel
        if not p.exists():
            continue
        text = p.read_text(encoding="utf-8")
        for _ in range(100):
            text = p.read_text(encoding="utf-8")
            offs, pos = [], 0
            for ln in text.split("\n"):
                offs.append(pos)
                pos += len(ln) + 1
            target = None
            for (l, c) in sorted(ps, reverse=True):
                if l - 1 >= len(offs):
                    continue
                off = offs[l - 1] + c - 1
                while off < len(text) and text[off] in " \t":
                    off += 1
                found = find_statement(text, off)
                if not found:
                    continue
                kw, tree, end = found
                line_start = text.rfind("\n", 0, kw) + 1
                indent = re.match(r"[ \t]*", text[line_start:kw]).group()
                above = text[text.rfind("\n", 0, line_start - 1) + 1:line_start].strip() if line_start else ""
                if above == '#[cfg(any(test, feature = "std"))]':
                    continue
                target = (line_start, indent, above)
                break
            if target is None:
                break
            line_start, indent, above = target
            if above == '#[cfg(any(test, not(feature = "std")))]':
                # needed neither without std nor by the tests: the tests alone
                a = text.rfind("\n", 0, line_start - 1) + 1
                text = text[:a] + "#[cfg(test)]\n" + indent + text[line_start:]
            else:
                text = text[:line_start] + '#[cfg(any(test, feature = "std"))]\n' + indent + text[line_start:]
            p.write_text(text, encoding="utf-8")
            n += 1
    return n


if __name__ == "__main__":
    main()
TOOL_6_END
chmod +x "$out/usefix.py"

cat > "$out/dead.py" <<'TOOL_7_END'
#!/usr/bin/env python3
"""Dead-code deletion driven by rustc's `dead_code` spans (session-local).

  dead.py list  LOG.jsonl PREFIX            unique dead diagnostics under PREFIX
  dead.py apply ROOT LIST.json [--dry]      delete what the list names

A list entry is [path, line, col, action] where (line, col) is the 1-based
position of the element's name at the time of the compile that reported it.
Actions:
  item     a function, method, struct, enum, trait, const, static, type
           alias, associated item, or a whole `impl` block
  field    a struct field (its doc comments go with it)
  variant  an enum variant (its doc comments go with it)
"""
from __future__ import annotations

import collections
import json
import pathlib
import re
import sys

sys.path.insert(0, "/tmp/nixie-129")
from narrow import _tokens, item_end, item_start  # noqa: E402
import fix  # noqa: E402

ITEM_KINDS = {
    "function", "method", "methods", "struct", "enum", "trait", "constant", "static",
    "type alias", "associated function", "associated functions", "associated constant",
    "associated constants", "associated items", "associated item", "module", "union",
}
DECL_PREFIX = re.compile(
    r'^\s*(pub(\([^)]*\))?\s+)?(default\s+|const\s+|async\s+|unsafe\s+|extern\s+("[^"]*"|\S+)\s+)*'
    r'(fn|struct|enum|trait|type|const|static|union|mod)\s+$'
)
IMPL_PREFIX = re.compile(r"^\s*(pub(\([^)]*\))?\s+)?unsafe\s+(auto\s+)?(trait|impl)\s+")


def line_offsets(text):
    offs, pos = [], 0
    for ln in text.split("\n"):
        offs.append(pos)
        pos += len(ln) + 1
    return offs


def diag_counts(log: pathlib.Path, prefix: str):
    """{(file, line, col, message): how many units of the crate reported it}.
    One `--all-targets` compile builds the crate as the plain unit and again
    as the unit-test harness: a diagnostic from both (count 2) is dead even
    with the tests, one from the plain unit alone (count 1) is reached by the
    tests only.  No second compile is needed."""
    out = collections.Counter()
    with log.open(encoding="utf-8", errors="replace") as f:
        for raw in f:
            try:
                m = json.loads(raw)
            except json.JSONDecodeError:
                continue
            if m.get("reason") != "compiler-message":
                continue
            d = m["message"]
            if (d.get("code") or {}).get("code") != "dead_code":
                continue
            for s in d["spans"]:
                if not s["is_primary"] or not s["file_name"].startswith(prefix):
                    continue
                key = (s["file_name"], s["line_start"], s["column_start"], d["message"].split(" | ")[0])
                out[key] += 1
    return out


def diag_list(log: pathlib.Path, prefix: str):
    """Unique dead_code diagnostics: {(file, line, col): (message, text)}."""
    out = {}
    with log.open(encoding="utf-8", errors="replace") as f:
        for raw in f:
            try:
                m = json.loads(raw)
            except json.JSONDecodeError:
                continue
            if m.get("reason") != "compiler-message":
                continue
            d = m["message"]
            if (d.get("code") or {}).get("code") != "dead_code":
                continue
            for s in d["spans"]:
                if not s["is_primary"] or not s["file_name"].startswith(prefix):
                    continue
                key = (s["file_name"], s["line_start"], s["column_start"])
                out.setdefault(key, (d["message"].split(" | ")[0], s["text"][0]["text"] if s["text"] else ""))
    return out


def classify(msg: str) -> str:
    head = re.split(r" `| (?:is|are) ", msg, maxsplit=1)[0]
    if head in ("field", "fields"):
        return "field"
    if head in ("variant", "variants"):
        return "variant"
    if head in ITEM_KINDS or head.startswith("multiple"):
        return "item"
    return "?" + head


def element_range(text: str, offs: list[int], line: int, col: int, action: str):
    """(start, end) character range of the element named at line/col, extended
    to whole lines, including leading attributes and doc comments."""
    name = offs[line - 1] + col - 1
    line_start = text.rfind("\n", 0, name) + 1
    head = text[line_start:name]
    if action == "item":
        if not (DECL_PREFIX.match(head) or IMPL_PREFIX.match(head) or re.match(r"^\s*(pub(\([^)]*\))?\s+)?impl\b", head)):
            return None
        start = item_start(text, line_start + (len(head) - len(head.lstrip())))
        end = item_end(text, line_start + (len(head) - len(head.lstrip())))
    elif action == "field":
        if not re.match(r"^\s*(pub(\([^)]*\))?\s+)?$", head) or not re.match(r"(r#)?[A-Za-z_][A-Za-z0-9_]*\s*:", text[name:]):
            return None
        indent = len(head) - len(head.lstrip())
        start = item_start(text, line_start + indent)
        # to the comma at bracket depth zero
        depth, end = 0, None
        i = name
        while i < len(text):
            c = text[i]
            if c == "/" and text.startswith("//", i):
                i = text.find("\n", i)
                continue
            if c in "([":
                depth += 1
            elif c in ")]":
                depth -= 1
            elif c == "," and depth == 0:
                end = i + 1
                break
            elif c == "\n" and depth == 0 and text[i:].lstrip().startswith("}"):
                break
            i += 1
        if end is None:
            end = text.rfind("\n", 0, i)  # last field without a trailing comma
    else:  # variant
        if head.strip() or not re.match(r"(r#)?[A-Za-z_][A-Za-z0-9_]*\s*(\(|\{|=|,|$)", text[name:]):
            return None
        indent = len(head) - len(head.lstrip())
        start = item_start(text, line_start + indent)
        depth, end = 0, None
        i = name
        while i < len(text):
            c = text[i]
            if c == "/" and text.startswith("//", i):
                i = text.find("\n", i)
                continue
            if c in "([{":
                depth += 1
            elif c in ")]}":
                depth -= 1
            elif c == "," and depth == 0:
                end = i + 1
                break
            elif c == "\n" and depth == 0 and text[i:].lstrip().startswith("}"):
                break
            i += 1
        if end is None:
            end = text.rfind("\n", 0, i)
    # whole lines
    s = text.rfind("\n", 0, start) + 1
    nl = text.find("\n", end)
    e = len(text) if nl < 0 else nl + 1
    tail = text[end:None if nl < 0 else nl]
    return s, e, tail


def apply(root: pathlib.Path, entries, dry: bool = False):
    by_file = collections.defaultdict(list)
    for e in entries:
        by_file[e[0]].append((e[1], e[2], e[3]))
    stats = collections.Counter()
    for path, items in sorted(by_file.items()):
        p = root / path
        text = p.read_text(encoding="utf-8")
        offs = line_offsets(text)
        ranges = []
        for line, col, action in sorted(set(items), reverse=True):
            r = element_range(text, offs, line, col, action)
            if r is None:
                print(f"  SKIP {path}:{line}:{col} {action}: not at an element start")
                stats["skip"] += 1
                continue
            s, e, tail = r
            if tail.strip() and not tail.strip().startswith("//"):
                print(f"  SKIP {path}:{line}:{col} {action}: code follows the element: {tail.strip()[:50]!r}")
                stats["skip"] += 1
                continue
            # a default method of a trait is never deleted outright: it loses
            # its body and stays declared, so an impl that overrides it still pairs
            inner = [b for b in fix.blocks(text) if b[0] < s and b[1] > s]
            if inner:
                op, cl, hs, kind = max(inner, key=lambda b: b[0])
                if kind == "trait":
                    body_open = None
                    depth = 0
                    for k, ch in _tokens(text[s:e]):
                        if ch in "([":
                            depth += 1
                        elif ch in ")]":
                            depth -= 1
                        elif ch == "{" and depth == 0:
                            body_open = s + k
                            break
                        elif ch == ";" and depth == 0:
                            break
                    if body_open is not None:
                        # signature ends at the last code character before the brace
                        sig_end = body_open
                        while sig_end > s and text[sig_end - 1] in " \t\n":
                            sig_end -= 1
                        text = text[:sig_end] + ";\n" + text[e:]
                        stats["unbodied"] += 1
                        p.write_text(text, encoding="utf-8")
                        continue  # (the deletions of this pass wait: see below)
            first_line = text[s:text.find("\n", s)].strip()
            last_line = text[text.rfind("\n", s, e - 1) + 1:e - 1].strip()
            ranges.append((s, e, action, first_line[:80], last_line[-30:]))
            stats[action] += 1
            if not dry:
                m_ = re.match(r"(?:pub(?:\([^)]*\))?\s+)?(?:async\s+|unsafe\s+|const\s+|static\s+)*(?:fn|struct|enum|trait|type|const|static)\s+([A-Za-z_][A-Za-z0-9_]*)", first_line)
                if m_:
                    # the loop's own deletions: the repair never deletes a
                    # test over one of them (a count can only ever delete)
                    deadf = pathlib.Path("/tmp/nixie-129/dead-names.txt")
                    known = set(deadf.read_text().split()) if deadf.exists() else set()
                    deadf.write_text("\n".join(sorted(known | {m_.group(1)})) + "\n")
            if dry:
                print(f"  {action:8} {path.split('/')[-1]}:{text.count(chr(10), 0, s) + 1}-{text.count(chr(10), 0, e)} "
                      f"lines={text[s:e].count(chr(10))} | {first_line[:70]} | …{last_line}")
        if dry:
            continue
        ranges.sort()
        if stats["unbodied"]:
            # an unbodied trait method has already changed the text: the
            # ranges below were measured before it and would cut in the
            # wrong place. They come back with the next compile.
            continue
        # a range contained in another (an impl block and one of its
        # methods) goes with the outer one: the inner cut would shift the
        # outer offsets
        outer = []
        for r in sorted(ranges):
            if outer and r[0] >= outer[-1][0] and r[1] <= outer[-1][1]:
                continue
            outer.append(r)
        for s, e, *_ in reversed(outer):  # bottom-up
            # one blank line on each side -> drop the second
            if e < len(text) and text[e] == "\n" and s >= 2 and text[s - 2:s] == "\n\n":
                e += 1
            text = text[:s] + text[e:]
        p.write_text(text, encoding="utf-8")
    return stats


GATED = pathlib.Path("/tmp/nixie-129/gated-names.txt")


def cfgtest(root: pathlib.Path, entries, dry: bool = False) -> None:
    """`#[cfg(test)]` above each item named in `entries`: dead without the
    unit tests, live with them.  The names go to a registry the repair pass
    reads: an item that references a gated one is gated in its turn, never
    deleted."""
    by_file = collections.defaultdict(list)
    all_types = set()  # the types gated: their impl blocks go with them
    for e in entries:
        by_file[e[0]].append((e[1], e[2]))
    if not dry:
        known = set(GATED.read_text().split()) if GATED.exists() else set()
        known.update(e[4] for e in entries if len(e) > 4 and e[4])
        GATED.write_text("\n".join(sorted(known)) + "\n")
    n = 0
    for path, items in sorted(by_file.items()):
        p = root / path
        text = p.read_text(encoding="utf-8")
        offs = line_offsets(text)
        inserts = []
        gated_types = set()
        for line, col in sorted(set(items), reverse=True):
            name = offs[line - 1] + col - 1
            line_start = text.rfind("\n", 0, name) + 1
            head = text[line_start:name]
            mt = re.match(r"\s*(?:pub(?:\([^)]*\))?\s+)?(struct|enum|union)\s+([A-Za-z_][A-Za-z0-9_]*)", text[line_start:])
            if mt:
                gated_types.add(mt.group(2))
            if not (DECL_PREFIX.match(head) or re.match(r"^\s*(pub(\([^)]*\))?\s+)?impl\b", head)):
                print(f"  SKIP {path}:{line}:{col}: not an item start")
                continue
            # the house form: after the doc comment, directly above the item
            at = line_start
            indent = text[line_start:line_start + (len(head) - len(head.lstrip()))]
            inner = [b for b in fix.blocks(text) if b[0] < name < b[1]]
            if inner and max(inner, key=lambda b: b[0])[3] == "trait":
                # a member of a trait definition: the trait is what is test-only
                op, cl, hs, _ = max(inner, key=lambda b: b[0])
                first_code = hs
                for j, ch in _tokens(text[hs:op]):
                    if ch.strip():
                        first_code = hs + j
                        break
                at = text.rfind("\n", 0, first_code) + 1
                indent = text[at:first_code]
                if text[max(0, at - 16):at] == "#[cfg(test)]\n" + indent:
                    continue
            inserts.append((at, indent))
        seen_at = set()
        for at, indent in inserts:  # bottom-up
            if at in seen_at:
                continue
            seen_at.add(at)
            text = text[:at] + indent + "#[cfg(test)]\n" + text[at:]
            n += 1
        p.write_text(text, encoding="utf-8")
        # a type behind cfg(test) takes its impl blocks with it: left in
        # place they name a type a build without the tests cannot see, and
        # the repair pass would take them for orphans and delete them, the
        # methods the tests call included
        all_types.update(gated_types)
    if not dry:
        n += gate_impls(root, by_file)
    print(("would gate" if dry else "gated"), n, "items behind cfg(test)")


def gate_impls(root, by_file):
    """`#[cfg(test)]` above every impl block, in the file of a type that went
    behind cfg(test) in this step, whose self type is that type.  Only that
    file: two modules of one crate can each define a type of the same name
    (`nixie-sat` has two `BinaryImplicationGraph`), and the other one's impls
    are production code.  Elsewhere an `impl` of the gated type fails to
    compile, and the repair pass gates that block where it stands."""
    hdr = re.compile(r"^(?:pub(?:\([^)]*\))?\s+)?(?:unsafe\s+)?(?:auto\s+)?impl\b\s*(?:(.*?)\s+for\s+)?(.*)$", re.S)

    def self_type(header):
        out, depth = [], 0
        for ch in fix.code_only(header).strip():
            if ch == "<":
                depth += 1
            elif ch == ">":
                depth -= 1
            elif depth == 0:
                out.append(ch)
        m = hdr.match("".join(out).strip())
        if not m:
            return None
        t = re.sub(r"\s+", " ", (m.group(2) or "")).strip()
        return re.split(r"[<\s&,()]+", t)[0].split("::")[-1] if t else None

    n = 0
    for path in by_file:
        text = (root / path).read_text(encoding="utf-8")
        # the types gated in this file: a definition line that now carries cfg(test)
        gated = set()
        for line, col in set(by_file[path]):
            ls = text.rfind("\n", 0, sum(len(l) + 1 for l in text.split("\n")[:line - 1]) + col - 1) + 1
            m = re.match(r"\s*(?:pub(?:\([^)]*\))?\s+)?(struct|enum|union)\s+([A-Za-z_][A-Za-z0-9_]*)", text[ls:])
            if m:
                gated.add(m.group(2))
        if not gated:
            continue
        inserts = []
        for op, cl, hs, kind in fix.blocks(text):
            if kind != "impl" or self_type(text[hs:op]) not in gated:
                continue
            s = fix.item_start(text, hs)
            if "#[cfg(test)]" in text[s:op] or "#[cfg(any(test" in text[s:op]:
                continue
            inserts.append(s)
        for at in sorted(set(inserts), reverse=True):
            indent = re.match(r"[ \t]*", text[text.rfind("\n", 0, at) + 1:at]).group()
            text = text[:at] + indent + "#[cfg(test)]\n" + text[at:]
            n += 1
        if inserts:
            (root / path).write_text(text, encoding="utf-8")
            print(f"  {len(set(inserts))} impl block(s) of gated types behind cfg(test) in {path}")
    return n

def main() -> None:
    if sys.argv[1] == "list":
        #   dead.py list ALL.log PREFIX [HARNESS.log]
        # HARNESS.log is the one cache read after the all-targets compile. With it:
        #   dead in both units        -> deleted
        #   dead in the plain unit only -> reached by the tests only -> cfg(test)
        #   dead in the harness only  -> public, reached by nothing in the crate
        #                                -> left alone, listed in unreached.txt
        # without them (fallback): by count, which cannot tell the last two
        # apart, so it deletes nothing on a count of one.
        prefix = sys.argv[3]
        all_targets = diag_list(pathlib.Path(sys.argv[2]), prefix)
        plain = harness = None
        if len(sys.argv) > 4:
            # the harness unit's own verdict, read back from cargo's cache;
            # the plain unit's is in the count: both units reported -> twice
            harness = {(f, l, c) for (f, l, c) in diag_list(pathlib.Path(sys.argv[4]), prefix)}
            counts = diag_counts(pathlib.Path(sys.argv[2]), prefix)
            plain = {k[:3] for k, n in counts.items() if n >= 2} | {k[:3] for k, n in counts.items() if n == 1 and k[:3] not in harness}
        else:
            counts = diag_counts(pathlib.Path(sys.argv[2]), prefix)
            if any(n > 2 for n in counts.values()):
                print(f"STOP: the crate was built in more than two units; sort out the units before trusting a count", file=sys.stderr)
                json.dump([], open("/tmp/nixie-129/dead-list.json", "w")); json.dump([], open("/tmp/nixie-129/cfg-list.json", "w"))
                json.dump([], open("/tmp/nixie-129/manual-list.json", "w"))
                sys.exit(3)
        dead_now, cfg, manual, unreached = [], [], [], []
        for (f, l, c), (msg, _) in sorted(all_targets.items()):
            kind = classify(msg)
            k = [f, l, c, kind if kind in ("item", "field", "variant") else "item", re.search(r"`([^`]+)`", msg).group(1) if re.search(r"`([^`]+)`", msg) else ""]
            if plain is None:
                n = counts[(f, l, c, msg)]
                in_plain = in_harness = n >= 2
            else:
                in_plain, in_harness = (f, l, c) in plain, (f, l, c) in harness
            if not in_plain:
                # live in the plain unit: an export, or used by non-test code;
                # never the sweep's to delete
                unreached.append((f, l, c, msg))
                continue
            tag = "dead-even-with-tests" if in_harness else "live-only-for-tests"
            if kind in ("field", "variant"):
                manual.append((tag, msg, f, l, c))
            elif in_harness:
                dead_now.append(k)
            else:
                cfg.append(k)
            print(f"{tag:22} {kind:8} {f}:{l}:{c}: {msg[:100]}")
        json.dump(dead_now, open("/tmp/nixie-129/dead-list.json", "w"))
        json.dump(cfg, open("/tmp/nixie-129/cfg-list.json", "w"))
        json.dump(manual, open("/tmp/nixie-129/manual-list.json", "w"))
        json.dump(unreached, open("/tmp/nixie-129/unreached-list.json", "w"))
        nu = len({k[3] for k in unreached})
        print(f"{len(dead_now)} dead even with the tests, {len(cfg)} live only for the tests, {len(manual)} fields/variants by hand; {nu} raised by the harness unit alone (live in the plain unit: public items nothing reaches, or non-test code's): left alone, unreached-list.json", file=sys.stderr)
        return
    if sys.argv[1] == "cfgtest":
        root = pathlib.Path(sys.argv[2])
        entries = json.loads(pathlib.Path(sys.argv[3]).read_text())
        cfgtest(root, entries, "--dry" in sys.argv)
        return
    root = pathlib.Path(sys.argv[2])
    entries = json.loads(pathlib.Path(sys.argv[3]).read_text())
    dry = "--dry" in sys.argv
    only = None
    if "--only" in sys.argv:
        only = sys.argv[sys.argv.index("--only") + 1]
    if only:
        entries = [e for e in entries if e[3] == only]
    print(dict(apply(root, entries, dry)))


if __name__ == "__main__":
    main()
TOOL_7_END
chmod +x "$out/dead.py"

cat > "$out/fix.py" <<'TOOL_8_END'
#!/usr/bin/env python3
"""Error-driven repair (session-local, issue #129).

  fix.py enclosing ROOT LOG.jsonl PREFIX [--dry] [--codes E0412,E0425,...]
      For every error under PREFIX whose code is in the handled set, find the
      item that encloses the error and delete it: a `fn` whose body or
      signature names what is gone, an `impl`/`trait`/`mod` whose header does,
      a `use` leaf that no longer resolves.

  fix.py empties ROOT PATH...   remove `impl` blocks left empty by deletions
      (those whose header encloses items in the committed version)
"""
from __future__ import annotations

import collections
import json
import pathlib
import re
import subprocess
import sys

sys.path.insert(0, "/tmp/nixie-129")
from narrow import _tokens, item_end, item_start, OPEN  # noqa: E402
import usefix  # noqa: E402

GATED = pathlib.Path("/tmp/nixie-129/gated-names.txt")
GONE = pathlib.Path("/tmp/nixie-129/gone-names.txt")
LOOP_DELETED = pathlib.Path("/tmp/nixie-129/dead-names.txt")
CUT_CODES = {"E0560", "E0599"}
ITEM_CODES = {"E0412", "E0425", "E0433", "E0405", "E0404", "E0411", "E0599", "E0573", "E0463", "E0437", "E0408", "E0106", "E0107", "E0658", "E0782", "E0726", "E0407"}
IMPORT_CODES = {"E0432"}
SKIP_WORDS = ("variant", "variant`")  # `no variant `X` found` is a match arm's, done by hand

FN = re.compile(
    r'^(?:pub(?:\([^)]*\))?\s+)?(?:default\s+|const\s+|async\s+|unsafe\s+|extern\s+(?:"[^"]*"|\S+)\s+)*fn\s+[A-Za-z_][A-Za-z0-9_]*'
)
IMPL = re.compile(r'^(?:pub(?:\([^)]*\))?\s+)?(?:unsafe\s+)?(?:auto\s+)?impl\b')
TRAIT = re.compile(r'^(?:pub(?:\([^)]*\))?\s+)?(?:unsafe\s+)?(?:auto\s+)?trait\b')
MOD = re.compile(r'^(?:pub(?:\([^)]*\))?\s+)?mod\s+[A-Za-z_]')
SECTION = re.compile(r"//\s*(?:=+|[-=─]{2,}).*")


def code_only(s: str) -> str:
    return "".join(c for _, c in _tokens(s))


def blocks(text: str):
    """Every brace block: (open, close, header_start, kind)."""
    out, stack = [], []
    last_boundary = 0
    for i, c in _tokens(text):
        if c == "{":
            stack.append((i, last_boundary))
            last_boundary = i + 1
        elif c == "}":
            if not stack:
                continue
            op, hs = stack.pop()
            code = code_only(text[hs:op]).strip()
            # the item's own attributes are part of its header
            while code.startswith("#[") or code.startswith("#!["):
                depth, k = 0, 0
                for k, ch in enumerate(code):
                    depth += ch in "([{"
                    depth -= ch in ")]}"
                    if depth == 0 and k > 0 and ch == "]":
                        break
                code = code[k + 1:].lstrip()
            if FN.match(code):
                kind = "fn"
            elif IMPL.match(code):
                kind = "impl"
            elif TRAIT.match(code):
                kind = "trait"
            elif MOD.match(code):
                kind = "mod"
            else:
                kind = "other"
            out.append((op, i, hs, kind))
            last_boundary = i + 1
        elif c == ";":
            last_boundary = i + 1
    return out


def item_range(text: str, open_pos: int, header_start: int):
    """Whole-line range of the item whose block opens at `open_pos`, with its
    doc comments and attributes."""
    # the item's first code character (past the comments above it)
    first_code = header_start
    for j, c in _tokens(text[header_start:open_pos]):
        if c.strip():
            first_code = header_start + j
            break
    start = item_start(text, first_code)
    e = item_end(text, first_code)
    s = text.rfind("\n", 0, start) + 1
    nl = text.find("\n", e)
    en = len(text) if nl < 0 else nl + 1
    return s, en


def process(root: pathlib.Path, rel: str, errors, dry: bool):
    """errors: list of (offset, code, message)."""
    p = root / rel
    text = p.read_text(encoding="utf-8")
    bl = blocks(text)
    ranges = []
    import_offsets = []
    notes = []
    gated = set()
    if GATED.exists():
        gated = set(GATED.read_text().split())
    gone = set()
    if GONE.exists():
        gone = set(GONE.read_text().split())
    gated -= gone
    loop_deleted = set()
    if LOOP_DELETED.exists():
        loop_deleted = set(LOOP_DELETED.read_text().split())
    gated -= loop_deleted
    gate_offsets = []  # items that reference a gated one: gated in their turn
    note_split = []    # use statements split into a plain and a test-only half
    new_gated = set()  # the names gated in this pass
    cut_ranges = []  # (start, end) of initialisers and arms naming what is gone
    for off, code, msg in errors:
        if code in ("E0560", "E0559"):
            # a struct literal (E0560) or a struct variant (E0559) still
            # initialises a field that is gone: the
            # `field: value,` entry goes, to the comma that closes it
            a = text.rfind("\n", 0, off) + 1
            if text[a:off].strip() != "":
                notes.append(f"  BY HAND (an initialiser mid-line) {rel}:{text.count(chr(10), 0, off) + 1}: {text[a:text.find(chr(10), a)].strip()[:70]}")
                continue
            if True:
                depth, i = 0, off
                while i < len(text):
                    ch = text[i]
                    if ch == "/" and text.startswith("//", i):
                        i = text.find("\n", i)
                        continue
                    if ch in "([{":
                        depth += 1
                    elif ch in ")]}":
                        if depth == 0:
                            break
                        depth -= 1
                    elif ch == "," and depth == 0:
                        cut_ranges.append((a, text.find("\n", i) + 1))
                        break
                    i += 1
            continue
        if code == "E0599" and "no variant" in msg:
            # a match arm names a variant that is gone: the arm goes.  The
            # error sits on the variant's name, mid-line; an arm is known by
            # its arrow on that line, and a construction (no arrow) falls
            # through to the orphan handling below
            a = text.rfind("\n", 0, off) + 1
            arrow = text.find("=>", off)
            if 0 <= arrow < text.find("\n", off) + 2:
                if True:
                    j = arrow + 2
                    while j < len(text) and text[j] in " \t\n":
                        j += 1
                    if j < len(text) and text[j] == "{":
                        d, k = 1, j + 1
                        while k < len(text) and d:
                            d += text[k] in "([{"
                            d -= text[k] in ")]}"
                            k += 1
                        e_ = k + (1 if k < len(text) and text[k] == "," else 0)
                    else:
                        d, k = 0, j
                        while k < len(text):
                            ch = text[k]
                            if ch in "([{":
                                d += 1
                            elif ch in ")]}" and d == 0:
                                break
                            elif ch in ")]}":
                                d -= 1
                            elif ch == "," and d == 0:
                                k += 1
                                break
                            k += 1
                        e_ = k
                    cut_ranges.append((a, text.find("\n", e_) + 1 if text.find("\n", e_) >= 0 else len(text)))
            continue
        mname = re.search(r"`([A-Za-z_][A-Za-z0-9_:]*)`", msg)
        name = mname.group(1).split("::")[-1] if mname else ""
        if name in gated:
            # the item exists, behind `#[cfg(test)]`: what names it is test-only too
            gate_offsets.append(off)
            continue
        if code in IMPORT_CODES:
            import_offsets.append(off)
            continue
        if code not in ITEM_CODES:
            continue
        if usefix.find_statement(text, off):
            # a path that failed to resolve inside a `use` tree
            import_offsets.append(off)
            continue
        if code == "E0599" and "no variant" in msg:
            notes.append(f"  by hand {rel}:{text.count(chr(10), 0, off) + 1}: {msg[:90]}")
            continue
        inner = [b for b in bl if b[0] < off < b[1]]
        C = max(inner, key=lambda b: b[0]) if inner else None
        after = [b for b in bl if b[0] > off and b[2] <= off and (C is None or b[2] > C[0])]
        B = min(after, key=lambda b: b[0]) if after else None
        target = None
        if B is not None and B[3] in ("fn", "impl", "trait", "mod"):
            target = B
        elif C is not None:
            chain = [b for b in inner if b[3] == "fn"]
            if chain:
                target = max(chain, key=lambda b: b[0])
        if target is None:
            notes.append(f"  no enclosing item {rel}:{text.count(chr(10), 0, off) + 1} {code}: {msg[:80]}")
            continue
        s, e = item_range(text, target[0], target[2])
        head = text[s:text.find("\n", s)].strip()[:90]
        if ("#[test]" in text[s:target[0]] or "#[cfg(test)]" in text[s:target[0]]) and name not in gone:
            why = "an item the loop deleted by count: the tests reach it, so the count lied" if name in loop_deleted else "what is gone"
            notes.append(f"  BY HAND (a test names {why}) {rel}:{text.count(chr(10), 0, s) + 1}: {head[:60]} <- {msg[:70]}")
            continue
        ranges.append((s, e, head))
    for off in sorted(set(gate_offsets), reverse=True):
        found = usefix.find_statement(text, off)
        if found:
            # a leaf the tests alone reach moves to a statement of its own
            # behind cfg(test); the statement's other leaves stay where they
            # are, or a build without the tests loses them too.  A statement
            # whose every leaf is test-only is gated whole.
            kw, _root_, _end_ = found
            try:
                tree, m, end = usefix.parse(text, kw)
            except (SystemExit, IndexError):
                continue
            leaves = list(tree.leaves())
            leaf = next((l for l in leaves if l.start <= off <= l.end), None)
            at = item_start(text, kw)
            indent = re.match(r"[ \t]*", text[text.rfind("\n", 0, at) + 1:at]).group()
            above = text[text.rfind("\n", 0, at - 1) + 1:at].strip() if at else ""
            if leaf is None or len(leaves) <= 1:
                if above != "#[cfg(test)]" and "#[cfg(test)]" not in text[at:kw]:
                    text = text[:at] + indent + "#[cfg(test)]\n" + text[at:]
                    notes.append(f"  gated use statement {rel}:{text.count(chr(10), 0, at) + 1} (names `{name}`)")
                continue
            keep = usefix.partition(tree, lambda l: l.start != leaf.start)
            move = usefix.partition(tree, lambda l: l.start == leaf.start)
            vis = re.match(r"(?:pub(?:\([^)]*\))?\s+)?", text[kw:]).group(0)
            text = text[:kw] + text[kw:m.end()] + usefix.render(keep) + ";" + text[end + 1:]
            eol = text.find("\n", kw)
            eol = len(text) if eol < 0 else eol + 1
            text = text[:eol] + indent + "#[cfg(test)]\n" + indent + vis + "use " + usefix.render(move) + ";\n" + text[eol:]
            notes.append(f"  split use statement {rel}:{text.count(chr(10), 0, at) + 1}: {usefix.render(move)} behind cfg(test)")
            continue
        bl = blocks(text)
        inner = [b for b in bl if b[0] < off < b[1]]
        after = [b for b in bl if b[0] > off and b[2] <= off and (not inner or b[2] > max(x[0] for x in inner))]
        tgt = min(after, key=lambda b: b[0]) if after else (max(inner, key=lambda b: b[0]) if inner else None)
        if tgt is None or tgt[3] not in ("fn", "impl", "trait", "mod"):
            notes.append(f"  BY HAND (references a gated item) {rel}:{text.count(chr(10), 0, off) + 1} {code}: {msg[:70]}")
            continue
        first_code = tgt[2]
        for j, ch in _tokens(text[tgt[2]:tgt[0]]):
            if ch.strip():
                first_code = tgt[2] + j
                break
        line_start = text.rfind("\n", 0, first_code) + 1
        indent = re.match(r"[ \t]*", text[line_start:first_code]).group()
        # gated already: the attribute is on the line directly above
        above = text[text.rfind("\n", 0, line_start - 1) + 1:line_start].strip() if line_start else ""
        if above == "#[cfg(test)]":
            continue
        if not dry:
            text = text[:line_start] + "#[cfg(test)]\n" + indent + text[line_start:]
            notes.append(f"  gated item {rel}:{text.count(chr(10), 0, line_start) + 1} | {text[line_start:text.find(chr(10), line_start)].strip()[:70]}")
        # what names a gated item is gated, and is itself gated now: its name
        # goes to the registry, or the next item up the chain is taken for
        # the orphan of a deletion and deleted (the tests' caller included)
        mn = re.match(r"\s*(?:pub(?:\([^)]*\))?\s+)?(?:default\s+|const\s+|async\s+|unsafe\s+)*(fn|struct|enum|trait|type)\s+([A-Za-z_][A-Za-z0-9_]*)", text[tgt[2]:tgt[0]])
        if mn:
            new_gated.add(mn.group(2))
    if cut_ranges:
        for a, b in sorted(set(cut_ranges), reverse=True):
            if b > a:
                text = text[:a] + text[b:]
        p.write_text(text, encoding="utf-8")
        print(f"  cut {len(set(cut_ranges))} initialiser/arm entries in {rel}")
        return len(set(cut_ranges)), 0
    if gate_offsets:
        # gating shifts what follows: the deletions of this compile wait for
        # the next one
        for r_ in sorted(set(note_split)):
            print(f"  split use statement {r_} (a leaf is test-only)")
        if new_gated and not dry:
            known = set(GATED.read_text().split()) if GATED.exists() else set()
            GATED.write_text("\n".join(sorted(known | new_gated)) + "\n")
        if not dry:
            p.write_text(text, encoding="utf-8")
        for n in notes:
            print(n)
        print(f"  gated {len(set(gate_offsets))} reference(s) to test-only items in {rel}")
        return 0, 0
    if import_offsets:
        if not dry:
            usefix.process(root, rel, [(o, "drop-unused") for o in import_offsets])
        notes.append(f"  dropped {len(import_offsets)} unresolved import leaf/leaves in {rel}")
    # nested targets (an impl and a method of it) resolve to the outer one
    uniq = {}
    last = None
    for (s, e), head in sorted({(s, e): h for s, e, h in ranges}.items()):
        if last and s >= last[0] and e <= last[1]:
            continue
        uniq[(s, e)] = head
        last = (s, e)
    for s, e in sorted(uniq, reverse=True):
        line1 = text.count("\n", 0, s) + 1
        print(f"  delete {rel}:{line1}-{text.count(chr(10), 0, e)} ({text[s:e].count(chr(10))} lines) | {uniq[(s, e)]}")
        if not dry:
            if e < len(text) and text[e] == "\n" and s >= 2 and text[s - 2:s] == "\n\n":
                e += 1
            text = text[:s] + text[e:]
    if not dry and ranges:
        p.write_text(text, encoding="utf-8")
    for n in notes:
        print(n)
    return len(uniq), len(import_offsets)


def enclosing(root: pathlib.Path, log: pathlib.Path, prefix: str, dry: bool, codes=None) -> None:
    by_file = collections.defaultdict(list)
    with log.open(encoding="utf-8", errors="replace") as f:
        for raw in f:
            try:
                m = json.loads(raw)
            except json.JSONDecodeError:
                continue
            if m.get("reason") != "compiler-message":
                continue
            d = m["message"]
            if d["level"] != "error":
                continue
            code = (d.get("code") or {}).get("code") or ""
            if codes and code not in codes:
                continue
            if code in CUT_CODES:
                for s_ in d["spans"]:
                    if s_["is_primary"] and s_["file_name"].startswith(prefix):
                        text_ = (root / s_["file_name"]).read_text(encoding="utf-8")
                        offs_, pos_ = [], 0
                        for ln in text_.split("\n"):
                            offs_.append(pos_)
                            pos_ += len(ln) + 1
                        by_file[s_["file_name"]].append((offs_[s_["line_start"] - 1] + s_["column_start"] - 1, code, d["message"]))
                continue
            for s in d["spans"]:
                if s["is_primary"] and s["file_name"].startswith(prefix):
                    text = (root / s["file_name"]).read_text(encoding="utf-8")
                    offs, pos = [], 0
                    for ln in text.split("\n"):
                        offs.append(pos)
                        pos += len(ln) + 1
                    by_file[s["file_name"]].append((offs[s["line_start"] - 1] + s["column_start"] - 1, code, d["message"]))
                    break
    total = 0
    for rel, errors in sorted(by_file.items()):
        text = (root / rel).read_text(encoding="utf-8")
        # positions come from the compiled tree: they are valid only if the file is unchanged since
        n, k = process(root, rel, errors, dry)
        total += n
    print(("would delete" if dry else "deleted"), total, "enclosing items")


def empties(root: pathlib.Path, paths) -> None:
    for rel in paths:
        p = root / rel
        if not p.is_file():
            continue
        text = p.read_text(encoding="utf-8")
        try:
            head = subprocess.run(["git", "-C", str(root), "show", f"HEAD:{rel}"], capture_output=True, text=True, check=True).stdout
        except subprocess.CalledProcessError:
            head = ""
        head_headers = set()
        for op, cl, hs, kind in blocks(head):
            if kind == "impl" and code_only(head[op + 1:cl]).strip():
                head_headers.add(re.sub(r"\s+", " ", code_only(head[hs:op]).strip()))
        changed = False
        while True:
            bl = [b for b in blocks(text) if b[3] == "impl"]
            removed = False
            for op, cl, hs, kind in reversed(bl):
                body = text[op + 1:cl]
                if body.strip():
                    continue
                header = re.sub(r"\s+", " ", code_only(text[hs:op]).strip())
                if header not in head_headers:
                    continue
                s, e = item_range(text, op, hs)
                if e < len(text) and text[e] == "\n" and s >= 2 and text[s - 2:s] == "\n\n":
                    e += 1
                text = text[:s] + text[e:]
                changed = removed = True
                break
            if not removed:
                break
        if changed:
            p.write_text(text, encoding="utf-8")
            print(f"  removed emptied impl block(s) in {rel}")


def main() -> None:
    cmd = sys.argv[1]
    root = pathlib.Path(sys.argv[2])
    dry = "--dry" in sys.argv
    if cmd == "enclosing":
        codes = None
        if "--codes" in sys.argv:
            codes = set(sys.argv[sys.argv.index("--codes") + 1].split(","))
        enclosing(root, pathlib.Path(sys.argv[3]), sys.argv[4], dry, codes)
    else:
        empties(root, sys.argv[3:])


if __name__ == "__main__":
    main()
TOOL_8_END
chmod +x "$out/fix.py"

cat > "$out/post.py" <<'TOOL_9_END'
#!/usr/bin/env python3
"""Post-loop passes for one crate (session-local, issue #129).

  post.py ghosts CRATE   names of items this branch deleted that a file of the
                         crate still names (a use behind a `cfg` the all-features
                         build does not compile would show here)
  post.py hollow CRATE   files the sweep left small, test files without a test,
                         and module files without an item
"""
from __future__ import annotations

import pathlib
import re
import subprocess
import sys

ROOT = pathlib.Path("/media/data/proj/nixie-wt-129")
DEF = re.compile(r"^-\s*(?:pub(?:\([^)]*\))?\s+)?(?:async\s+|unsafe\s+|const\s+)*(fn|struct|enum|trait|type|const|static)\s+([A-Za-z_][A-Za-z0-9_]*)")
CODE = re.compile(r"^\s*//[/!]|^\s*\*")  # a comment line


def removed_defs(crate: str) -> dict[str, str]:
    diff = subprocess.run(["git", "-C", str(ROOT), "diff", "HEAD", "--unified=0", "--", crate], capture_output=True, text=True).stdout
    out = {}
    cur = None
    for line in diff.splitlines():
        if line.startswith("+++ b/"):
            cur = line[6:]
        m = DEF.match(line)
        if m and cur:
            out.setdefault(m.group(2), f"{m.group(1)} (was in {cur})")
    return out


def ghosts(crate: str) -> None:
    gone = {n: w for n, w in removed_defs(crate).items() if len(n) >= 8}
    hits = 0
    for p in sorted((ROOT / crate).rglob("*.rs")):
        if "target" in p.parts or "/src/" not in str(p):
            continue
        for n, line in enumerate(p.read_text(encoding="utf-8", errors="replace").splitlines(), 1):
            if CODE.match(line):
                continue
            for name in set(re.findall(r"[A-Za-z_][A-Za-z0-9_]*", line)):
                if name in gone:
                    hits += 1
                    print(f"{p.relative_to(ROOT)}:{n}: still names `{name}` {gone[name]} | {line.strip()[:90]}")
    print(f"{len(gone)} deleted definitions checked, {hits} remaining mentions")


def hollow(crate: str, small: int = 40) -> None:
    num = subprocess.run(["git", "-C", str(ROOT), "diff", "HEAD", "--numstat", "--", crate], capture_output=True, text=True).stdout
    print("-- files that shrank hard:")
    rows = []
    for line in num.splitlines():
        a, d, path = line.split("\t")
        p = ROOT / path
        if not path.endswith(".rs") or not p.exists():
            continue
        cur = len(p.read_text(encoding="utf-8", errors="replace").splitlines())
        old = cur - int(a.replace("-", "0")) + int(d.replace("-", "0"))
        if old and (cur <= small or int(d.replace("-", "0")) / old >= 0.7):
            rows.append((cur, old, path))
    for cur, old, path in sorted(rows):
        print(f"   {cur:5} lines now, were {old:5}  {path}")
    print("-- test files without a test:")
    tracked = subprocess.run(["git", "-C", str(ROOT), "ls-files", "--", crate], capture_output=True, text=True).stdout.split()
    for path in tracked:
        p = ROOT / path
        if not p.exists() or not path.endswith(".rs"):
            continue
        if ("tests.rs" in path or "/tests/" in path) and p.name != "main.rs":
            if "#[test]" not in p.read_text(encoding="utf-8", errors="replace"):
                print(f"   {path}")
    print("-- module files without an item:")
    for path in tracked:
        p = ROOT / path
        if not p.exists() or not path.endswith(".rs") or "/src/" not in path or "tests" in p.name:
            continue
        code = [l for l in p.read_text(encoding="utf-8", errors="replace").splitlines() if l.strip() and not CODE.match(l)]
        if code and not any(re.match(r"^\s*(pub(\([^)]*\))?\s+)?(async\s+|unsafe\s+|const\s+|static\s+)*(fn|struct|enum|trait|type|const|static|impl|mod|macro_rules!)\b", l) for l in code):
            print(f"   {path}: {code[:3]}")




DECL = re.compile(r"^(?:pub(?:\([^)]*\))?\s+)?(?:async\s+|unsafe\s+|const\s+|static\s+)*(?:fn|struct|enum|trait|type|const|static|impl|union|macro_rules!)\b")
GATE = re.compile(r"#\[cfg\((?:test|any\(test[,)]|all\(test[,)])")


def test_only(crate: str) -> None:
    """Files of the crate's `src` whose every production item sits behind a
    `cfg(test)` gate: modules no build without the tests reaches."""
    tracked = subprocess.run(["git", "-C", str(ROOT), "ls-files", "--", crate, "/src"], capture_output=True, text=True).stdout.split() if False else [
        str(p.relative_to(ROOT)) for p in (ROOT / crate / "src").rglob("*.rs")
    ]
    for rel in sorted(tracked):
        p = ROOT / rel
        if "tests" in p.name or "/tests/" in rel or not p.exists():
            continue
        lines = p.read_text(encoding="utf-8", errors="replace").splitlines()
        live = gated = 0
        for i, line in enumerate(lines):
            if not DECL.match(line):
                continue
            # top-level-ish: indentation at most one level
            if line.startswith(" ") and not line.startswith("    ") and False:
                continue
            prev = next((lines[j].strip() for j in range(i - 1, -1, -1) if lines[j].strip() and not lines[j].strip().startswith("//")), "")
            inner = [b for b in _blocks("\n".join(lines)) if b[0] < sum(len(x) + 1 for x in lines[:i]) < b[1]]
            top = not inner
            if not top:
                continue
            if GATE.search(prev):
                gated += 1
            elif line.lstrip().startswith("#["):
                continue
            else:
                live += 1
        if gated and not live:
            print(f"   test-only: {rel}  ({gated} gated items)")


def remainder(paths) -> None:
    """The ungated top-level items of each file: what a sweep left live."""
    sys.path.insert(0, "/tmp/nixie-129")
    import fix
    for path in paths:
        p = pathlib.Path(path).resolve()
        text = p.read_text(encoding="utf-8", errors="replace")
        lines = text.split("\n")
        DECL2 = re.compile(r"^(?:pub(?:\([^)]*\))?\s+)?(?:async\s+|unsafe\s+|const\s+|static\s+)*(fn|struct|enum|trait|type|const|static|impl|union|macro_rules!)\s*([A-Za-z_][A-Za-z0-9_]*)?")
        bl = fix.blocks(text)
        offs, off = [], 0
        for l in lines:
            offs.append(off)
            off += len(l) + 1
        out = []
        gated = 0
        for i, line in enumerate(lines):
            if not DECL.match(line):
                continue
            pos = offs[i]
            prev = next((lines[j].strip() for j in range(i - 1, -1, -1) if lines[j].strip() and not lines[j].strip().startswith("//")), "")
            top = not any(b[0] < pos < b[1] for b in bl)
            if GATE.search(prev):
                gated += top
                continue
            if line.lstrip().startswith("#[") or not top:
                continue
            m = DECL2.match(line)
            out.append((m.group(1), m.group(2)))
        print(f"{str(p.relative_to(ROOT)):52} gated={gated:<3} live: " + ", ".join(f"{k} {n or ''}" for k, n in out)[:300])


def drop_module(crate: str, mods: list[str]) -> None:
    """Delete a module nothing in production reaches, with its tests (ADR
    0023 #1): the file, its directory, the `mod` line, and the re-export
    leaves that name it.  Every other mention is reported for follow-up."""
    sys.path.insert(0, "/tmp/nixie-129")
    import usefix
    from narrow import item_start
    for rel in mods:
        p = (ROOT / rel).resolve()
        modname = p.stem
        parent = p.parent
        # 0. what the module defined is gone by hand: the repair pass must
        #    not mistake a gated name for a living one, and a test of the
        #    module goes with it
        gone = pathlib.Path("/tmp/nixie-129/gone-names.txt")
        if p.with_suffix(".rs").exists():
            src_ = p.with_suffix(".rs").read_text(encoding="utf-8", errors="replace")
            new_names = set(re.findall(r"\b(?:fn|struct|enum|trait|type|const|static)\s+([A-Za-z_][A-Za-z0-9_]*)", src_))
            known = set(gone.read_text().split()) if gone.exists() else set()
            gone.write_text("\n".join(sorted(known | new_names | {modname})) + "\n")
        # 1. the files
        if p.with_suffix(".rs").exists():
            p.with_suffix(".rs").unlink()
        if p.is_dir():
            for q in sorted(p.rglob("*"), reverse=True):
                q.unlink() if q.is_file() else q.rmdir()
            p.rmdir()
        # 2. the `mod` line in the parent's file (mod.rs, or foo.rs beside foo/)
        for cand in (parent / "mod.rs", parent.parent / (parent.name + ".rs"), ROOT / crate / "src" / "lib.rs"):
            if not cand.exists():
                continue
            text = cand.read_text(encoding="utf-8")
            m = re.search(r"(?m)^[ \t]*(?:pub(?:\([^)]*\))?\s+)?mod\s+" + re.escape(modname) + r"\s*;[^\n]*\n", text)
            if not m:
                continue
            kw = m.start() + len(re.match(r"[ \t]*", m.group()).group())
            a = item_start(text, kw)
            e = m.end()
            text = text[:a] + text[e:]
            # 3. re-export leaves naming this module
            for _ in range(200):
              mm = None
              for cand_m in re.finditer(r"(?m)^[ \t]*(?:pub(?:\([^)]*\))?\s+)?use\s", text):
                pass
              # find the last use statement that names this module
              for m_ in re.finditer(r"(?m)^[ \t]*(?:pub(?:\([^)]*\))?\s+)?use\s", text):
                kw_ = m_.start() + len(re.match(r"[ \t]*", m_.group()).group())
                try:
                    t_, _m2, _e = usefix.parse(text, kw_)
                except (SystemExit, IndexError):
                    continue
                if any(l.prefix and l.prefix[-1] == modname for l in t_.leaves()):
                    mm = m_
              if mm is None:
                  break
              if True:
                kw2 = mm.start() + len(re.match(r"[ \t]*", mm.group()).group())
                try:
                    tree, m2, end = usefix.parse(text, kw2)
                except (SystemExit, IndexError):
                    continue
                leaves = list(tree.leaves())
                def of_this_module(l):
                    segs = [x for x in l.prefix if x not in ("self", "crate", "super")]
                    return bool(segs) and segs[-1] == modname or (not segs and False)
                keep = [l for l in leaves if not of_this_module(l)]
                if len(keep) == len(leaves) or not leaves:
                    continue
                if not keep:
                    a2 = item_start(text, kw2)
                    e2 = text.find("\n", end)
                    e2 = len(text) if e2 < 0 else e2 + 1
                    text = text[:a2] + text[e2:]
                else:
                    vis = text[kw2:m2.start(3) - 0]
                    new = usefix.partition(tree, lambda l: l in keep)
                    e2 = text.find("\n", end)
                    text = text[:kw2] + text[kw2:m2.end()] + usefix.render(new) + ";" + ("\n" + text[e2:] if e2 >= 0 else "")
            cand.write_text(text, encoding="utf-8")
            print(f"dropped module {rel}: file, tests, `mod` line and re-exports")
    # 4. other mentions
    names = [pathlib.Path(m).stem for m in mods]
    for base in (ROOT / crate, ROOT / "spec", ROOT / "agent" / "memory" / "guides", ROOT / "README.md", ROOT / "nixie"):
        paths = [base] if base.is_file() else [q for q in base.rglob("*") if q.suffix in (".rs", ".md", ".toml")]
        for q in paths:
            if "/src/" in str(q) and q.name.endswith(".rs") and q.exists() and any(q == (ROOT / m).resolve() for m in mods):
                continue
            try:
                t = q.read_text(encoding="utf-8", errors="replace")
            except OSError:
                continue
            for n, line in enumerate(t.splitlines(), 1):
                if any(re.search(r"\b" + re.escape(nm) + r"\b", line) for nm in names) and not q.exists() is False:
                    if q.exists() and any(str(q).startswith(str((ROOT / m).resolve().with_suffix(''))) for m in mods):
                        continue
                    print(f"   mention: {q.relative_to(ROOT)}:{n}: {line.strip()[:100]}")


def _blocks(text: str):
    sys.path.insert(0, "/tmp/nixie-129")
    import fix
    return fix.blocks(text)

if __name__ == "__main__":
    if sys.argv[1] == "drop-module":
        drop_module(sys.argv[2], sys.argv[3:])
    elif sys.argv[1] == "remainder":
        remainder(sys.argv[2:])
    else:
        {"ghosts": ghosts, "hollow": hollow, "test-only": test_only}[sys.argv[1]](sys.argv[2])
TOOL_9_END
chmod +x "$out/post.py"

cat > "$out/librebuild.py" <<'TOOL_10_END'
#!/usr/bin/env python3
"""librebuild.py – nixie-proof's lib.rs for the #129 sweep: `main`'s file, minus the
lines of the modules the sweep deleted, with the re-exports of the modules the
sweep narrowed as the loop left them, and the spec-named modules' as on `main`."""
import pathlib, re, subprocess, sys

crate = sys.argv[1]
base = sys.argv[2]
swept_path = pathlib.Path(sys.argv[3])
drop_mods = set(sys.argv[4].split(','))
keep_swept = set(sys.argv[5].split(',')) if len(sys.argv) > 5 else set()
fix = {}
for x in sys.argv[6].split(';') if len(sys.argv) > 6 and sys.argv[6] else []:
    m_, rest = x.split(':', 1)
    a_, b_ = rest.split('=')
    fix.setdefault(m_, []).append((a_, b_))

main = subprocess.run(['git', 'show', f'{base}:{crate}/src/lib.rs'], capture_output=True, text=True, check=True).stdout
swept = swept_path.read_text()
used = {}
lines = main.split('\n')
swept_stmts = {}
for m in re.finditer(r'(?m)^((?:#\[[^\n]*\]\n)?)(?:pub(?:\([^)]*\))? use (\w+)::.*?;)', swept, re.S):
    swept_stmts.setdefault(m.group(2), []).append(m.group(1) + m.group(0)[len(m.group(1)):])
out, i = [], 0


def pop_attr_above():
    # an attribute (not a doc comment) belonged to the statement just dropped
    if out and re.match(r'\s*#\[(?!doc|cfg\(any\(test|cfg\(test)', out[-1]):
        out.pop()


while i < len(lines):
    l = lines[i]
    m = re.match(r'\s*(?:pub(?:\([^)]*\))?\s+)?mod (\w+);', l)
    if m and m.group(1) in drop_mods:
        pop_attr_above()
        if out and out[-1].startswith('//') and not out[-1].startswith('///'):
            out.pop()
        i += 1
        continue
    m = re.match(r'\s*(?:pub(?:\([^)]*\))?\s+)?use (\w+)::', l)
    if m:
        mod = m.group(1)
        j = i
        while not lines[j].rstrip().endswith(';'):
            j += 1
        stmt = '\n'.join(lines[i:j + 1])
        if mod in drop_mods:
            pop_attr_above()
            i = j + 1
            continue
        if mod in keep_swept:
            have = swept_stmts.get(mod, [])
            if not have:
                print('no re-export left for', mod)
                pop_attr_above()
                i = j + 1
                continue
            k = used.get(mod, 0)
            stmt = have[min(k, len(have) - 1)]
            used[mod] = k + 1
        for a_, b_ in fix.get(mod, []):
            assert a_ in stmt, (a_, stmt)
            stmt = stmt.replace(a_, b_)
        out.append(stmt)
        i = j + 1
        continue
    out.append(l)
    i += 1
pathlib.Path(crate, 'src', 'lib.rs').write_text('\n'.join(out))
print('lib.rs rebuilt:', len(lines), '->', len(out), 'lines')
TOOL_10_END
chmod +x "$out/librebuild.py"

cat > "$out/restore.py" <<'TOOL_11_END'
#!/usr/bin/env python3
"""restore.py FILE KIND NAME [BEFORE] – put one item back as it is on HEAD: a
variant of an enum (`variant`, found by the enum's name in KIND's place:
`restore.py f enum Enum Variant Before`), or a method of an impl/trait block
(`restore.py f fn check_lemma TraitName`).  The item's text is taken from
HEAD and inserted before the item that followed it there (`Before`), or at
the end of the block."""
import pathlib, re, subprocess, sys

f, what = sys.argv[1], sys.argv[2]
head = subprocess.run(['git', 'show', f'HEAD:{f}'], capture_output=True, text=True, check=True).stdout
cur_p = pathlib.Path(f); cur = cur_p.read_text()


def block(text, header_re):
    m = re.search(header_re, text)
    assert m, header_re
    op = text.index('{', m.end() - 1) if text[m.end() - 1] == '{' else text.index('{', m.start())
    depth, k = 0, op
    while k < len(text):
        if text[k] == '{': depth += 1
        elif text[k] == '}':
            depth -= 1
            if depth == 0: break
        k += 1
    return m.start(), op, k


def item_span(block_text, name, kind):
    """Span of the item `name` inside a block's body: from its attributes/doc
    comments to the comma (variant) or the closing brace (fn)."""
    body = block_text
    pat = re.compile(r'(?m)^(\s*)' + (r'(?:#\[[^\n]*\]\s*\n\s*)*' ) + r'(?:pub(?:\([^)]*\))?\s+)?(?:default\s+)?(?:const\s+)?(?:async\s+)?(?:unsafe\s+)?fn\s+' + re.escape(name) + r'\b' if kind == 'fn' else r'(?m)^(\s*)' + re.escape(name) + r'\s*(?:[(\{]|,)')
    ms = list(pat.finditer(body))
    assert len(ms) == 1, (name, len(ms))
    m = ms[0]
    a = m.start()
    # back over doc comments and attributes
    lines_before = body[:a].split('\n')
    while len(lines_before) > 1 and re.match(r'\s*(///|#\[|//)', lines_before[-2]):
        a -= len(lines_before[-2]) + 1
        lines_before.pop()
    if kind == 'fn':
        op = body.index('{', m.end())
        depth, k = 0, op
        while k < len(body):
            if body[k] == '{': depth += 1
            elif body[k] == '}':
                depth -= 1
                if depth == 0: break
            k += 1
        return a, k + 1
    # a variant: to its comma at depth 0, or the end of a `{..}` body
    k = m.end() - 1
    depth = 0
    while k < len(body):
        ch = body[k]
        if ch in '({': depth += 1
        elif ch in ')}': depth -= 1
        elif ch == ',' and depth == 0:
            break
        k += 1
    return a, k + 1


if what == 'enum':
    enum, variant, before = sys.argv[3], sys.argv[4], (sys.argv[5] if len(sys.argv) > 5 else None)
    hs, _, he = block(head, r'(?m)^\s*(?:pub(?:\([^)]*\))?\s+)?enum\s+' + re.escape(enum) + r'\b[^{]*\{')
    a, b = item_span(head[hs:he], variant, 'variant')
    text = head[hs + a:hs + b]
    if not text.rstrip().endswith(','):
        text = text.rstrip() + ','
    cs, cop, ce = block(cur, r'(?m)^\s*(?:pub(?:\([^)]*\))?\s+)?enum\s+' + re.escape(enum) + r'\b[^{]*\{')
    if before:
        m = re.search(r'(?m)^(\s*)' + re.escape(before) + r'\s*(?:[(\{]|,)', cur[cop:ce])
        assert m, before
        indent = m.group(1)
        at = cop + m.start()
        cur = cur[:at] + text.rstrip() + '\n' + indent.rstrip() + '\n' + cur[at:] if False else cur[:at] + text.rstrip('\n') + '\n' + cur[at:]
    else:
        cur = cur[:ce] + text.rstrip() + '\n' + cur[ce:]
else:
    name, owner, before = sys.argv[3], sys.argv[4], (sys.argv[5] if len(sys.argv) > 5 else None)
    hs, _, he = block(head, r'(?m)^\s*(?:pub(?:\([^)]*\))?\s+)?(?:unsafe\s+)?(?:auto\s+)?(?:impl|trait)\b[^{;]*\b' + re.escape(owner) + r'\b[^{;]*\{')
    a, b = item_span(head[hs:he], name, 'fn')
    text = head[hs + a:hs + b]
    cs, cop, ce = block(cur, r'(?m)^\s*(?:pub(?:\([^)]*\))?\s+)?(?:unsafe\s+)?(?:auto\s+)?(?:impl|trait)\b[^{;]*\b' + re.escape(owner) + r'\b[^{;]*\{')
    if before:
        m = re.search(r'(?m)^(\s*)' + r'(?:#\[[^\n]*\]\s*\n\s*)*' + r'(?:pub(?:\([^)]*\))?\s+)?(?:default\s+)?fn\s+' + re.escape(before) + r'\b', cur[cop:ce])
        assert m, before
        at = cop + m.start()
        cur = cur[:at] + text.rstrip('\n') + '\n\n' + cur[at:]
    else:
        at = cur.rfind('\n', cop, ce)
        cur = cur[:at] + '\n\n' + text.rstrip('\n') + '\n' + cur[at:]
cur_p.write_text(cur)
print('restored', what, sys.argv[3], 'in', f, '|', len(text.splitlines()), 'lines')
TOOL_11_END
chmod +x "$out/restore.py"

cat > "$out/prune.py" <<'TOOL_12_END'
#!/usr/bin/env python3
"""prune.py CRATE KEEP.json – delete the public items the harness unit alone
condemns (nothing in the crate reaches them, no unit test either), compile by
compile: positions from the current diagnostics, what the next compile reports
next.  A name in KEEP.json (spec-named as code, used by the crate's own
integration tests, benches or examples, or by another crate) is left alone.

Each round: dead.py list -> apply -> fix.py empties -> one compile."""
import json, pathlib, re, subprocess, sys

T = pathlib.Path("/tmp/nixie-129")
sys.path.insert(0, "/tmp/nixie-129")
import dead  # noqa: E402
crate = sys.argv[1]
keep = set(json.load(open(sys.argv[2])))
W = pathlib.Path("/media/data/proj/nixie-wt-129")


def run(*a, **k):
    return subprocess.run(a, capture_output=True, text=True, cwd=W, **k)


last = None
for rnd in range(1, 40):
    r = run("bash", str(T / "chk.sh"), crate)
    lst = run("python3", str(T / "dead.py"), "list", str(T / f"{crate}.jsonl"), f"{crate}/src", str(T / f"{crate}.test.jsonl"))
    u = json.load(open(T / "unreached-list.json"))
    entries, kept = [], []
    for f, l, c, msg in sorted(u):
        names = [re.sub(r"<.*$", "", n.split("::")[-1]) for n in re.findall(r"`([^`]+)`", msg)]
        # a keep entry is a name, or `file.rs::name` for a name that is in
        # use somewhere else and dead here
        base = f.split('/')[-1]
        if any(n in keep or (base + '::' + n) in keep for n in names):
            kept.append((f.split("/")[-1], l, msg[:60]))
            continue
        kind = dead.classify(msg)
        entries.append([f, l, c, kind if kind in ("item", "field", "variant") else "item"])
    left = lst.stderr.strip().splitlines()[-1][:110] if lst.stderr else ""
    dl = json.load(open(T / "dead-list.json"))
    if dl:
        json.dump(dl, open(T / "prune-dead.json", "w"))
        d = run("python3", str(T / "dead.py"), "apply", ".", str(T / "prune-dead.json"))
        print("   dead even with the tests:", d.stdout.strip()[-60:])
        run("python3", str(T / "fix.py"), "empties", ".", *sorted({e[0] for e in dl if (W / e[0]).exists()}))
        continue
    print(f"[{rnd}] {r.stdout.splitlines()[0][:50]} | to prune: {len(entries)} | kept: {len(kept)} | {left}")
    if not entries:
        break
    sig = json.dumps(sorted(map(tuple, entries)))
    if sig == last:
        print("NO PROGRESS: the same entries again; stopping")
        break
    last = sig
    json.dump(entries, open(T / "prune-entries.json", "w"))
    a = run("python3", str(T / "dead.py"), "apply", ".", str(T / "prune-entries.json"))
    print("   apply:", a.stdout.strip()[-80:], a.stderr.strip()[-120:])
    changed = sorted({e[0] for e in entries if (W / e[0]).exists()})
    if changed:
        run("python3", str(T / "fix.py"), "empties", ".", *changed)
print("kept (spec-named or in use by tests/other crates):", sorted({k[0] + ':' + str(k[1]) for k in kept})[:40])
TOOL_12_END
chmod +x "$out/prune.py"

cat > "$out/fieldgate.py" <<'TOOL_13_END'
#!/usr/bin/env python3
"""fieldgate.py CRATE FIELD... – a field read by the tests alone goes behind cfg(test):
the definition, and every initialiser entry or assignment a build without the
tests compiles.  The compiler names the sites (E0560, E0609); each is patched
and the crate compiled again, until none is left.  ADR 0008: deleted or gated,
never allowed."""
import json, pathlib, re, subprocess, sys

sys.path.insert(0, "/tmp/nixie-129")
import dead  # noqa: E402

crate = sys.argv[1]
fields = set(sys.argv[2:])
W = pathlib.Path("/media/data/proj/nixie-wt-129")
T = pathlib.Path("/tmp/nixie-129")
manual = json.load(open(T / "manual-list.json"))
# bottom-up per file: each insertion shifts what follows it
seen = set()
sites = []
for tag, msg, f, l, c in manual:
    names = re.findall(r"`([^`]+)`", msg)
    for n in names:
        if n in fields and (f, n) not in seen and f.startswith(crate):
            seen.add((f, n))
            text = (W / f).read_text()
            offs = dead.line_offsets(text)
            at = text.rfind("\n", 0, offs[l - 1] + c - 1) + 1
            above = text[text.rfind("\n", 0, at - 1) + 1:at].strip() if at else ""
            sites.append((f, l, c, n, above))
by_file = {}
for f, l, c, n, above in sites:
    by_file.setdefault(f, []).append((l, c, n, above))
for f, items in by_file.items():
    text = (W / f).read_text()
    for l, c, n, above in sorted(set(items), reverse=True):
        offs = dead.line_offsets(text)
        at = text.rfind("\n", 0, offs[l - 1] + c - 1) + 1
        above_now = text[text.rfind("\n", 0, at - 1) + 1:at].strip() if at else ""
        if above_now == "#[cfg(test)]":
            continue
        indent = re.match(r"[ \t]*", text[at:offs[l - 1] + c - 1]).group(0)
        text = text[:at] + indent + "#[cfg(test)]\n" + text[at:]
        print(f"gated the definition of `{n}` at {f}:{l}")
    (W / f).write_text(text)
print("fields gated at the definition:", len(seen), "of", sorted(fields))
if {n for _, n in seen} != fields:
    print("NOT in the manual list:", sorted(fields - {n for _, n in seen}))
    sys.exit(3)

for i in range(20):
    r = subprocess.run(["bash", str(T / "chk.sh"), crate], capture_output=True, text=True)
    patched = []
    for raw in (T / f"{crate}.jsonl").open():
        try:
            m = json.loads(raw)
        except json.JSONDecodeError:
            continue
        if m.get("reason") != "compiler-message":
            continue
        d = m["message"]
        if d["level"] != "error":
            continue
        code = (d.get("code") or {}).get("code")
        mm = re.search(r"no field named `([A-Za-z_][A-Za-z0-9_]*)`|no field `([A-Za-z_][A-Za-z0-9_]*)`", d["message"])
        if not mm or (mm.group(1) or mm.group(2)) not in fields:
            continue
        name = mm.group(1) or mm.group(2)
        for s in d["spans"]:
            if not s["is_primary"] or not s["file_name"].startswith(crate):
                continue
            p = W / s["file_name"]
            text = p.read_text()
            offs = dead.line_offsets(text)
            ls = text.rfind("\n", 0, offs[s["line_start"] - 1] + s["column_start"] - 1) + 1
            le = text.find("\n", ls)
            line = text[ls:le]
            stripped = line.strip()
            if "#[cfg(test)]" in line:
                continue
            if re.match(name + r"\s*:[^=]", stripped) or stripped == name + "," or (code == "E0609" and "=" in stripped and "==" not in stripped):
                indent = re.match(r"[ \t]*", line).group(0)
                text = text[:ls] + indent + "#[cfg(test)] " + stripped + text[le:]
                p.write_text(text)
                patched.append(f"{s['file_name']}:{s['line_start']}")
    if not patched:
        print(f"compile {i + 1}: no site left; {r.stdout.splitlines()[0][:60] if r.stdout else ''}")
        break
    print(f"compile {i + 1}: gated {len(patched)} site(s): {', '.join(p.replace(crate + '/src/', '') for p in patched)}")
print(json.dumps(json.load(open(T / "manual-list.json")))[:300])
TOOL_13_END
chmod +x "$out/fieldgate.py"

cat > "$out/docfix.py" <<'TOOL_14_END'
#!/usr/bin/env python3
"""docfix.py delink ROOT LOG.jsonl – a public doc that links (``[`X`]``) to an
item that is now crate-private loses the link, not the words."""
import collections, json, pathlib, sys
root = pathlib.Path(sys.argv[2]); by = collections.defaultdict(list)
with open(sys.argv[3], encoding="utf-8", errors="replace") as f:
    for raw in f:
        try: m = json.loads(raw)
        except json.JSONDecodeError: continue
        if m.get("reason") != "compiler-message": continue
        d = m["message"]
        if (d.get("code") or {}).get("code") != "rustdoc::private_intra_doc_links": continue
        for s in d["spans"]:
            if s["is_primary"]: by[s["file_name"]].append((s["line_start"], s["column_start"]))
n = 0
for rel, poss in by.items():
    p = root / rel; lines = p.read_text(encoding="utf-8").split("\n")
    for line, col in sorted(set(poss), reverse=True):
        t = lines[line - 1]; c0 = col - 1
        a = t.rfind("[`", 0, c0 + 1); b = t.find("`]", c0)
        if a < 0 or b < 0: print("  by hand", rel, line, t.strip()[:80]); continue
        lines[line - 1] = t[:a] + t[a + 1:b + 1] + t[b + 2:]; n += 1
    p.write_text("\n".join(lines))
print("de-linked", n, "doc links")
TOOL_14_END
chmod +x "$out/docfix.py"

cat > "$out/verify.sh" <<'TOOL_15_END'
#!/usr/bin/env bash
# verify.sh CRATE – the per-crate bar: fmt, check (no diagnostic), clippy -D warnings,
# rustdoc -D warnings, doctests; then the hollow / test-only scans.
set -uo pipefail
c="$1"; T=/tmp/nixie-129
cd /media/data/proj/nixie-wt-129
cargo fmt -p "$c" 2>&1 | tail -1
s=$($T/chk.sh "$c" | head -1 | cut -c1-60); n=$(python3 $T/narrow.py diag $T/$c.jsonl --crate "$c" | grep -c '^==')
echo "check:        $s | diagnostics: $n"
CARGO_INCREMENTAL=0 cargo clippy -p "$c" --all-features --all-targets --message-format=json -- -D warnings --force-warn clippy::expect_used --force-warn clippy::panic 2>/dev/null > $T/$c-clippy.jsonl; rc=$?
k=$(python3 $T/narrow.py diag $T/$c-clippy.jsonl --crate "$c" | grep '^==' | grep -v 'clippy::panic\|clippy::expect_used' | cut -c7- | tr '\n' ' ')
echo "clippy:       exit=$rc | non-noise: ${k:-none}"
CARGO_INCREMENTAL=0 cargo doc -p "$c" --no-deps --all-features --message-format=json 2>/dev/null > $T/$c-doc.jsonl; rc=$?
echo "rustdoc:      exit=$rc | $(python3 $T/narrow.py diag $T/$c-doc.jsonl --crate "$c" | grep -c '^==') diagnostic kinds"
echo "doctests:     $(CARGO_INCREMENTAL=0 cargo test --doc -p "$c" --all-features 2>&1 | grep 'test result' | tail -1)"
echo "hollow:";    python3 $T/post.py hollow "$c" | cut -c1-130
exit 0
TOOL_15_END
chmod +x "$out/verify.sh"

cat > "$out/test_tools.py" <<'TOOL_16_END'
import sys; sys.path.insert(0, '/tmp/nixie-129')
import narrow, fix, dead, usefix

T = '''//! Module doc.
use a::b;

// ======== Section one ========

/// Doc for a.
// A plain note.
#[allow(
    clippy::x,
    reason = "brackets [here]"
)]
pub(crate) fn a() {}

/// Doc two.
#[inline]
fn b() {}

pub const X: [T; 2] = [
    T { a: 1 },
];
/// After a multi-line item.
impl Foo {
    fn m(&self) {}
}

// ======== Header two ========
impl Default for Bar {
    /// default doc
    fn default() -> Self { Self {} }
}

#[cfg(test)]
mod tests {
    use super::{A, B};
    #[test]
    fn t1() {
        let x = A::new();
    }
    fn helper() {}
}
'''
def show(label, s):
    print(f"{label}: {s!r}")

# A. item_start / item_end
for name in ('pub(crate) fn a() {}', 'fn b() {}', 'impl Foo {', '/// After a multi-line item.\nimpl Foo'):
    kw = T.index(name) if not name.startswith('///') else T.index('impl Foo')
    if name.startswith('///'): kw = T.index('impl Foo')
    s = narrow.item_start(T, kw); e = narrow.item_end(T, kw)
    show(name, T[s:e])
kw = T.index('pub const X'); s = narrow.item_start(T, kw); e = narrow.item_end(T, kw); show('const', T[s:e])
# C. blocks
bl = fix.blocks(T)
print([(k, T[hs:op].strip()[:30].replace('\n', ' ')) for op, cl, hs, k in bl if k != 'other'])
# D. item_range for impl Default for Bar preceded by a section header
for op, cl, hs, k in bl:
    if k == 'impl':
        s, e = fix.item_range(T, op, hs)
        show('impl ' + T[hs:op].strip()[:20].replace('\n', ' '), T[s:e])
    if k == 'fn' and 'fn t1' in T[hs:op]:
        s, e = fix.item_range(T, op, hs); show('test t1', T[s:e])
    if k == 'fn' and 'fn default' in T[hs:op]:
        s, e = fix.item_range(T, op, hs); show('default', T[s:e])
# E. dead.element_range for a field and a variant
S = '''struct S {
    /// doc of x
    pub x: u8,
    y: Vec<u8>,
}

enum E {
    /// A.
    A(u8),
    B { q: u8 } ,
    C = 3,
    D,
}
'''
for kw in ('x: u8', 'y: Vec<u8>', 'B { q: u8 }', 'C = 3', 'A(u8)'):
    off = S.index(kw)
    line = S.count('\n', 0, off) + 1
    col = off - (S.rfind('\n', 0, off) + 1) + 1
    if kw.startswith('///'):
        off = S.index('A(u8)'); line = S.count('\n', 0, off) + 1; col = off - (S.rfind('\n', 0, off) + 1) + 1
    offs = dead.line_offsets(S)
    print(kw, '->', dead.element_range(S, offs, line, col, 'field' if kw in ('x: u8', 'y: Vec<u8>') else 'variant'))
TOOL_16_END
chmod +x "$out/test_tools.py"

cat > "$out/produse.py" <<'TOOL_17_END'
#!/usr/bin/env python3
"""produse.py CRATE – which items of each module the crate's production text names.

For every file of CRATE/src: split the text into test regions (an item carrying
`#[cfg(test)]`, a `#[cfg(test)] mod x { .. }` block, an item whose cfg mentions
`test` as a whole word) and the rest (production text).  An item is
"named elsewhere" when another file's production text names it: that is the
only way into a module, whose siblings import through the root re-exports.
A module none of whose items is named elsewhere is reached by nothing in
production, whatever the ratchet says.

Writes /tmp/nixie-129/produse-<crate>.json and prints a line per file.
"""
import json, pathlib, re, sys

ROOT = pathlib.Path(sys.argv[2] if len(sys.argv) > 2 else ".").resolve()
crate = sys.argv[1]
sys.path.insert(0, "/tmp/nixie-129")
import fix  # noqa: E402

IDENT = re.compile(r"[A-Za-z_][A-Za-z0-9_]*")
TEST_CFG = re.compile(r"#\[\s*cfg\(([^)]*)\)\s*\]")
ITEM = re.compile(
    r"^\s*(?:#\[[^\]]*\]\s*)*(?:pub(?:\([^)]*\))?\s+)?(?:default\s+|const\s+|async\s+|unsafe\s+)*"
    r"(fn|struct|enum|trait|type|const|static|mod|union)\s+([A-Za-z_][A-Za-z0-9_]*)", re.M
)
STR = re.compile(r'"(?:\\.|[^"\\])*"')


def blank(text):
    """Comments and string/char literals replaced by spaces, offsets kept (one pass)."""
    out = list(text)
    i, n = 0, len(text)

    def w(a, b):
        for k in range(a, min(b, n)):
            if out[k] != "\n":
                out[k] = " "

    while i < n:
        c = text[i]
        if text.startswith("//", i):
            j = text.find("\n", i)
            j = n if j == -1 else j
            w(i, j); i = j
        elif text.startswith("/*", i):
            j = text.find("*/", i + 2)
            j = n if j == -1 else j + 2
            w(i, j); i = j
        elif c == '"':
            m = re.match(r'b?"(?:\\.|[^"\\])*"', text[i:])
            if not m:  # a quote that opens nothing: step over it
                i += 1
                continue
            j = i + m.end()
            w(i + 1, j - 1); i = j
        elif c == "r" and re.match(r'r#*"', text[i:]) and (i == 0 or not (text[i - 1].isalnum() or text[i - 1] == "_")):
            m = re.match(r'r(#*)"', text[i:])
            close = '"' + m.group(1)
            j = text.find(close, i + m.end())
            j = n if j == -1 else j + len(close)
            w(i + m.end(), j - len(close) if j != n else j); i = j
        elif c == "'" and re.match(r"'(?:\\.|[^'\\\n])'", text[i:]):
            m = re.match(r"'(?:\\.|[^'\\\n])'", text[i:])
            w(i + 1, i + m.end() - 1); i += m.end()
        else:
            i += 1
    return "".join(out)


def distinctive(name):
    """A name another file cannot own by coincidence: long, or compound."""
    return len(name) >= 9 or "_" in name or re.search(r"[a-z][A-Z]", name) is not None or name[0].isupper() and len(name) >= 6


def word(name):
    return re.compile(r"(?<![A-Za-z_0-9])" + re.escape(name) + r"(?![A-Za-z_0-9])")


def test_regions(text, blocks):
    """Spans [s, e) of the text that a build without the tests does not compile."""
    spans = []
    for m in TEST_CFG.finditer(text):
        if not re.search(r"\btest\b", m.group(1)):
            continue
        k = m.end()
        blocks_after = [b for b in blocks if b[0] >= k and b[0] - k < 200 and text[k:b[0]].lstrip().startswith(("mod ", "{"))]
        if blocks_after:
            spans.append((m.start(), blocks_after[0][1] + 1))
            continue
        semi = text.find(";", k)
        brace = text.find("{", k)
        if brace != -1 and (semi == -1 or brace < semi) and brace - k < 400:
            inner = [b for b in blocks if b[0] == brace]
            if inner:
                spans.append((m.start(), inner[0][1] + 1))
                continue
        if semi != -1 and semi - k < 2000:
            spans.append((m.start(), semi + 1))
    return spans


def main():
    files = sorted(p for p in (ROOT / crate / "src").rglob("*.rs"))
    # a file declared by a `#[cfg(test)] mod x;` is test-only as a whole
    test_only = set()
    for p in files:
        text0 = blank(p.read_text(encoding="utf-8", errors="replace"))
        for m in re.finditer(r"((?:#\[\s*cfg\(([^)]*)\)\s*\]\s*)*)\bmod\s+([A-Za-z_][A-Za-z0-9_]*)\s*;", text0):
            if not re.search(r"\btest\b", m.group(1) or ""):
                continue
            d = p.parent if p.name == "mod.rs" else p.parent / p.stem
            for q in (d / (m.group(3) + ".rs"), d / m.group(3) / "mod.rs"):
                if q.exists():
                    test_only.add(str(q.relative_to(ROOT / crate / "src")))
            dd = d / m.group(3)
            if dd.is_dir():
                test_only.update(str(q.relative_to(ROOT / crate / "src")) for q in dd.rglob("*.rs"))
    prod_ids, prod_text, defs, test_lines = {}, {}, {}, {}
    for p in files:
        raw = p.read_text(encoding="utf-8", errors="replace")
        text = blank(raw)
        rel = str(p.relative_to(ROOT / crate / "src"))
        blocks = fix.blocks(text)
        spans = test_regions(text, blocks)
        if rel in test_only:
            spans = [(0, len(text))]
        mask = bytearray(len(text))
        for s, e in spans:
            mask[s:e] = b"\1" * (e - s)
        prod = "".join(ch if not mask[i] else " " for i, ch in enumerate(text))
        prod_text[rel] = prod
        # a `use` statement names an item without reaching it from here: the
        # root's re-exports are not uses, and an import is judged at its use site
        nouse = re.sub(r"^\s*(?:pub(?:\([^)]*\))?\s+)?use\s[^;]*;", " ", prod, flags=re.M)
        prod_ids[rel] = set(IDENT.findall(nouse))
        defs[rel] = [(m.group(1), m.group(2), text.count("\n", 0, m.start()) + 1, any(s <= m.start() < e for s, e in spans))
                     for m in ITEM.finditer(text)]
    global STATE
    STATE = (prod_ids, prod_text, defs, test_only)
    out = {}
    for rel in sorted(defs):
        if rel == "lib.rs":
            continue
        elsewhere, internal, gated = [], [], []
        for kind, name, line, in_test in defs[rel]:
            if name in ("tests", "new", "default", "fmt", "from", "into") or not distinctive(name):
                continue
            if any(name in ids for r, ids in prod_ids.items() if r != rel):
                elsewhere.append((kind, name, line))
            elif len(word(name).findall(prod_text[rel])) >= 2:
                internal.append((kind, name, line))
            else:
                gated.append((kind, name, line, in_test))
        out[rel] = {"elsewhere": elsewhere, "internal": internal, "rest": gated}
        print(f"{rel:40} named elsewhere {len(elsewhere):3}  internal {len(internal):3}  rest {len(gated):3} | " + ", ".join(n for _, n, _ in elsewhere)[:160])
    json.dump(out, open(f"/tmp/nixie-129/produse-{crate}.json", "w"), indent=1)


if __name__ == "__main__":
    main()
TOOL_17_END
chmod +x "$out/produse.py"

echo "wrote 18 tools to $out"
