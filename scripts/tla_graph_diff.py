#!/usr/bin/env python3
"""Compare two state graphs in TLC's `-dump dot,actionlabels` format, as a
reader that holds a machine to a model reads them.

`nixie-tla check --engine=explicit --dump=FILE` writes the graph TLC writes
(`agent/memory/guides/tla-state-graph-dump.md`), and this holds the one to
the other, configuration by configuration: dump the model with TLC and with
nixie-tla, and run this on the two files.

    tlc -dump dot,actionlabels tlc.dot -config M.cfg M.tla
    nixie-tla check --engine=explicit --config=M.cfg --dump=nixie.dot M.tla
    scripts/tla_graph_diff.py tlc.dot nixie.dot

What is compared is what a reader sees: a state by its variables (the order
of variables and of set members is nothing, a sequence's and a record's
fields are something), a step by its two states and the name TLC wrote on
it, a step from a state to itself dropped, a step written twice kept once –
TLC writes one line per successor generated, and `\\E keyed \\in BOOLEAN,
r \\in S : P(r)` generates each successor of `P` twice. The number of
duplicate lines each file writes is reported, not compared: the states
generated are the engine's statistic, the steps a reader keeps are the graph.
Node identifiers are keys (TLC's are fingerprints, nixie's are the search's
numbers), and the ranks, the header and the close are not read.

Streaming, for graphs of millions of steps: states are canonical strings,
interned across both files so the edges compare, and the edges go to disk,
sorted (`sort -u`) and diffed (`comm`). Kernel of mitos – 1,166,912 states,
9,386,918 lines of steps, 1.6 GB a file – compares in about seven minutes.

Exit 0 when the graphs are the same, 1 when they differ, with the counts of
what only one of them has.
"""

import os
import re
import subprocess
import sys
import tempfile

NAME = re.compile(r"[A-Za-z0-9_]+")
NUM = re.compile(r"-?[0-9]+")


def parse(label):
    """A state's canonical string: `name=value` pairs sorted, values in one
    syntax (sets sorted, records by field, `a..b` as its members)."""
    text = label.replace("\\n", "\n").replace('\\"', '"').replace("\\\\", "\\")
    pos = 0
    n = len(text)

    def ws():
        nonlocal pos
        while pos < n and text[pos].isspace():
            pos += 1

    def value():
        nonlocal pos
        ws()
        c = text[pos]
        if text.startswith("<<", pos):
            pos += 2
            items = []
            while True:
                ws()
                if text.startswith(">>", pos):
                    pos += 2
                    return "<<" + ", ".join(items) + ">>"
                items.append(value())
                ws()
                if text.startswith(">>", pos):
                    pos += 2
                    return "<<" + ", ".join(items) + ">>"
                expect(",")
        if c == "{":
            pos += 1
            items = set()
            while True:
                ws()
                if text[pos] == "}":
                    pos += 1
                    return "{" + ", ".join(sorted(items)) + "}"
                items.add(value())
                ws()
                if text[pos] == "}":
                    pos += 1
                    return "{" + ", ".join(sorted(items)) + "}"
                expect(",")
        if c == "[":
            pos += 1
            fields = []
            while True:
                ws()
                key = name()
                ws()
                assert text.startswith("|->", pos), at()
                pos += 3
                fields.append(key + "|" + value())
                ws()
                if text[pos] == "]":
                    pos += 1
                    return "[" + ", ".join(sorted(fields)) + "]"
                expect(",")
        if c == '"':
            end = text.index('"', pos + 1)
            s = text[pos + 1 : end]
            pos = end + 1
            return '"' + s + '"'
        if c == "(":
            # A function whose domain is not all strings: `(k :> v @@ …)`.
            pos += 1
            pairs = []
            while True:
                key = value()
                expect(":>")
                pairs.append(key + "|" + value())
                ws()
                if text[pos] == ")":
                    pos += 1
                    return "(" + ", ".join(sorted(pairs)) + ")"
                expect("@@")
        m = NUM.match(text, pos)
        if not m:
            # A model value, by its bare name.
            return name()
        first = int(m.group(0))
        pos = m.end()
        if text.startswith("..", pos):
            pos += 2
            m2 = NUM.match(text, pos)
            last = int(m2.group(0))
            pos = m2.end()
            return "{" + ", ".join(str(i) for i in range(first, last + 1)) + "}"
        return str(first)

    def name():
        nonlocal pos
        ws()
        m = NAME.match(text, pos)
        assert m, at()
        pos = m.end()
        return m.group(0)

    def expect(token):
        nonlocal pos
        ws()
        assert text[pos : pos + len(token)] == token, at()
        pos += len(token)

    def at():
        return f"at {text[pos : pos + 40]!r} in {label[:60]!r}"

    pairs = []
    while True:
        ws()
        if pos >= n:
            break
        if text.startswith("/\\", pos):
            pos += 2
        ws()
        var = name()
        expect("=")
        pairs.append(var + "=" + value())
    return ";".join(sorted(pairs))


def read(path, intern, work, tag):
    """The nodes of `path` interned into `intern`, and its steps written to
    `work/<tag>` as `from<tab>name<tab>to` in the interned numbers."""
    ids = {}
    lines = duplicates = 0
    with open(path) as f, tempfile.NamedTemporaryFile(
        "w", delete=False, dir=work, prefix=f"raw-{tag}-"
    ) as raw:
        for line in f:
            i = line.find(' [label="')
            if i < 0:
                continue
            head = line[:i]
            rest = line[i + len(' [label="') :]
            j = rest.rfind('"')
            if " -> " in head:
                raw.write(f"{head}\t{rest[: rest.index('"')]}\n")
            else:
                c = parse(rest[:j])
                ids[head] = intern.setdefault(c, len(intern))
        raw_name = raw.name
    seen = set()
    with open(raw_name) as raw, open(os.path.join(work, tag), "w") as out:
        for line in raw:
            head, nm = line.rstrip("\n").split("\t")
            a, b = head.split(" -> ")
            ia, ib = ids[a], ids[b]
            if ia == ib:
                continue
            lines += 1
            if (ia, nm, ib) in seen:
                duplicates += 1
                continue
            seen.add((ia, nm, ib))
            out.write(f"{ia}\t{nm}\t{ib}\n")
    os.remove(raw_name)
    return len(ids), lines, duplicates


def main():
    if len(sys.argv) != 3:
        sys.exit(__doc__)
    a, b = sys.argv[1], sys.argv[2]
    intern = {}
    work = tempfile.mkdtemp(prefix="tla-graph-diff-")
    try:
        na, la, da = read(a, intern, work, "a")
        nb, lb, db = read(b, intern, work, "b")
        for tag in ("a", "b"):
            subprocess.run(["sort", "-u", "-S", "2G", "-o", tag, tag], cwd=work, check=True)
        with open(os.path.join(work, "a")) as f:
            sa = sum(1 for _ in f)
        with open(os.path.join(work, "b")) as f:
            sb = sum(1 for _ in f)
        only_a = (
            subprocess.run(
                ["comm", "-23", "a", "b"], cwd=work, capture_output=True, text=True
            ).stdout.count("\n")
        )
        only_b = (
            subprocess.run(
                ["comm", "-13", "a", "b"], cwd=work, capture_output=True, text=True
            ).stdout.count("\n")
        )
        print(f"{a}: {na} states, {la} steps kept, {da} duplicate lines not kept")
        print(f"{b}: {nb} states, {lb} steps kept, {db} duplicate lines not kept")
        print(f"states distinct over both: {len(intern)}")
        print(f"steps only in the first: {only_a}, only in the second: {only_b}")
        same = na == nb == len(intern) and sa == sb and only_a == 0 and only_b == 0
        print("SAME" if same else "DIFF")
        sys.exit(0 if same else 1)
    finally:
        for name in os.listdir(work):
            os.remove(os.path.join(work, name))
        os.rmdir(work)


main()
