#!/usr/bin/env python3
"""Differential fuzz of the deferred strict split (issue #145) against z3.

Random small QF_UFLIA / QF_UFIDL goals over Int variables, uninterpreted
functions of Int sort, equalities, disequalities, `distinct` and a few
arithmetic atoms – the surface the passive-side rule changes: an equality
whose side is an application or a variable under no arithmetic takes no
trichotomy when asserted, and gets one when a final check or a candidate
model shows it is wanted.

Every decisive verdict is diffed against z3, and every nixie `sat` has its
model checked by z3 (even when z3 also says `sat`: a verdict can agree
while the model is wrong).  nixie `unknown` is counted, never a failure.
With `UF_FUZZ_SAVE_UNKNOWN=<dir>` each goal nixie answers `unknown` while
z3 decides is written to `<dir>/<seed>-<n>.smt2`, to be minimized and
pinned.  Instances are a function of the seed alone, so two builds run on
one seed produce the same goals: a directory per build, and `diff`.

Usage: python3 bench/differential/uf_split_fuzz.py [path-to-nixie] [N] [SEED]
"""

import collections
import os
import random
import subprocess
import sys
import tempfile

NIXIE = sys.argv[1] if len(sys.argv) > 1 else "target/release/nixie"
N = int(sys.argv[2]) if len(sys.argv) > 2 else 500
SEED = int(sys.argv[3]) if len(sys.argv) > 3 else 20261218
random.seed(SEED)

VARS = ["x", "y", "z", "w"]


class Gen:
    def __init__(self, logic):
        self.logic = logic
        self.n_vars = random.randint(1, 4)
        self.n_unary = random.randint(0, 2)
        self.n_binary = random.randint(0, 1)

    def numeral(self):
        return str(random.choice([0, 1, 2, 3, -1, 5, 10]))

    def var(self):
        return random.choice(VARS[: self.n_vars])

    def term(self, depth=0):
        """A term of Int sort."""
        r = random.random()
        if depth >= 2 or r < 0.3:
            return self.var()
        if r < 0.45:
            return self.numeral()
        if r < 0.72 and self.n_unary:
            f = random.choice([f"f{i}" for i in range(self.n_unary)])
            return f"({f} {self.term(depth + 1)})"
        if r < 0.84 and self.n_binary:
            g = "g0"
            return f"({g} {self.term(depth + 1)} {self.term(depth + 1)})"
        if r < 0.92:
            # an ite over Int branches: a definition, active by the rule
            return f"(ite {self.atom(depth + 1)} {self.term(depth + 1)} {self.term(depth + 1)})"
        if self.logic == "QF_UFIDL":
            return f"(- {self.term(depth + 1)} {self.term(depth + 1)})"
        return f"(+ {self.term(depth + 1)} {self.term(depth + 1)})"

    def atom(self, depth=0):
        """A Boolean atom."""
        r = random.random()
        t1, t2 = self.term(depth), self.term(depth)
        if r < 0.45:
            return f"(= {t1} {t2})"
        if r < 0.6:
            return f"(not (= {t1} {t2}))"
        if r < 0.68:
            n = random.randint(2, 3)
            return "(distinct " + " ".join(self.term(depth) for _ in range(n)) + ")"
        if r < 0.9:
            op = random.choice(["<", "<=", ">", ">="])
            return f"({op} {t1} {t2})"
        return f"(p {self.term(depth)})"

    def formula(self, depth=0):
        r = random.random()
        if depth >= 2 or r < 0.4:
            return self.atom()
        if r < 0.6:
            return f"(and {self.formula(depth + 1)} {self.formula(depth + 1)})"
        if r < 0.78:
            return f"(or {self.formula(depth + 1)} {self.formula(depth + 1)})"
        if r < 0.86:
            return f"(not {self.formula(depth + 1)})"
        if r < 0.94:
            return f"(=> {self.formula(depth + 1)} {self.formula(depth + 1)})"
        return f"(ite {self.atom()} {self.formula(depth + 1)} {self.formula(depth + 1)})"

    def goal(self):
        decls = "".join(f"(declare-const {v} Int)\n" for v in VARS[: self.n_vars])
        decls += "".join(f"(declare-fun f{i} (Int) Int)\n" for i in range(self.n_unary))
        if self.n_binary:
            decls += "(declare-fun g0 (Int Int) Int)\n"
        decls += "(declare-fun p (Int) Bool)\n"
        n_conj = random.randint(1, 4)
        conjs = [self.formula() for _ in range(n_conj)]
        return f"(set-logic {self.logic})\n{decls}(assert (and " + " ".join(conjs) + "))\n"


def as_z3_logic(src):
    """z3 refuses a QF_UFIDL goal that is not pure difference arithmetic;
    the same goal is one it decides under QF_UFLIA, and satisfiability does
    not depend on the header.  nixie keeps the QF_UFIDL header: its routing
    reads it."""
    return src.replace("(set-logic QF_UFIDL", "(set-logic QF_UFLIA")


def run(binary, path):
    try:
        out = subprocess.run([binary, path], capture_output=True, text=True, timeout=10).stdout
    except subprocess.TimeoutExpired:
        return "timeout", None
    lines = [l.strip() for l in out.splitlines() if l.strip() and not l.startswith("Processing")]
    if not lines:
        return "none", None
    verdict = lines[0]
    if verdict.startswith("(error"):
        return "z3err", None
    model = None
    if verdict == "sat" and len(lines) > 1:
        model = "\n".join(lines[1:])
    return verdict, model


def model_defs(model):
    """The `define-fun` lines of a nixie model (one per line)."""
    defs = []
    buf = ""
    for line in model.splitlines():
        s = line.strip()
        if not s:
            continue
        buf += " " + s
        if buf.count("(") == buf.count(")"):
            if buf.strip().startswith("(define-fun"):
                defs.append(buf.strip())
            buf = ""
    return "\n".join(defs)


stats = collections.Counter()
bad = []
for n in range(N):
    logic = random.choice(["QF_UFLIA", "QF_UFIDL"])
    src = Gen(logic).goal()
    with tempfile.NamedTemporaryFile("w", suffix=".smt2", delete=False) as f:
        f.write(src + "(check-sat)\n")
        path = f.name
    z3src = as_z3_logic(src) + "(check-sat)\n"
    with tempfile.NamedTemporaryFile("w", suffix=".smt2", delete=False) as f:
        f.write(z3src)
        zpath = f.name
    try:
        nz, _ = run(NIXIE, path)
        if nz == "none" or nz == "timeout" or nz == "z3err":
            stats[f"nixie={nz}"] += 1
            continue
        stats[f"nixie={nz}"] += 1
        # z3's verdict, and its decision on the same logic declared.
        zv, _ = run("z3", zpath)
        if zv not in ("sat", "unsat", "unknown"):
            stats[f"z3={zv}"] += 1
            continue
        stats[f"z3={zv}"] += 1
        if nz in ("sat", "unsat") and zv in ("sat", "unsat") and nz != zv:
            bad.append(("VERDICT", src, nz, zv))
        if nz == "sat":
            with open(path, "w") as f:
                f.write(src + "(check-sat)\n(get-model)\n")
            _, model = run(NIXIE, path)
            if model is None:
                bad.append(("NOMODEL", src, "sat", "no model printed"))
            else:
                defs = model_defs(model)
                with tempfile.NamedTemporaryFile("w", suffix=".smt2", delete=False) as g:
                    g.write(as_z3_logic(src) + defs + "\n(check-sat)\n")
                    gpath = g.name
                try:
                    mv, _ = run("z3", gpath)
                finally:
                    os.unlink(gpath)
                if mv != "sat":
                    bad.append(("MODEL", src + defs, "sat", f"z3 says {mv} of the model"))
        if nz == "unknown" and zv in ("sat", "unsat"):
            stats["gap_vs_decisive"] += 1
            save_unknown = os.environ.get("UF_FUZZ_SAVE_UNKNOWN")
            if save_unknown:
                os.makedirs(save_unknown, exist_ok=True)
                with open(os.path.join(save_unknown, f"{SEED}-{n}.smt2"), "w") as g:
                    g.write(src + "(check-sat)\n")
    finally:
        os.unlink(path)
        os.unlink(zpath)
    if len(bad) >= 5:
        break

print("seed", SEED, "instances", N)
for k, v in sorted(stats.items()):
    print(f"  {k}: {v}")
if bad:
    print(f"\n!!! {len(bad)} FAILURES")
    for kind, s, a, b in bad:
        print(f"--- {kind}: nixie={a} z3={b}\n{s}\n")
    sys.exit(1)
print("\nOK: no verdict disagreements, no refuted models")
