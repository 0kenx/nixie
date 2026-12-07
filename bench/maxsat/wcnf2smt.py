"""A WCNF instance as SMT-LIB `assert-soft` constraints, for z3's optimizer.

usage: python3 -I bench/maxsat/wcnf2smt.py FILE.wcnf > FILE.smt2; z3 FILE.smt2

z3's own WCNF reader gives costs that are no sum of the instance's weights
on instances with weights of 13 digits and more (MSE 2021 `simNo_*`: 69 334 921 707
where the optimum is 18 693 549 643 883); its SMT-LIB optimizer reads them as
integers. A disagreement in `summarize.py` is settled through this encoding.
Reads both WCNF dialects (`p wcnf … top` and `h`).
"""
import sys

top = None
nv = 0
hard, soft = [], []
for line in open(sys.argv[1]):
    t = line.split()
    if not t or t[0].startswith("c"):
        continue
    if t[0] == "p":
        nv, top = int(t[2]), int(t[4])
        continue
    lits = [int(x) for x in t[1:] if x != "0"]
    nv = max([nv] + [abs(v) for v in lits])
    if t[0] == "h" or (top is not None and int(t[0]) >= top):
        hard.append(lits)
    else:
        soft.append((int(t[0]), lits))


def clause(lits):
    xs = [f"x{v}" if v > 0 else f"(not x{-v})" for v in lits]
    return "false" if not xs else xs[0] if len(xs) == 1 else "(or " + " ".join(xs) + ")"


out = sys.stdout
for i in range(1, nv + 1):
    out.write(f"(declare-const x{i} Bool)\n")
for lits in hard:
    out.write(f"(assert {clause(lits)})\n")
for w, lits in soft:
    out.write(f"(assert-soft {clause(lits)} :weight {w})\n")
out.write("(check-sat)\n(get-objectives)\n")
