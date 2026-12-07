"""Summarize bench/maxsat/run.sh output.

usage: python3 -I bench/maxsat/summarize.py results.tsv [CAND_ARM BASE_ARM]

Per arm: optimal / sat-without-proof / unsat / unknown counts. Then the
candidate against z3 (cost mismatches are listed: an `optimal` cost that
differs from a z3 optimum is a soundness failure), and the paired
instruction geomean over the instances both arms proved optimal.
"""
import collections, math, sys

rows = collections.defaultdict(dict)
for line in open(sys.argv[1]):
    arm, inst, verdict, cost, ins, wall = line.rstrip("\n").split("\t")
    rows[arm][inst] = (verdict, cost, int(ins or 0), float(wall))
cand, base = (sys.argv[2], sys.argv[3]) if len(sys.argv) > 3 else ("cand", "base")

for arm in sorted(rows):
    c = collections.Counter(v for v, *_ in rows[arm].values())
    print(f"{arm:6} n={len(rows[arm]):4} " + " ".join(f"{k}={c[k]}" for k in sorted(c)))

z3 = rows.get("z3", {})
for arm in (cand, base):
    if arm not in rows or not z3:
        continue
    bad = []
    for inst, (v, cost, *_) in rows[arm].items():
        zv, zc, *_ = z3.get(inst, ("unknown", "", 0, 0))
        if v == "optimal" and zv == "sat" and zc and cost != zc:
            # z3 prints a proven optimum only when it finished (sat + value).
            bad.append((inst, cost, zc))
        if v == "unsat" and zv == "sat" or v in ("optimal", "sat") and zv == "unsat":
            bad.append((inst, v, zv))
    print(f"{arm} vs z3: {len(bad)} disagreements" + "".join(f"\n  {b}" for b in bad))

if cand in rows and base in rows:
    both = [i for i in rows[cand] if rows[cand][i][0] == "optimal" and rows[base].get(i, ("",))[0] == "optimal"]
    if both:
        r = [rows[cand][i][2] / max(rows[base][i][2], 1) for i in both]
        g = math.exp(sum(math.log(x) for x in r) / len(r))
        print(f"paired instructions {cand}/{base} over {len(both)} instances both optimal: geomean {g:.4f}")
    only_c = sum(1 for i in rows[cand] if rows[cand][i][0] == "optimal" and rows[base].get(i, ("",))[0] != "optimal")
    only_b = sum(1 for i in rows[base] if rows[base][i][0] == "optimal" and rows[cand].get(i, ("",))[0] != "optimal")
    print(f"optimal only under {cand}: {only_c}; only under {base}: {only_b}")
