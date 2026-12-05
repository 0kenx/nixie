# LIA – the private strict chain (issue #101)

`gen_chain.py` writes the reproducer of issue #101 (`chain_*.smt2`: a
strict chain `x0 < x1 < … < xn` whose interior variables occur in nothing
else, with the endpoint constraints of #73) and its projected form
(`proj_*.smt2`: the same endpoints and the one row `x0 + n <= xn`).  The
ratio of the two is the ceiling a chain projection could reach; the
measurement, the corpora's incidence of the shape and the verdict are in
`agent/memory/studies/2026-12-05-issue-101-private-chains.md`.

```sh
python3 gen_chain.py                      # 250, 500, 1000 edges; sat and unsat
for f in *.smt2; do taskset -c 3 perf stat -x, -e cpu_core/instructions/u nixie "$f"; done
```

The files are generated, not tracked.  The benchmarking rules are in
[`agent/memory/guides/benchmarking.md`](../../agent/memory/guides/benchmarking.md).
