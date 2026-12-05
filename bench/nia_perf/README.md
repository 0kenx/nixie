# NIA – integer product systems against z3 (issue #100)

`gen_products.py SEED` is a seeded random QF_NIA system of product
equations – signed and zero edges, self-products, parallel edges, cycles
of random parity, disconnected components – with linear bounds, one
linear equation and an occasional product inequality, each constraint
beside a Python predicate over the assignment.  `run_diff.py NIXIE [seeds]`
runs Nixie and z3 on every system under a timeout, compares the verdicts
(`unknown` never counts) and validates every reported `sat` model against
those predicates.  The divisor split's measurement and verdict are in
`agent/memory/studies/2026-12-05-issue-100-divisor-split.md`.

```sh
python3 run_diff.py ../../precompile/<commit>/nixie 4000
```

The benchmarking rules are in
[`agent/memory/guides/benchmarking.md`](../../agent/memory/guides/benchmarking.md).
