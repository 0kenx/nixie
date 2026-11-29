# `bench/z3_parity` – the Z3 differential suite

The standing check of the whole solver against the reference solver: the
workspace crate `nixie-z3-parity` runs the pinned benchmark cells with both
solvers under the honest comparator (`unknown` is never a match), per logic
and with a MaxSAT family through the shipped path, and writes the standing
table; `run_parity.sh` is `just parity`. The method, the cells and the
reading of the table are in [`METHODOLOGY.md`](METHODOLOGY.md); the rule it
implements is `spec/system/verification.md` §6. Needs `z3` 4.15.4 on
`PATH`; the cells are tracked under `benchmarks/`.

The benchmarking rules are in [`agent/memory/guides/benchmarking.md`](../../agent/memory/guides/benchmarking.md).
