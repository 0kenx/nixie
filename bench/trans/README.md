# `bench/trans` – transcendental theory (QF_NRT) against Z3

`run_bench.sh [nixie-binary]` runs the transcendental differential over
`corpus/` with the honest comparator of `bench/z3_parity/METHODOLOGY.md`
(`unknown` never counts; a Z3 parse error is recorded as such). Wall time
is informational; the metric of record is the instruction count, recorded
under `precompile/<commit>/benchmark/trans/`. Needs `z3`; no external
corpus.

The benchmarking rules are in [`agent/memory/guides/benchmarking.md`](../../agent/memory/guides/benchmarking.md).
