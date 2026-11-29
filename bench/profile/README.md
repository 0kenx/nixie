# `bench/profile` – profiling benchmarks

The workspace crate `bench-profile`: criterion benchmarks of the hot paths
(`benches/profile_benchmarks.rs`) built with the `profiling` counters of the
library crates compiled in, so a profile names the solver's own categories.
`cargo bench -p bench-profile`. The two Python helpers prepare QF_BV
instances for a profile: `ablate_operator.py` replaces an operator's nodes
with free variables, `lift1_bool_layer.py` lifts the width-1 Boolean layer
to `Bool`. No external corpus; a benchmark's numbers are for the machine
that produced them.

The benchmarking rules are in [`agent/memory/guides/benchmarking.md`](../../agent/memory/guides/benchmarking.md).
