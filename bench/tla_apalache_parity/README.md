# `bench/tla_apalache_parity` – TLA+ verdict parity against Apalache

`run_parity.sh` compares `nixie-tla`'s verdicts with the pinned Apalache
oracle on the `check`/`simulate` cells of Apalache's CLI integration suite,
extracted into `corpus.json`. The method, the honest comparator and the
cells are in [`METHODOLOGY.md`](METHODOLOGY.md). Needs the Apalache
distribution and the sibling checkouts of
`agent/memory/guides/corpora.md`.

The benchmarking rules are in [`agent/memory/guides/benchmarking.md`](../../agent/memory/guides/benchmarking.md).
