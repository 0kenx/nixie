# `bench/graph_differential` – graph constraints against MonoSAT

A differential campaign of Nixie's integrated graph constraints (reachability,
acyclicity over fixed vertex universes) against the MonoSAT reference
implementation on random GNF instances: `gen_instance.py` generates,
`run_differential.sh` runs both and compares verdicts (they must agree on
every decided instance; `unknown` is never a match), `run_instructions.sh`
is the deterministic instruction-count runner pinned to one core. Needs a
MonoSAT build; no external corpus.

The benchmarking rules are in [`agent/memory/guides/benchmarking.md`](../../agent/memory/guides/benchmarking.md).
