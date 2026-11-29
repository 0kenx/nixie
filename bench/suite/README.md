# `bench/suite` – the result store and the analysis probes

`scripts/benchstore.py` is the canonical per-machine result store every
Python harness records into (`precompile/<sha>/benchmark/runs/<suite>/`,
gitignored; a measurement is identified by its join key, see
`agent/memory/guides/benchmarking.md` §9). The other scripts analyse saved
runs and never execute a solver: `clause_traffic_probe.py` and
`region_traffic_probe.py` read the SAT crate's `clause-traffic` and
`bcp-regions` censuses, `elimination_product_analyze.py`,
`relation_factor_probe.py` and `residual_family_analyze.py` classify
instances by the elimination product and the residual family; each has a
`test_*.py`. No external corpus; the inputs are records under
`precompile/`.

The benchmarking rules are in [`agent/memory/guides/benchmarking.md`](../../agent/memory/guides/benchmarking.md).
