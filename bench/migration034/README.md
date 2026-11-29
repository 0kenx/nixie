# `bench/migration034` – the upstream 0.34 migration benchmark

The stratified, path-hash-selected sample and its registered measurements for
the migration off upstream's 0.34 release: `prepare.py` freezes the sample,
`run.py` runs the pinned snapshot once per content-addressed cell,
`audit.py` validates the saved identities and witnesses without rerunning a
solver, `summarize.py` and `compare_cost.py` report with timeouts and
disagreements kept visible, `diagnose.py` measures registered diagnostic
indices. The manifests and results beside the scripts are the records; the
`.patch` files under `candidates/` name historical paths. Reads the
external `smt-lib/` corpus (`agent/memory/guides/corpora.md`).

The benchmarking rules are in [`agent/memory/guides/benchmarking.md`](../../agent/memory/guides/benchmarking.md).
