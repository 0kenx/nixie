# `bench/perf_gate` – the perf landing gate

`run_gate.sh` compares a candidate `nixie` binary with the baseline pinned
in `BASELINE` (a precompiled binary under `precompile/<commit>/`, see
`agent/memory/guides/precompile-cache.md`) on the in-repo `corpus/` and, when
the external corpora are present, the cells of `external.d/*.list`, at
deterministic solver counters; a verdict mismatch, a lost sample or a
conflicts geomean above the band fails (`spec/system/measurement.md` §2).
Beside it: `env_ab.sh` (an A/B of two environments under one binary, the
shape every `NIXIE_*` study arm needs), `paired_instructions.sh` and
`smt_probe_ab.sh` (paired instruction-count corpora for CNF and SMT), with
their cell lists. Needs the external `satcomp2024/` and `satcomp2025/`
corpora for the external cells only.

The benchmarking rules are in [`agent/memory/guides/benchmarking.md`](../../agent/memory/guides/benchmarking.md).
