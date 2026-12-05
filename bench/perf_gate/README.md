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

Two more lists carry their files with them, under `bv_division_cells/`:
`bv_division_cells_1.txt` and `bv_division_cells_2.txt` (53 and 48 cells)
drive the BV division circuit, which none of the standing cells reaches –
run them with `SMT_CORPUS=bench/perf_gate/bv_division_cells` and the list as
the third argument of `smt_probe_ab.sh` (they were written for #131's
division refactor and are how a change there is A/B'd).

The benchmarking rules are in [`agent/memory/guides/benchmarking.md`](../../agent/memory/guides/benchmarking.md).
