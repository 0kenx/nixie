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

## Seeds: the paired probes under ten trajectories

`paired_instructions.sh` and `smt_probe_ab.sh` take `SEEDS=n` (default 0).
After the default pass they run the cells once more per seed, both arms under
the same `NIXIE_SAT_SEED=sd × 7919` – the seeds `env_ab.sh` and
`run_gate.sh`'s `GATE_SEEDS` use – and `seed_summary.awk` reports the ratio
as a distribution: the geomean per pass with its min, median and max, and per
cell the geomean, its extreme passes and the spread between them, widest
first. The default trajectory is one trajectory, and a cost measured on it
alone is a point ([`spec/system/measurement.md`](../../spec/system/measurement.md)
§4.1); the pairing is by seed as well as by cell (§4.2). The variable is
removed for the default pass, so a `NIXIE_SAT_SEED` in the shell seeds no
pass twice. Verdicts and counters are checked on every pass; a mismatching
cell is not a pair, and a cell a pass leaves without a verdict is listed,
not dropped. The child's stdin is closed: a cell list is read on the loop's
stdin, and a solver that read stdin would eat it. And the summary names an
arm whose counters never moved under the seeds: such an arm does not read the
row (a binary from before 2026-12-23 does not), or no cell here draws from it,
and every seeded pass is then a fixed point against a draw. The same binary in
both arms is the floor and is not mentioned.

The summary's unit checks (a synthetic table, every number computed by hand):
`python3 -m unittest discover -s bench/perf_gate -p 'test_*.py'`.

Measured 2026-12-24, `SEEDS=10`, the SMT probe on both standing sets (28
cells, 60 s cap), about 30 min per run at load 40–50:

- **The floor** – `main`'s binary against itself: per-pass geomean 0.9999 to
  1.0003 over 308 pairs; the widest per-cell spread 1.005, on the shortest
  runs. A ratio outside ±0.05% per cell is the change's. The CNF twin under
  `SEEDS=2` with one binary: 1.0000 on every pass, 23 pairs.
- **An arm that does not read the seed** – #261's two binaries against each
  other: both predate the row, every pass equals the default, and the summary
  says `NEITHER ARM'S COUNTERS MOVED UNDER ANY SEED`; `main` against the
  pre-#261 binary: `THE BASELINE'S COUNTERS DID NOT MOVE UNDER ANY SEED`.
- **#261, paired** – `main` against `main` with #261's merge reverted, the
  same seed in both arms, `EXPECT_TRAJECTORY_SHIFT=1`: cheaper on every pass
  (0.9495 to 0.9946 over the corpus, median 0.9807). On the three cells the
  change touches, 0.948 / 0.740 / 0.716 over the ten seeds, against seedless
  figures of 1.103 / 0.817 / 0.954 and an unpaired record of 1.046 / 0.782 /
  0.739: the default trajectory is the change's worst of the eleven, and
  "dearer on seven seeds" on `c7idw_s` was the baseline's default trajectory
  being cheap, not the change. Study:
  `agent/memory/studies/2026-12-24-the-paired-probes-under-ten-seeds.md`.

Two more lists carry their files with them, under `bv_division_cells/`:
`bv_division_cells_1.txt` and `bv_division_cells_2.txt` (53 and 48 cells)
drive the BV division circuit, which none of the standing cells reaches –
run them with `SMT_CORPUS=bench/perf_gate/bv_division_cells` and the list as
the third argument of `smt_probe_ab.sh` (they were written for #131's
division refactor and are how a change there is A/B'd).

The benchmarking rules are in [`agent/memory/guides/benchmarking.md`](../../agent/memory/guides/benchmarking.md).
