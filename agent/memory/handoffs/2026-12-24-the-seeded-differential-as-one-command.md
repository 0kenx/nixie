# Handoff – the seeded differential is one command: `bench_diff.py --seeds 1-10`, eleven arms in twenty minutes, 1,995 decided, none wrong

**Handoff** – 2026-12-24, on `main` @ `d0d17ecb` plus this tree.

## Read this first

1. **`bench_diff.py --seeds 1-10` is the seeded differential, and its exit
   code is the cross-seed check.** The sample once unseeded and once per
   `NIXIE_SAT_SEED`, one directory of the four usual files per arm,
   `seeds.json` beside them; exit 1 on a z3 disagreement in any arm or on a
   cell two arms decided differently. `--jobs N` runs cells concurrently (the
   flag existed and did nothing); eleven arms take about 20 minutes at
   `--jobs 10`, against 3.5 h sequentially. Study:
   [`2026-12-24-the-seeded-differential-as-one-command.md`](../studies/2026-12-24-the-seeded-differential-as-one-command.md).
2. **A harness is tested like a solver: against something whose wrong answer
   is known.** `test_bench_diff.py` runs both paths end to end against a
   script whose verdict is a function of the seed, on a sample in a
   temporary directory – no corpus, no z3. Eleven mutations of the harness
   are each caught. The second of them survived the first sixteen tests: on
   every sample whose cells z3 decides, a split is also a disagreement, so
   "a split fails the run by itself" had no test until a cell with z3
   `unknown` was given one.
3. **A wall-clock cap measures the box as much as the solver.** One pair
   (`bench_8480`, unseeded) timed out where it answers `unsat` in 0.6 s on
   both builds, alone, ten times; its ten seeded arms decided it in under
   1.4 s in both runs. The cells beside it in sample order ran at their
   normal speed, so it was one process that stalled, most likely on the
   read of a 3.3 MB input – an inference from the shape. Before calling a
   flip "the box", look at the neighbours: 51 pairs flipped between the two
   days, and 50 of them were cells that take 3–9 s on every arm.
4. **The premise of a seed holds across a build.** 1,986 (cell, arm) pairs
   decided in both days' runs, on 0.4.6 and 0.4.9, verdicts identical on
   every one.
5. **A fresh worktree has its own `.envrc`**, which direnv blocks until
   `direnv allow .` – and `direnv exec . cargo build` then prints nothing
   and builds nothing. And the corpus is external data: `smt-lib/` has to
   be linked into the worktree for the differential to find its cells
   (ignored by git; stage files by name all the same).
6. **A nextest filterset as a positional argument is a bare substring**, and
   several are OR'ed; `test(name)` and `/name/` matched nothing here and
   cost an archive to find out. A kept archive (`cargo nextest archive
   --archive-file`) is rerun with `--extract-to` a directory that exists and
   is empty – and `--test-threads 1` under `taskset -c 6,7` gives the
   wall-budget pins the P-core their budgets were written on: `qlock` 3.9 s
   against 20, where the suite at load 130 had it past the budget.

## What landed

- `bench/differential/bench_diff.py`: `--seeds`; `--jobs` made real
  (`ThreadPoolExecutor`, rows printed and written in sample order, so
  `--jobs 1` is the sequential loop the script always ran); the per-cell
  work in `bench_instance`, the family analysis in `_families`, an arm in
  `run_arm`, the cross-arm analysis in `_cross_seed` and its report;
  `run_one` and `validate_model` take an optional `env` at the end (the
  model check under the arm's own seed); `summary.json` records the arm's
  `seed` and `--baseline` is held against the arm of the baseline's own seed.
  `revalidate.py`'s imports and its three-attribute stand-in still work.
- `bench/differential/test_bench_diff.py`: sixteen checks, 3 s.
- `bench/differential/README.md`: the flags, the outputs, the seeded gate
  with its numbers and the cap's caveat, the unit-check command.
- `agent/memory/guides/benchmarking.md`: a landing that touches how the
  search chooses ships with the seeded differential.
- The study named above; this handoff.

## Gates

- `just verify`: green, in one run (the recursion audit over 20 crates and
  203 cycles; `audit-pub` at 1,158 / 13; no Rust in this change).
- `just test`: **10,967 run, 10,963 passed (13 slow), 21 skipped**, the
  archive without fail-fast at a load of 100–130; the four not passed in the
  run are the box's – `qfidl_qlock_11_base_is_unsat` (20 s budget) and
  `houdini_init_seeding_proves_jointly_inductive_system_safe` (5 s), and
  `wide_widths_match_the_reference` and `ff_f4_properties::…agree` at
  their 180 s limit – and each passes alone on a P-core: 3.9 s, 0.03 s,
  111 s, 167.5 s.
- `just test-doc`: green, 85 passed.
- `python3 -m unittest discover -s bench/differential -p 'test_*.py'`: 16
  tests, OK.
- The seeded differential itself at `d0d17ecb`: exit 0 – 2,970 pairs, 1,995
  decided, 0 disagreeing with z3, 0 split, 986 models valid, 0 invalid.

## Per row

**Yesterday's next 1 (`--seeds` as a built-in option)** – done, with the
cross-seed check in the exit code and a tested harness.

**Yesterday's next 2 (a seeded A/B probe, the same seed in both arms)** –
not started; the next thing to do. `spec/system/measurement.md` §4.2 makes
the pairing mandatory and `bench/perf_gate/smt_probe_ab.sh` does not yet
pass a seed to either arm.

**Yesterday's next 3 (the CLI's `--stats` on the lazy bit-vector path)** –
read, unchanged; it would also give trajectory identity by counters, which
the study's §5 wants.

**Yesterday's next 4 and 5** (`c7idw_s` under #261; `set_rng_seed(0)`) –
not started.

## Artifacts (dev box, gitignored, `outputs/s324/`)

`bin/nixie-main-d0d17ecb`; `seeded/` (`seeds.json`, `seed_{none,1..10}/`);
`seeded.log`; `verify.log`, `test.log`, `testdoc.log`. Yesterday's run:
`outputs/s294/seeded_diff/`.

## Next, in order

1. A seeded A/B probe: the same `NIXIE_SAT_SEED` in both arms of
   `bench/perf_gate/smt_probe_ab.sh`, reported as a distribution over seeds
   (§4.1 of the measurement spec: a fixed point against one draw is not a
   comparison).
2. The 60 s cap under seeds, for the 76 cells never decided at 10 s.
3. The CLI's `--stats` engine counters on the lazy bit-vector path, then
   trajectory identity by counters across builds.
4. `c7idw_s` under #261 with paired seeds; `set_rng_seed(0)`'s fixed point.
5. The harness's one-second grace (`timeout + 1.0`): decide, and write it
   down either way.
