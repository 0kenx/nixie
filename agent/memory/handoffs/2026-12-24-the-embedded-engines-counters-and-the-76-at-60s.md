# Handoff – the embedded engine's counters are reported, and the 76 cells ran at 60 s under ten seeds: two handoff items closed, one of them mis-diagnosed and one void

**Handoff** – 2026-12-24, on `main` @ `07016769` (the 76 at 60 s landed
before it as #328) plus the counters' tree:
[`2026-12-24-the-76-cells-at-60s-under-ten-seeds.md`](../studies/2026-12-24-the-76-cells-at-60s-under-ten-seeds.md)'s
(`--cells`, landed before it).

## Read this first

1. **A diagnosis in a handoff is a guess until a counter says so.** Item 3
   of the 2026-12-24 handoff said `--stats` prints zero on "cells the lazy
   bit-vector engine decides". Three different things were behind the
   zeros: `bench_8480` and `bench_66` are decided by the preprocessing
   cascade (no CDCL search in either engine, with six knobs off in turn);
   an ordinary bit-vector goal on the default route is searched by the main
   core, which always reported; and on the lazy route and the eager dispatch
   the embedded engine searches alone, and that search was in no report –
   a hundred conflicts and 76,906 propagations under `Conflicts: 0`. The
   third was the gap, and it is the one the item did not name. Study:
   [`2026-12-24-the-embedded-engines-counters.md`](../studies/2026-12-24-the-embedded-engines-counters.md).
2. **Check a tool's reach before scheduling a measurement with it.** The
   same handoff's next item 1, `run_gate.sh` with `GATE_SEEDS=10` on #261,
   was void: the gate runs `--dimacs` on every cell and #261 is in the
   difference engine. Three cells under two seeds gave identical counters to
   the digit. It cost a minute to learn and would have cost hours to run.
3. **The 66 cells are not at the cap.** At 60 s under ten seeds the 76
   cells no 10 s arm decided yield 57 decisive answers, none wrong, and ten
   cells gained; 66 remain, and 338 of their 726 runs are the solver's own
   `unknown` at a median of 0.7 s – QF_NIA 250 to 25,
   `(:reason-unknown incomplete)`. A longer cap reaches none of those; they
   are a completeness gap of the arithmetic, not of time.
4. **The differential's model check was capped at 10 s whatever the cap**
   (`min(timeout, 10)`): at 60 s every slow decision would have read "no
   model emitted". It gets the cap the verdict run got now.
5. **`--cells` selects and cannot add.** The sample's z3 verdicts are what
   a verdict is held against, so a path outside the sample is refused.
6. **A ledger of the embedded engine has to be charged per solve and never
   reset**, like the budget's allowance: `reset()` zeroes the engine's own
   statistics once per check and again on every repair round. The one place
   every embedded solve passes through is `charge_embedded_conflicts`.
7. **A key named `bv_conflicts=` on a `; stats:` line would have broken the
   A/B scripts**, whose greps for `conflicts=` are not anchored: the
   embedded counters are on their own line, `; bv-stats:`.
8. **The primary checkout is another session's working area** (on
   `perf/tla-prep-phases`, with uncommitted TLA work): work in worktrees
   off `origin/main` and leave its git state alone. And the disk filled
   to 49 MB again; the large things under `outputs/` are older sessions'
   baselines and were not mine to delete.
9. **A bash assignment whose name contains a variable is not an
   assignment**: `NIXIE_BV_$k=0 cmd` runs a command of that name. `env`.
   And `cargo nextest archive` takes `-j` from `CARGO_BUILD_JOBS`, not the
   flag.

## What landed

- `bench/differential/bench_diff.py`: `--cells`; the model check at the
  verdict's cap. `sample/never_at_10s_2026-12-24.txt`. The study of the 76
  at 60 s. (The first PR.)
- `nixie-theories`: `bv::EmbeddedStats`, charged per embedded solve beside
  the budget's allowance, read with `BvSolver::embedded_stats()`.
- `nixie-sat`: `SolverStats::embedded_{conflicts,decisions,propagations,restarts}`,
  carried by `absorb_stats`.
- `nixie-solver`: `Solver::stats()` fills them from the engine's ledger.
- `nixie-cli`: the `; bv-stats:` line; the `Embedded BV:` row when there was
  such a search; per-file sums; the export's four fields.
- `bench/perf_gate/smt_probe_ab.sh`: both engines' counters compared for
  identity (a one-conflict difference in the engine is a `COUNTERS-DIFF`
  now).
- `spec/system/smtlib.md` §8.4 names the line;
  `agent/memory/guides/performance.md` mentions it.
- Six tests (`the_embedded_searchs_counters_are_kept_and_survive_a_reset`,
  `tests/embedded_bv_stats.rs` × 4, the CLI's), three mutations each
  caught. (The second PR: this tree.)

## Gates

- The 76 at 60 s (no Rust; the Rust tree `main`'s at `22ec8646`), landed as
  #328: `just verify` green; `just test` 10,973 run, 10,972 passed, the one
  Houdini's 5 s wall pin at a load near 80 (alone on a P-core, 0.039 s);
  `just test-doc` green; `test_bench_diff.py` 20 tests OK.
- The counters (four crates): `just verify` green; the thirteen fast gates
  green; clippy with warnings denied over the four crates; `audit-pub`
  unchanged at 1,158; `just test` **10,979 run, 10,979 passed (5 slow), 21
  skipped**; `just test-doc` green, 85 passed.

## Per row

**Yesterday's next 1 (`run_gate.sh GATE_SEEDS=10` for #261)** – void, and
why (item 2 above).

**Yesterday's next 2 (the 60 s cap under seeds)** – done: the study.

**Yesterday's next 3 (the CLI's `--stats` on the lazy bit-vector path)** –
done, and the item's diagnosis corrected (item 1 above).

**Yesterday's next 4 and 5** (`c7idw_s` under #261 with paired seeds;
`set_rng_seed(0)`; the grace) – not started.

## Artifacts (dev box, gitignored)

`outputs/s406/`: `bin/nixie-main-22ec8646`, `cap60/`, `cap60.log`, the
gates' logs. `outputs/s407/`: `nixie-bvstats` (the release binary of the
counters' tree), `t1–t3.log`, `m4.log`, `clippy.log`, the gates' logs.

## Next, in order

1. Why the NIA arithmetic declines its 25 cells: which fragment, what
   `(:reason-unknown incomplete)` guards, and whether the interval or MBQI
   routes could take any. A study of its own, and the largest completeness
   gap the sample shows.
2. A work counter for the preprocessing cascade: `bench_66`'s seconds are
   in no report (the rewriter decides it, and `--stats` has nothing of the
   rewriter).
3. The 39 cap-bound cells of the 66 (QF_UFIDL 12, QF_LIA 4, QF_AUFLIA 3,
   QF_IDL 3 and the rest) beyond 60 s, or a cheaper search for them.
4. `c7idw_s`'s cycle choice under paired seeds (#261); the seed-0 fixed
   point; the differential's one-second grace (the 60 s run again decided
   cells at 60.x s).
5. A bit-vector cells file for the perf probe, now that it compares both
   engines: none of its standing sets reaches the embedded engine.
