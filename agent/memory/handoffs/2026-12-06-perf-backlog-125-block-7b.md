# Handoff – issue #125, block 7, second landing: the row cache's probe, and the tracker closed

**Handoff** – 2026-12-06, on `main` after the landing (it started at
`dacb18ab`, the end of block 7 with the tracker's closure recorded).  One
finding of the block's first page landed; two smaller readings were
measured and set down; the tracker's issues are closed on GitHub.  The
first page ([`2026-12-06-perf-backlog-125-block-7.md`](2026-12-06-perf-backlog-125-block-7.md))
has the context.

## What landed

| commit | what |
|---|---|
| `750bab4b` | the row cache is probed before the row is rebuilt – `cached_row_slack` and its strict twin on a hit no longer build, normalize and integer-test the row's expression; the three callers no longer compute a key the callee discarded (`studies/2026-12-06-row-cache-probe.md`) |
| (this commit) | handoff, `BASELINE` re-pinned to `750bab4b` |

## What it measured

Whole-process instructions against block 7's landing (`dd514ee7`),
`; stats` identical on every cell:

| script | before | after | ratio |
|---|---:|---:|---:|
| growing, 500 / 1 000 / 2 000 checks | 10.58 G / 50.50 G / 268.8 G | 10.28 G / 49.32 G / 264.1 G | **0.972 / 0.977 / 0.982** |
| pushpop, 1 000 | 115.6 G | 113.2 G | 0.979 |
| chain, 200 | 21.14 G | 21.06 G | 0.996 |
| assuming, 1 000 (Boolean) | 11.10 G | 11.10 G | 1.000 |

Of the perf gate's baseline (`11284780`, before block 7): growing 0.617 /
0.649 / 0.704.

## Measured and set down

* A second step on the sweep – the key recorded on the `SlackForm` and
  the row cache nested by form, so the sweep reads its entry by reference
  and clones nothing on a hit – measured 0.968 / 0.973 / 0.980 against
  this landing's 0.972 / 0.977 / 0.982: inside the band for a field on
  every row and a second map shape.  Not landed; the study records it.
* The two mention walks (`check_trans::term_has_trans`, `term_has_apply`)
  allocate a `Vec` per node visited; hoisting one buffer measured 0.9975
  on `assuming` (`term_has_trans` is 10 % of that script, and the cost is
  the per-assertion `visited` set, not the buffer).  Reverted; the walks
  are the next item's to fold into a census.

## Gates at the landing

* `just verify` green.
* `just test`: the first run cancelled at 8 035 of 11 292 on
  `qfidl_dl_regressions::qfidl_qlock_11_base_is_unsat` – `Unknown` at its
  20 s budget in a debug build under the full suite's load; alone it
  passes in 4.4 s, the instance's counters are identical before and after
  (`qlock-4-10-11.base.cvc`: 8 897 conflicts, 27 445 decisions,
  instructions 1.000), and the quiet rerun is 11 292 run, 11 288 pass,
  the four standing timeouts.
* `just t nixie-theories`: 2 150 pass, the standing timeout.
* `bench/perf_gate/run_gate.sh`, against `dd514ee7`: conflicts 1.000,
  decisions 1.000 on all 9 cells, wall 0.97, PASS.
* The 25 probe cells: verdicts and counters identical, instruction geomean
  0.9904; the 45 LIA cells: 0.9926.
* The 270-cell differential: 182 solved / 182 agree / 0 disagreements;
  `mixed_fuzz.py` (300 seeded cases): clean.

## Findings on the way

* **The pure-Boolean fast path's predicate** (`goal_is_pure_boolean`, 29 %
  of `assuming_1000` under `solve_fast_paths`) builds a `visited` set per
  assertion per check; `term_has_trans` and `term_has_apply` one per
  assertion per check; `fp_atoms_need_theory`, `StaticFeatures::collect`
  and the datatype/set presence surveys each walk the goal again.  Half
  the script is these inserts and a fifth `reserve_rehash`.  The shape is
  the one block 7 gave the two surveys it kept (`KeptDagScan`): a
  per-term census over the root list, kept across checks and rebuilt on a
  `pop` – which term kinds and sorts the goal holds (a transcendental
  application, an uninterpreted one, a floating-point operation, a
  non-`Bool` sort, a non-connective kind) – read by each survey from one
  walk.  `Asserted` (`solver/state.rs`, the component behind
  `self.asserted`) is where it lives.
* **The load-sensitive test**: `qfidl_qlock_11_base_is_unsat` has a 20 s
  budget in a debug build and passes alone in 4 s; under the full suite
  it can exceed it.  Its interest is the verdict; the budget could be the
  suite's, or the test could release-run the instance as the TLA+ tests
  do for their depth.

## Artifacts

* `precompile/750bab4b/nixie` is the landing binary and the perf gate's
  `BASELINE` from this landing on.
* `/tmp/i125b/` holds the candidates (`cand-rehome`, `cand-rehome2`,
  `cand-b8`), the gate logs, the probe and differential runs.

## The next block

The goal census (above) with `assuming` as the reproducer; then the
second backlog's #141 and #142 (the VeryMax NIA witnesses).
