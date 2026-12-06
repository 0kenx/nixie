# Handoff – issue #125, block 7: the tracker's findings, in the order the numbers asked

**Handoff** – 2026-12-06, on `main` after the landing (the block started at
`4ad77e80`, the end of the second backlog's first landing, on a worktree
branch `perf/125`).  The tracker's queue is complete (blocks 1–6); what it
left are the findings its studies recorded "for the successor, in the order
the numbers ask".  This block takes the first two: the LIA final check's
`BigInt` snapshot (30 % of the growing script) and the goal surveys (the
per-assertion pipeline's hash sets).  Both landed, one commit each with
its study.  The previous page
([`2026-12-05-perf-backlog-2-block-1.md`](2026-12-05-perf-backlog-2-block-1.md))
has the context this block did not reach.

## What landed, in order

| commit | issue | what |
|---|---|---|
| `c58cee65` | #102 (finding) | the LIA final check reads its integer points narrowly and widens only what it publishes – `snapshot_lia_model`, `patch_int_columns`, `find_fractional_int_var`, `δ₀` on first use (`studies/2026-12-06-lia-final-check-narrow-paths.md`) |
| `dd514ee7` | #102, #116 (finding) | the goal surveys are kept from check to check – `collect_int_uf_args`, `goal_is_quantified`, the published model's class map (`studies/2026-12-06-goal-surveys-kept-scans.md`) |
| (this commit) | – | handoff, `BASELINE` re-pinned to `dd514ee7` |

## What each measured

Whole-process instructions against the perf gate's baseline
(`11284780`), the search counters identical on every cell:

| script (`bench/incremental/`) | before | after | ratio |
|---|---:|---:|---:|
| growing, 500 / 1 000 / 2 000 checks | 16.69 G / 75.97 G / 374.8 G | 10.58 G / 50.49 G / 268.9 G | **0.634 / 0.665 / 0.717** |
| pushpop, 500 / 1 000 | 33.40 G / 160.7 G | 22.63 G / 115.6 G | 0.678 / 0.719 |
| chain, 100 / 200 | 2.03 G / 21.95 G | 1.83 G / 21.14 G | 0.905 / 0.963 |
| assuming, 500 / 1 000 / 2 000 (Boolean) | 2.88 G / 11.26 G / 44.46 G | 2.84 G / 11.10 G / 43.82 G | 0.986 |

The first commit alone: 0.701 / 0.724 / 0.766 on growing, 0.688 / 0.728
on pushpop, 1.000 on `assuming`; the second, over it: 0.903 / 0.918 /
0.937 on growing, 0.986 on `assuming`.  The growth exponent of the
scripts is what it was (the per-check O(k) passes remain; the two terms
are smaller).

## Gates at the landing (`dd514ee7`, rebased onto `fcfc6699`)

* `just verify` green (it caught a `collapsible_match` in
  `patch_int_columns`, a `Vec` not in the `std` prelude of `goal_scan`'s
  import – the `no_std` check and the workspace check in turn).
* `just test`: 11 292 run, 11 288 pass, the four standing load timeouts.
  `just t nixie-theories`: 2 150 pass, the standing timeout.
* `bench/perf_gate/run_gate.sh`, against `11284780`: conflicts 1.000,
  decisions 1.000 on all 9 cells, wall 0.86, PASS.
* The 25 probe cells: verdicts and counters identical, instruction geomean
  0.9886.  The 45 LIA cells (QF_LIA / IDL / UFIDL / UFLIA, the list in
  `/tmp/i125/lia_cells_rel.txt`): 0.9814, best `xs_15_15` 0.753 and
  `RC-04` 0.886, worst 1.0022.
* The 270-cell differential: 178 solved / 178 agree / 0 disagreements;
  `mixed_fuzz.py` (400 seeded mixed Int/Real cases with `div`/`mod`,
  strict inequalities and `i64`-boundary constants): no disagreement, no
  refuted model.  Five cells the previous landing solved inside the
  10 s cap timed out in this run, both binaries at 11–46 s on a core under
  the fuzz's load; their instruction counts are 0.92–1.00 of the
  baseline's (`hash_sat_08_03` 0.920, `c7b_i` 0.996, the rest 1.000).

## Findings on the way

* **The surveys that remain** (`assuming_1000`, 212 lldb samples, after
  the two landings): half the samples are `HashSet<TermId>::insert` under
  a dozen per-check goal surveys – `goal_is_pure_boolean` (29 % under
  `solve_fast_paths`), `term_has_trans` (10 %), `fp_atoms_need_theory`
  (9 %), `StaticFeatures::collect`, `dispatch_trans_solver`, `nl_backend`,
  `ensure_numeric_equality_splits` (18 % together under
  `check_front_ends`), `withhold_a_falsifying_datatype_model`'s
  `goal_mentions_value_sort` (13 %), `extract_set_model`'s
  `survey_for_model` (6 %), `build_model` (20 %) – and a fifth of the run
  is `reserve_rehash`: the sets grow by doubling to the goal's size and
  are dropped at the end of the check.  `KeptDagScan`
  (`nixie-solver/src/goal_scan.rs`) is the shape for each: a per-term
  census (which term kinds and sorts the goal holds) kept across checks
  would answer most of them at once.
* **The final check after the snapshot**: `make_feasible` 11 % of the
  growing script (the replay's pivots, the #102 design), and
  `rehome_stranded_row_bounds` → `cached_row_slack` 9 % – an O(rows) pass
  of `HashMap<(RowKey, TermId), u32>` lookups at every final check.
* **The published model's settling** is 24 % of `assuming_1000`:
  `minting_candidates`' surveys (`bound_only_variables`,
  `variable_candidates`, `member_terms`) and `printed_constants` rebuild
  per settlement, at every check and every declaration.
* **A profiling note**: perf's call-graph sampling is denied on this
  machine (`perf_event_paranoid = 2`; `perf stat` and flat `perf record`
  work).  The profiles of this block are lldb samplings – the batch
  script `/tmp/i125b/pmp.py` (launch, `Stop()` every 20 ms, the busy
  thread's stack folded) over an unstripped release build
  (`CARGO_PROFILE_RELEASE_STRIP=false CARGO_PROFILE_RELEASE_DEBUG=1`,
  a separate target dir), collapsed with `/tmp/i125b/inc.py`.
* **The tracker's issues are open on GitHub** (the `gh` token on this
  machine is not valid, so nothing was closed or commented): the queue's
  25 items each carry their landing comment from blocks 1–6; the five a
  study closed without a landing are #110 (the selection scan is 1–7 % of
  the cascade's budget), #101 (the shape is in no corpus), #102 (its two
  retentions; the findings are this block's two items), #116 (the
  reproducer is decided in 4–15 M on `main`) and #50 (landed as
  `4e6205f1`, to verify for closure).

## Artifacts

* `precompile/dd514ee7/nixie` is the landing binary and the perf gate's
  `BASELINE` from this landing on (re-pinned from `11284780`); the
  rebase added a README change only, and the binary is the one the gates
  ran on.
* `/tmp/i125b/` holds the candidates (`cand-c1`, `cand-c12`, `cand-tip`),
  the folded profiles, the gate logs and the differential; the scripts of
  `bench/incremental/` are the reproducers.

## The next block

The remaining goal surveys as one census (`KeptDagScan` per survey, or a
shared per-term census), with `assuming` as the reproducer; then the
second backlog's #141 and #142 (the VeryMax NIA witnesses) and the
`rehome`/`cached_row_slack` pass of the final check.
