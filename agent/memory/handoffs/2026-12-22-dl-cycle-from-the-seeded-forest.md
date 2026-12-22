# Handoff – the difference engine explains a cycle from its own seeded forest; the full SPFA behind each conflict is gone

**Handoff** – 2026-12-22, on `main` @ `2ad3f945` plus this tree, rebased onto `97277f0e` at the landing. It continues
[`2026-12-20-bound-prop-direct.md`](2026-12-20-bound-prop-direct.md) (its
second "next") and records
[`../studies/2026-12-22-dl-cycle-from-the-seeded-forest.md`](../studies/2026-12-22-dl-cycle-from-the-seeded-forest.md).
Rows worked: #261 (done). Not touched: #145, #147, #148, #150, #152, #158,
#235, #246, #262–#264, the rest of #215. Issues opened: #294 (open), #295
(closed by #293).

## Read this first

Nine things cost the most to learn today.

1. **A profile found what the tests could not.** The first candidate was
   sound and every test green, and cost ×1.59 on a knob-on `storecomm` cell
   with every counter identical. The callgrind call counts said it in one
   line: `Spfa::run` 123,829 calls, `repair_cycle` 123,829 calls – the
   repair ran on **every** full run, consistent graphs included, because
   `run` read "the detector found nothing" as "the forest closed nothing".
   Two passes over every edge per full check, on the cells with many of
   them. The fix is a `match`; the pin is `a consistent graph never reaches
   the repair`, which fails on the bug. When a cost appears with identical
   counters, count the calls before theorising about clauses.
2. **`pkill -f PATTERN` killed my own shell**, again, with the pattern in the
   command line of the very shell that ran it. List PIDs (`ps -eo pid,args
   | grep '[p]attern'`), then kill the number.
3. **The pool drops a checkout's final artifacts when another checkout takes
   its slot.** A `--profile perf` binary built, sat ten minutes in
   `./target/perf`, and was gone at the copy. Copy in the script that builds.
   And `--profile perf` writes `target/perf/`, not `target/release/`: a
   `cp || cp` took the 16 MB release binary for the 268 MB profile one.
   Check the size.
4. **`just emrep` rewrites every tracked file**, the five studies and the
   Java file `main` already carries included: revert what is not the
   step's before staging, or stage only the step's files.
5. **`NIXIE_SAT_SEED` is read on the DIMACS paths alone** (`processor.rs`,
   the two `nixie_sat::Solver` sites); the SMT path ignores it. Ten seeds
   on an SMT cell are ten copies of one trajectory – the counters agree to
   the digit. The issue's "10-seed record" is not to be had; the
   whole-logic paired A/B stands in, as it did for #246.
6. **The `cpu_core` PMU is on CPUs 0–7** (the P-cores of the 265K); a run
   pinned to 8–19 counts no instructions and the summary divides by zero.
7. **The incremental API drops a self-conflicting self-loop before it
   enters the graph and keeps a seeded conflict's edge.** A test that
   drives the solver answers a conflict with a backtrack to the mark
   below, or its log and the solver's graph drift apart.
8. **`main` could not verify for a day, and was fixed twice.** PR #288's
   TLA+ landing left four public doc comments linking private items and a
   recursive walk unledgered, so `cargo doc` and the recursion gate were
   red. Fixed here as its own commit, then dropped on the rebase: #293
   landed the same fixes while this was in flight. Before patching a gate
   `main` fails, fetch.
9. **The box ran at a load of 85–133 from other sessions all day.**
   Instruction counts are evidence; walls are not; the build queue was
   15+ minutes twice. Stop your own background runs before the full suite.

## What landed

* **`nixie-theories/src/diff_logic/bellman_ford.rs`**: `walk_weight` (a
  walk is closed and weighs what it says, or `None`); `parent_loop` and
  `parent_cycle` (the loop of parent edges above a node, weighed); the
  repair (`repair_cycle`: `|V|` rounds over every edge, the edge that
  still relaxes, the loop above it – complete, CLRS §24.1); `Spfa::run`
  and `BellmanFord::run` explain from their forest and repair only when the
  detector flagged a node the forest could not explain;
  `Spfa::seed_from` returns the flagged node; `Spfa::parent_cycle` reads
  the seeded run's loop. `extract_negative_cycle` and its one-edge trigger
  are gone.
* **`solver.rs`**: `check_incremental_from` explains from the seeded run's
  own forest – a walk of at most 2|V| + 2 parent edges – and falls back to
  the full run only when the forest closed no negative walk; the labels a
  detection leaves are marked no potential before either.
* **`spec/system/soundness-ledger.md`**: I14 – a theory's conflict is
  explained by asserted terms that are inconsistent without the theory's
  state; five tests hold it.
* **`docs(nixie-tla)`**: three intra-doc links, `main`'s.
* Tests: five property tests in `bellman_ford/tests.rs` (both engines on
  20,000 random graphs; the seeded path on 40,000; the full run's two ways;
  the repair from labels that are no potential; the incremental solver
  end to end under pushes and pops) and the two shaped seeded conflicts of
  `solver/tests.rs` naming their cycle's atoms with no full check behind
  them.

Measured (pinned retired instructions unless said; the study has the
tables): the explanation's line of `solver.rs` 216.5 M → 0.02 M at 200
conflicts on `pete2/c7idw_s` (callgrind); on the knob-on cells of the issue ×0.754 (9 of 10 better,
`base_sat_16` sat at 735 → 486 conflicts, `pp-invariant` unsat at 284 →
263); `smt_probe_ab.sh` 28 cells, verdicts identical, the 25 engine-free
cells at 0.9989–1.0003 and `pete2` at 2,000 conflicts ×1.105 / 0.954 /
0.817. Whole logics at 2,000 conflicts, 0 disagreements with z3 on either
arm: QF_UFIDL 628 cells – 5 verdict gains (decided inside the budget
`main` does not finish), 229 identical trajectories ×0.999, 399 moved
×0.823 (314 cheaper, 84 dearer); QF_IDL 400 cells inert (395 identical,
×0.993); QF_AUFLIA with the knob on 350 cells – 324 identical ×0.995, 26
moved ×0.862.

## Gates

* `just verify`: green on this tree before and after the rebase onto
  `9e1a6020` (read this first, 8); onto `97277f0e` – TLA+ and one lockfile
  edge – the release binary is byte-identical to the gated one, so the
  gates stand for it.
* `just test`: on the rebased tree, **10,880 run, 10,879 passed (8 slow),
  1 timed out**, 21 skipped, at a load of 88–119 –
  `bv_division_semantics::wide_widths_match_the_reference`, which passes
  alone in 166 s. The release binary of the rebased tree has a `.text`
  byte-identical to the one every measurement of the study ran on, so the
  measurements stand for it, and for `97277f0e` plus the change, whose
  binary is the same bytes. An earlier run at a load of 110–160 lost two
  wall-clock pins (`qlock-4-10-11.base`, 20 s: both binaries `unsat` at
  identical counters in 17–22 s; Houdini, 5 s: `main`'s own binary passes
  it once and fails it once in a row at 155) and three at the 180 s limit;
  all pass here.
* `just test-doc`: green. `just fuzz-smoke`: green.
* `run_gate.sh`: PASS against the pinned baseline `750bab4b` (0.729 /
  0.825) and against `main`'s binary (1.000 / 1.000, n = 9).
  `paired_instructions.sh` against `main`: 12 cells, geomean 1.0000.
* `smt_probe_ab.sh` against `main`: 28 cells, verdicts identical,
  instructions 0.9947.
* Whole-logic paired A/Bs under a 2,000-conflict budget: QF_UFIDL 628,
  QF_IDL 400, QF_AUFLIA knob-on 350 – **0 disagreements with z3** on either
  arm; 5 verdict gains in QF_UFIDL, none lost.
* `bench_diff.py`, the 270-cell sample with model validation: `main` 199
  solved, 0 disagreements, 91 of 91 models valid; this tree 199 solved,
  **0 disagreements**, 93 of 93 valid; the emissions that failed are the
  60 s cap's, at a load of 60–130.

## Per row

**#261 – done.** The seeded run explains its own cycle, every walk is
weighed, and the fallback is complete by construction rather than by
evidence. The detector's completeness is an argument now (the study's §1),
not the 520,000-graph search.

**#246 / the knob** – unchanged, off. Measured on its cells for #261:
×0.754 over the ten the issue names.

**#294** – opened: the seed knob on the SMT path. **#295** – opened for
the unledgered fairness walk of #288 and closed the same day: #293 made
it a loop.

**#145, #147, #148, #150, #158, #235, #262–#264** – not touched.

## Corrections made during the day

* The first candidate's `run` repaired on every consistent full run (read
  this first, 1). Every number taken before the fix was discarded and
  taken again on the rebuilt binary: the three whole-logic A/Bs, the probe
  corpus, the knob-on and default cells, the two callgrind toggles, the
  differential. The "dearer identical-trajectory cells" of the first pass –
  `pete2` ×1.15, `vhard` ×1.29, `storecomm` ×1.20, up to ×1.59 – were that
  pass and nothing else; the study's §5 says what they are after the fix.
* The study's first draft explained those cells by the length of the
  learned clause. The dumped conflicts showed the same atoms and the same
  sizes on both sides; the explanation was wrong and is gone.
* `awk` on a TSV compared instruction columns for conflict columns once;
  caught against `absum.py`'s counts.

## Artifacts (dev box, gitignored, `outputs/s261/`)

`seeds.py`, `abv.py`, `absum.py`, `cg.sh`, `cg_full.sh`, `dump_sizes.sh`,
`remeasure.sh` and their outputs (`seeds_*.tsv`, `ab_*.tsv`, `z3_*.tsv`,
`cg/`, `dump/`, `smt_probe_ab.log`, `bench_diff/`, logs of every gate);
`buggy/` the first candidate's numbers, kept for the comparison above.
Binaries: `bin/nixie-main-2ad3f945` and `bin/nixie-cycle` (release),
`bin/nixie-perf-main` and `bin/nixie-perf-cycle` (the `perf` profile, 268 MB
each – delete when done).

## Next, in order

1. **`NIXIE_SAT_SEED` on the SMT path**: a knob-table row and the seed
   passed to the embedded core, with the test the DIMACS path has
   (`sat_seed_env_changes_trajectory_not_verdict`). `measurement.md` §2.2
   names it as the landing gate's replication; today it is DIMACS-only.
2. **The multi-source forest and the repair**: on real graphs the full
   run's chain from the flagged node can end at an unimproved node (every
   node is a seed there), which no random graph of ≤ 9 nodes produced; the
   repair is complete and was never seen to run in the final binary's
   profiles, but a shape that reaches it on purpose would pin the path
   end to end. A shorter loop through the new edge, when one exists, is a
   separate heuristic.
3. #264, then #262 and #263, as the previous handoffs order them.
4. The previous handoff's items: the resync's vocabulary (#263),
   propagation on the general path (#147), the knob's walls (#246), #148's
   design question, #158's lemma count, #235.
