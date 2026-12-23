# The difference engine explains a cycle from its own seeded forest: the full SPFA behind each conflict is gone, the search moves, and on balance it is cheaper

Measured 2026-12-22. `main` at `2ad3f945` for every binary measurement
(the PRs since touch the TLA+ crates and one lockfile edge alone); the
candidate is this tree at `9e1a6020` plus the change, and at `97277f0e` the
same bytes. It
answers #261, the row the profile of
[`2026-12-19-dl-engine-profiled-and-relaxed.md`](2026-12-19-dl-engine-profiled-and-relaxed.md)
§5.2 left: a seeded check that detects a negative cycle in O(affected) then
explains it with a full multi-source SPFA on a graph that holds one, O(V·E)
before it returns. The landing bar is
[`spec/system/verification.md`](../../../spec/system/verification.md) §1.4
and [`spec/system/measurement.md`](../../../spec/system/measurement.md) §2:
a solving-path change, and soundness-critical.

**What landed.** In `nixie-theories/src/diff_logic/bellman_ford.rs` and
`solver.rs`: the seeded run explains the cycle from its own parent forest –
the loop of parent edges above the node the detector flagged, walked and
weighed, a few hundred instructions – and the full run stays only as the
fallback for a forest that closes no negative walk. Every cycle either
engine returns is weighed before it is returned: closed, and less than
zero, or no cycle. The one-edge fallback of `extract_negative_cycle` – a
lone difference constraint returned as a "cycle", unweighed – is gone, and
a complete repair replaces it (§1).

**The verdict.** Sound on every cell measured: 0 disagreements with z3 on
either arm over 1,378 cells of three logics, and every conflict of the
engine a closed negative walk on 20,000 + 40,000 + 20,000 random graphs
(§2). The explanation's line of `solver.rs` costs 0.02 M at 200 conflicts
on `pete2/c7idw_s`, against 216.5 M on `main`; the engine there is 1.161 G
→ 0.771 G of callgrind instructions (§4.1). **The search moves, because
the clause is another cycle's**, and on balance the moved trajectories are
cheaper: over QF_UFIDL, instructions ×0.823 on the 399 cells whose
trajectory moved (314 cheaper, 84 dearer) and ×0.999 on the 229 that did
not; five cells are decided inside a budget `main` does not finish and none
is lost (§4.3). The knob-on families that feed the engine: ×0.857 on the
23 moved cells, ×0.954 on the 31 identical ones. §5 records what the first
measurement said, and what it was.

## 1. The change

**The explanation.** `Spfa::seed_from` returns the node whose enqueue
tripped the detector. `DiffLogicSolver::check_incremental_from` then asks
the run's own forest for the loop above that node (`parent_cycle`): `n + 1`
steps back along parent edges, then the walk round to where it landed,
then `walk_weight` – closed, and less than zero. `None`, and the full run
explains as before.

**Why the forest always closes.** Every node the seeded run improved has
for parent the node that improved it, and that node was dequeued, so was
itself improved or is the seed; a chain of parents ends at the seed or in
a loop. The seed is improved before the detector can fire: until it is, no
edge into it relaxes, so every cycle through the new edge is broken (each
returns through the seed), and a cycle-free SPFA enqueues a node fewer
than `|V| + 2` times (below) – so every chain from an improved node loops,
the flagged node's included. The loop weighs less than zero because each
parent edge was set when its head's label became its tail's plus the
weight, labels only fall, and the last edge of the loop lowered its head
strictly. The property test of §2 pins all three claims on 40,000 random
graphs: the forest closed a negative walk above the flagged node every
time, through the new edge, and no fallback was taken.

**The detector is complete.** A node is flagged when enqueued `|V| + 2`
times. FIFO SPFA on a graph without a negative cycle enqueues a node at
most `|V|` times: with `R_k` the nodes enqueued during round `k`, after
round `k` every label is at most the best walk of `k + 1` edges from a
seed (induction over the rounds: a node not processed in a round has the
label its last processing left, and the edge into the next node was
relaxed with that label), and with no negative cycle the simple paths
(`|V| − 1` edges) reach the fixpoint – so the enqueues stop after round
`|V| − 2`. The detector fires on no other graph.

**The full runs.** `Spfa::run` and `BellmanFord::run` detect, read the
loop above the flagged head, and when – and only when – a node was flagged
and the forest closes none, repair: `|V|` more rounds of relaxation over
every edge, the first edge that still relaxes, relaxed, and the loop above
its head. The repair is complete by the classical argument (CLRS §24.1): a
graph that holds a negative cycle has no feasible potential, so after the
rounds some edge still relaxes; and the chain above the relaxed head
cannot reach a node without a parent – that chain would be a simple path of
at most `|V| − 1` edges whose weight, over the root's label, is at least
the head's label after the rounds and at most its label now, which the
relaxation lowered. No edge relaxing means the labels are a feasible
potential, and the run returns them. `BellmanFord::run` relaxes the edge
of its detection pass before reading the walk, which the old code did not:
that is why its old walk could fail to close.

**Cost.** The explanation is a walk of at most `2|V| + 2` parent edges.
The full run it replaced relaxed until the detector tripped on a graph
that held a cycle. The repair runs on a detection alone: a run that
detected nothing is a consistent graph, and its labels are a potential as
they stand.

## 2. Tests (`bellman_ford/tests.rs`, `solver/tests.rs`)

* `a_reported_cycle_is_a_closed_negative_walk` now runs both engines:
  20,000 random graphs with parallel and strict edges, each through
  `Spfa::run` and `BellmanFord::run` against the exact Bellman–Ford oracle
  – a reported cycle is closed and negative, none on a consistent graph,
  none missed on an inconsistent one, the distances feasible – and no
  consistent graph reaches the repair.
* `a_seeded_run_explains_its_cycle_from_its_own_forest`: 40,000 consistent
  graphs, their multi-source labels, one more edge each; `seed_from` flags
  exactly when the edge closed a cycle, leaves a potential when it does
  not, and the forest closes a negative walk above the flagged node every
  time – through the new edge.
* `a_full_run_explains_from_its_forest_or_the_repair_does`: the multi-source
  core flags exactly on a cyclic graph; its forest closed the loop on all
  20,000 – the repair was never needed there, and is read, not assumed.
* `the_repair_closes_a_loop_whatever_the_labels`: from random labels and no
  parents, the repair closes a negative walk on every cyclic graph and
  reports none on a consistent one, where it leaves a potential.
* `every_conflict_of_the_incremental_solver_is_a_closed_negative_walk`: the
  solver as a search drives it – `add_leq_check`/`add_lt_check`, pushes,
  pops, conflicts answered with a backtrack – conflicts exactly when the
  live constraints hold a cycle, and every conflict names a closed
  negative walk of live constraints, the one-edge self-loop included; 3,000
  streams.
* The two shaped seeded conflicts of `solver/tests.rs` now name the cycle's
  atoms and only them, with no full check behind them
  (`stats().checks` unchanged).

Two mutations fail them: the closing test of `parent_loop` returning the
first edge alone (three tests: the seeded path, the solver end to end, the
shaped Bellman–Ford cycle), and the repair on a detection-less run (the
first test, on its `repairs` count).

## 3. Method

Callgrind on the `perf` profile (symbols kept), `--toggle-collect` on
`diff_primary_check`, the budgeted prefix of `pete2/c7idw_s` at 200 and
2,000 conflicts, `main` and this tree built from the same `main`; the
line-level split by `callgrind_annotate --auto=yes`. Pinned retired
instructions (`perf stat`, one P-core) for every pair: the probe corpus
(`smt_probe_ab.sh`, 28 cells), the cells the issue names (§4.2), and
whole logics under a budget (§4.3, `abv.py`: both arms back to back, order
alternating, 2,000 conflicts, a 300 s cap). z3 4.16.0 as the oracle.

**`NIXIE_SAT_SEED` is read on the DIMACS paths alone** (`processor.rs`,
the two `nixie_sat::Solver` sites); the SMT path never reads it, and the
ten "seeds" of §4.2 are ten copies of one trajectory – the counters agree
to the digit on every seed, on both arms. The issue's "10-seed record" is
not to be had on an SMT cell today; the whole-logic paired A/B stands in,
as it did for #246. #294.

**A trajectory is "the same" when verdict, conflicts and decisions are.**
Both arms at the budget have the same conflict count by construction; the
first summary counted those as identical work until the `vhard` cells
showed decisions of 284,917 against 381,535 under it.

## 4. Measured

### 4.1 The engine, on `pete2/c7idw_s` (callgrind Ir, inclusive)

| | `main` | this tree | ratio |
|---|---:|---:|---:|
| 200 conflicts, the engine | 1,161,240,309 | 770,848,711 | 0.663 |
| 200 conflicts, the explanation's line of `solver.rs` | 216,533,760 | 553 + 474 + 553 (+ 17,983 in `cycle_to_conflict`) | – |
| 2,000 conflicts, the engine | 6,031,650,069 | 7,914,898,851 | 1.313 |
| 2,000 conflicts, the full checks after a pop (`solver.rs`, the `FullCheck` arm) | 2,137,663,550 | 2,903,262,694 | 1.358 |

The 433 M of the issue (on `b7440f2e`, with the assertion-time bound pass
still on) is 216.5 M on today's `main`, 18.6 % of the engine at 200
conflicts; it is 0.02 M here, and the engine loses a third. At 2,000
conflicts the explanation is 430.5 M → ~0 and the engine still costs more:
the trajectory on this cell is the worse one (decisions 79,299 → 89,243),
and its full checks after pops are dearer. The callgrind `memset` artifact
(§1 of the previous study) inflates both sides alike. The line-level files
are `outputs/s261/cg/*_annot.txt` (gitignored).

### 4.2 The probe corpus and the cells the issue names (pinned instructions)

| cell (budget) | verdicts | instructions × | decisions |
|---|---|---:|---|
| the 25 probe cells that never feed the engine | same | 0.9989 – 1.0003 | same |
| `pete2/c7idw_s` (2,000) | unknown / unknown | **1.105** | 79,299 → 89,243 |
| `pete2/f7b` (2,000) | unknown / unknown | 0.954 | 65,977 → 64,682 |
| `pete2/c6n` (2,000) | unknown / unknown | 0.817 | 60,594 → 59,912 |
| `vlsat3_f30` (3,000), `vlsat3_c60` (3,000) | unknown / unknown | 1.000 | same |

`smt_probe_ab.sh` over the 28 cells: geomean 0.9947; over the three
`pete2` cells, 0.955. With `NIXIE_DL_ANY_ENDPOINT=1`, 1,000 conflicts, one
trajectory each (the seed is inert):

| knob on | verdicts | conflicts | instructions × |
|---|---|---:|---:|
| `pp-invariant` | unsat / unsat | 284 → 263 | 0.841 |
| `dlx-pc`, `dlx-dmem`, `dlx-regfile` | unknown / unknown | 1,000 / 1,000 | 0.817 / 0.813 / 0.897 |
| `base_sat_16` (= the store chain 16) | sat / sat | 735 → 486 | **0.540** |
| `rep_sat_16`, `base_sat_24`, `rep_sat_24` | unknown / unknown | 1,000 / 1,000 | 0.691 / 0.675 / 0.839 |
| `alias_sat_16` | unsat / unsat | 182 → 156 | 1.037 |

Geomean 0.754 over the ten; the five default-path cells, 0.9705.

### 4.3 Whole logics under a budget (2,000 conflicts; `abv.py`)

| logic, knob | cells | verdicts moved | z3 disagreements (A / B) | same trajectory | moved |
|---|---:|---:|---:|---|---|
| QF_UFIDL | 628 | 5, all gains | **0 / 0** (506 decisive) | 229 cells, ins ×0.999 | 399 cells, conf ×0.988, dec ×0.996, ins ×**0.823** (314 cheaper, 84 dearer) |
| QF_IDL (first 400) | 400 | 0 | **0 / 0** (89 decisive) | 395 cells, ins ×0.993 | 5 cells, within ±1 % |
| QF_AUFLIA, knob on (first 350) | 350 | 0 | **0 / 0** (350 decisive, 334 agree) | 324 cells, ins ×0.995 | 26 cells, ins ×0.862 (19 cheaper, 7 dearer) |

The five moved QF_UFIDL cells are decided here inside the budget and
`unknown` on `main`, each agreeing with z3: `5s` and `ooo.tag12` `unsat`
(1,527 and 1,951 conflicts), `sorted_list_insert_noalloc4`/`8` and `OOO7`
`sat`. No cell is lost. The QF_IDL set is inert by construction: the dense
core decides it, and the engine runs in the backstop alone.

**Per family, the moved QF_UFIDL cells** (cells, instruction geomean):
`pete2` 210 ×0.805 (183 cheaper, 27 dearer), `uclid` 35 ×0.692, `pete` 22
×0.714, `ibm_cache` 27 ×0.974, `vhard` 19 ×1.195, `RDS` 19 ×0.843,
`bakery` 18 ×0.868, `uclid2` 13 ×0.622, `OOO` 9 ×0.991, `BRP` 9 ×0.918,
`pete3` 6 ×0.827, `DLX` 6 ×0.940. Decided and moved: `unsat` 29 cells
×0.829, `sat` 76 cells ×0.963. The knob-on families that feed the engine:
`cvc` and `storecomm`, 23 moved ×0.857, 31 identical ×0.954.

**What moves and what does not.** The explanation is now another
cycle's: the clause the SAT core learns from a seeded conflict can name
other atoms than `main`'s full run named, and the search diverges from
the next decision. Where it does not diverge – no DL conflict on the cell,
or the same cycle found by both – the engine's saving is all there is,
×0.95–1.00. Where it diverges, the trajectory is another search, and its
cost is the search's: cheaper on most families, dearer on `vhard` and on
`c7idw_s` at 2,000 conflicts. The explanation's size is not what differs:
the dumped theory conflicts of a knob-on `storecomm` cell (where both sides
find the same cycle) name the same atoms and the same sizes.

## 5. What the first measurement said, and what it was

The first candidate had every test green and cost ×1.59 on
`storecomm_invalid_t1_np_nf_ni_00050_007` with **every counter identical**
(534 G → 850 G at 500 conflicts), and ×1.15–1.29 on the `pete2` and `vhard`
cells whose trajectory did not move. The dumped theory conflicts were the
same atoms, the same sizes. A full call graph on the `perf` binaries said
it in one line: `Spfa::run` was called 123,829 times in 50 conflicts and
`repair_cycle` 123,829 times. `run` read "the detector found nothing" as
"the forest closed nothing" and repaired on every consistent full run – a
`relax_all` pass and a `find` pass over every edge, on every full check
after a pop, on the cells with many of them. `BellmanFord::run` had the
same shape. The fix is the `match` of §1; the pin is the `repairs` count
of `a_reported_cycle_is_a_closed_negative_walk`, which fails on the bug.
After it, the same cell is 534 G → 514 G, and every number of §4 was taken
again on the rebuilt binary. The first candidate's numbers are kept in
`outputs/s261/buggy/`.

## 6. Not done

- A preference among cycles. The seeded forest has one loop above the
  flagged node; a shorter cycle through the new edge may exist and is not
  looked for. Which cycle makes the better clause is not measured beyond
  the families of §4.3.
- The multi-source run's forest. On real graphs the chain from the flagged
  node can end at an unimproved node – every node is a seed there – which
  no random graph of ≤ 9 nodes produced; the repair covers it, and no
  profile of the final binary shows it running. A shaped case that reaches
  it on purpose would pin that path end to end.
- `NIXIE_SAT_SEED` on the SMT path (§3): #294.
- Walls on a quiet box: the box ran at a load of 85–133 from other sessions
  for the whole day; no wall here is evidence.

## 7. Gates

* `just verify`: green on this tree – build, clippy with warnings denied, the
  dead-code check, fmt, doc, every gate script, the `no_std` check and smoke,
  both wasm profiles, member-check – on `2ad3f945` with `main`'s four broken
  intra-doc links and unledgered recursion patched beside it, and again on
  `9e1a6020` after #293 fixed both and the patch was dropped.
* `just test` on `9e1a6020` plus the change: **10,880 run, 10,879 passed (8
  slow), 1 timed out**, 21 skipped, at a load of 88–119; the one is
  `nixie-theories::integration bv_division_semantics::wide_widths_match_the_reference`,
  which passes alone on this tree in 166 s. An earlier whole run at a load of
  110–160 failed two wall-clock pins the engine never reaches
  (`qfidl_dl_regressions::qfidl_qlock_11_base_is_unsat`, a 20 s budget –
  both binaries answer `unsat` at identical counters in 17–22 s at that
  load – and `pdr::tests::houdini_init_seeding_proves_jointly_inductive_system_safe`,
  a 5 s budget, which on `main`'s own test binary passed once and failed
  once in a row at a load of 155); each passes in this run.
* `just test-doc`: green. `just fuzz-smoke`: green, ten targets, no crash.
* `run_gate.sh`: PASS against `main`'s binary (conflicts 1.000, decisions
  1.000, n = 9) and against the pinned baseline `750bab4b` (0.729 / 0.825 –
  the figures of `53fdc9fc`; no gate cell reaches the engine).
  `paired_instructions.sh` against `main`, `GATE_CAP=600`: 12 cells, every
  conflict pair identical, geomean 1.0000.
* `smt_probe_ab.sh` against `main`, `EXPECT_TRAJECTORY_SHIFT=1`: 28 cells,
  verdicts identical, instructions 0.9947 (§4.2).
* The whole-logic paired A/Bs of §4.3: 1,378 cells, 0 disagreements with z3
  on either arm.
* `bench_diff.py`, the 270-cell sample with model validation, z3 4.16.0,
  under a 60 s cap: `main` 199 solved, 199 agree, **0 disagreements**, 91
  of 91 models valid (10 emissions failed at the cap); this tree 199 solved,
  199 agree, **0 disagreements**, 93 of 93 valid (7 failed). The failures
  are the cap's, at a load of 60–130; the same cells fail in both arms.
* `just emrep-check` is red on `main`'s six tracked files with em dashes
  (five studies and `bench/tla_parity/LevelDump.java`); none is this
  step's, and `just verify` does not run it.

## 8. Artifacts (dev box, gitignored, `outputs/s261/`)

`seeds.py` (the ten-seed paired runner; `seeds_{default,knob}.tsv` – one
trajectory each, §3), `abv.py` + `absum.py` (the whole-logic paired A/B and
its summary; `ab_{ufidl,idl,auflia_on}.tsv`,
`z3_{ufidl,idl,auflia}.tsv`), `cg.sh` and `cg/*.cgout`, `cg/*_annot.txt`
(the callgrind toggles and their line-level readings), `cg_full.sh` (the
full call graphs that found §5), `dump_sizes.sh` and `dump/` (the dumped
theory conflicts), `remeasure.sh`, `smt_probe_ab.log`, `verify.log`,
`test*.log`, `gate_*.log`, `bench_diff/` and `bench_diff_cycle/`;
`buggy/`, the first candidate's numbers. Binaries: `bin/nixie-main-2ad3f945`
and `bin/nixie-cycle` (release), `bin/nixie-perf-main` and
`bin/nixie-perf-cycle` (the `perf` profile, 268 MB each – delete when done).
