# The `NIXIE_DL_ANY_ENDPOINT` A/B on all of QF_AUFLIA (#246): sound everywhere, a search win on the satisfiable cells, and a cost loss on both sides

Measured 2026-12-19. `main` at `e0d3db4f` (the handoff
[`2026-12-19-perf-backlog-four-rows.md`](../handoffs/2026-12-19-perf-backlog-four-rows.md)),
built as `outputs/s246/bin/nixie-head-e0d3db4f`; identical on the counters, both
arms, to `outputs/s215/bin/nixie-s147b` (fixture 735 / 73,133 on, 1,045 / 290,135
off; `pp-invariant` 284 / 92), and the solver source between the knob's commit
and `main` differs by comments only outside the certification log. It answers
the handoff's first "next": whether the knob becomes the default.

**It does not.** Three findings, each measured, none inferable from the
counters the knob was landed on.

1. **Sound on the whole logic.** 1,303 cells, z3 4.16.0 as the oracle on all:
   0 disagreements in either arm; 482 of 482 `sat` models of the on-arm
   validated assertion by assertion.
2. **The search splits by satisfiability.** On 479 `sat` cells decisions fall
   79 % (330 of them halved or better, none doubled). On 757 `unsat` cells
   conflicts rise 70 % and decisions more than double on 103 of the 280 where
   the engine engages at all.
3. **In instructions it loses on both sides.** Pinned retired instructions on
   the 18 largest `sat` cells: 2,803 G → 4,515 G (× 1.61) for 8× fewer
   decisions. On 21 `unsat` "valid" cells: geomean × 7.7, up to × 77. On the
   store chains the knob was landed for: decisions ÷ 4–16, instructions × 0.97
   to × 0.21.

The box ran at load 24–48 on 20 cores throughout; **no wall clock below is
evidence.** Verdicts of cells that finish, the solver's counters, and retired
instructions pinned to one P-core are deterministic: under the same flags
every count repeated here did so to the digit (the controls twice;
`base_sat_16`, `base_sat_24` and `rep_sat_16` in two passes). A
`--memory-limit` moves a count by about 1 % (`pp-invariant` 0.936 G with,
0.949 G without), and the tables say which pass they come from.

Artifacts (dev box, gitignored), under `outputs/s246/`: `ab.py` (whole-logic
A/B), `oracle.py`, `summarize.py`, `pinned.py`, `ab2.py`, `conflicts.py`,
`dlcensus.py`, `gen_distinct.py`; data `auflia60.tsv`, `auflia_z3.tsv`,
`controls_pinned.tsv`, `sample_pinned.tsv`, `chains_pinned.tsv`,
`softreset_pinned.tsv`, `on_sat_models.tsv`, `smt_probe_ab.log`; binaries
`bin/` (`nixie-head-e0d3db4f`, `nixie-diag`, `nixie-soft`, wrappers `off`,
`on`, `soft-on`); patches `expA_probe_not_skipped.patch`,
`softreset_prototype.patch`. Branch `perf/dl-any-endpoint-probe` holds the two
experiments, each labelled not for landing.

## 1. Method

One binary, both arms through the environment (the CLI's `from_env`): the
default path is `main`'s to the counter. Per cell the two arms ran back to back
on one worker, order alternated, `--timeout 60 --memory-limit 5000`. z3 ran
once per cell. Cells the cap left open were re-run under a **conflict budget**
(`--conflict-limit 250000`), which is deterministic where a clock is not. Cost
is retired instructions: `taskset -c 6 perf stat -e cpu_core/instructions/u`
(`perf stat` counting is allowed on this box; `perf record` sampling is not –
`perf_event_paranoid=2` – so there is no profile here, and §6 says what is
inferred).

The whole-logic counters were read with `RUST_LOG` off. What the engine does
was counted with a diagnostic build (`bin/nixie-diag`, one `tracing` line per
engine check under target `nixie_dl`; trajectory-identical to `main`'s on the
fixture and `pp-invariant`). What CDCL learns was read from the existing
`nixie-conflict` trace (`path, level, learnt_len, props, backjump, trail`).

## 2. Soundness

| | off | on |
|---|---:|---:|
| `sat` (z3 `sat`) | 479 | 482 |
| `unsat` (z3 `unsat`) | 757 | 757 |
| `unknown` | 67 | 64 |
| a decisive verdict against z3's | **0** | **0** |

z3 decided all 1,303 (760 `unsat`, 543 `sat`). No cell flips. The four the
60 s cap moved are all near the cap, and the budget settles them:

| cell | off, 60 s | off, budget | on, 60 s | on, budget |
|---|---|---|---|---|
| `storeinv_invalid_t1_pp_sf_ai_00008_001` | `sat` 25,387 c / 4.03 M d | – | `unknown` | **`sat` 18,892 c / 0.56 M d** |
| `storecomm_invalid_t{1,3}_pp_nf_ai_00030_{003,005,007}` | `unknown` | **`sat` 22.1–22.5 K c / 21.3–21.6 M d** | `sat` 7.2–18.9 K c | – |

So: **0 lost, 0 gained, 0 flipped.** The three "gains" are the same verdict
for 100× fewer decisions; the one "loss" solves with fewer conflicts and 7×
fewer decisions, and its run costs 3.2× the instructions (§4), which under
this load was past the cap.

Models: every on-arm `sat` (482) re-run with `get-model` and checked with z3
(`outputs/s215/check_model.py`): 482 valid. One first printed `REJECTED` –
`smt6416286979991758948`, whose model is empty; the validator turned it into
`(assert (and))`, a z3 parse error it scored as a rejection. Identical in the
off arm; the validator is fixed (an empty model asserts `true`).

The project's standing probe corpus (`bench/perf_gate/smt_probe_ab.sh`, 25
cells): verdicts identical in both arms, **counters bit-identical and
instructions 1.000 ± 0.003 on every non-QF_AUFLIA cell** (QF_LIA, QF_NIA,
QF_UF, QF_ANIA, QF_UFLIA, QF_UFIDL, QF_IDL). The knob is inert outside its
declared logic.

## 3. The search, by satisfiability (whole logic, counters)

| verdict | cells | decisions | conflicts | identical trajectory | halved or better | more than doubled |
|---|---:|---|---|---:|---:|---:|
| `sat` | 479 | 260.5 M → 53.4 M (**−79 %**) | 916 K → 885 K (−3 %) | 45 | **330** | **0** |
| `unsat` | 757 | 7.5 M → 8.7 M (+16 %) | 162 K → 277 K (**+70 %**) | 477 | 45 | **103** |

Over both: decisions −76.8 %, conflicts +7.7 % – the number the knob was
landed on, and it hides the split, because the `sat` cells carry the decisions.

By family (in these benchmarks' naming the `_invalid_` twins are satisfiable
and the plain ones are their unsatisfiable "valid" twins, as z3's verdicts
show):

| family | n | decisions off → on |
|---|---:|---|
| `swap_t1_pp_sf_ai` | 45 | 126 K → 1.42 M (**+1,021 %**) |
| `swap_t3_pp_sf_ai` | 32 | 81 K → 829 K (+927 %) |
| `swap_t3_pp_nf_ai` | 34 | 113 K → 650 K (+478 %) |
| `swap_t1_pp_nf_ai` | 42 | 92 K → 390 K (+325 %) |
| `storecomm_t1_pp_sf_ai` | 28 | 96 K → 257 K (+169 %) |
| `storeinv_t1_pp_nf_ai` | 7 | 7.7 K → 23.9 K (+212 %) |
| `swap_invalid_*` (4 families) | 149 | **−80 %** each |
| `storecomm_invalid_t1_np_nf_ni` | 27 | 13.1 M → 1.3 M (−90 %) |
| `storecomm_invalid_t1_pp_nf_ai` | 28 | 63.2 M → 8.8 M (−86 %) |

## 4. Cost, in instructions (pinned, deterministic)

**The controls the handoff named** (`controls_pinned.tsv`, two repeats each,
identical to the digit; `--memory-limit 5000`):

| cell | off | on | on / off |
|---|---:|---:|---:|
| `dlx-dmem` | 19.78 G | 17.42 G | 0.881 |
| `dlx-pc` | 45.18 G | 46.92 G | 1.038 |
| `dlx-regfile` | 18.53 G | 20.04 G | 1.081 |
| `pp-invariant` | 0.250 G | 0.936 G | **3.735** |
| `pp-pc-s2i` | 0.007 G | 0.007 G | 1.00 |
| `pp-dmem`, `pp-regfile`, `pp-TakenBranch-s2e` | `unknown` at 120 s | `unknown` at 120 s | – |

**The store chains** (`chains_pinned.tsv`, no memory limit):

| chain | off | on | instructions | decisions |
|---|---:|---:|---:|---:|
| `base_sat_16` | 5.57 G | 4.64 G | 0.83 | 0.25 |
| `base_sat_24` | 97.3 G | 100.1 G | **0.97** | **0.16** |
| `rep_sat_16` | 12.1 G | 7.83 G | 0.65 | 0.20 |
| `rep_sat_24` | 206.8 G | 44.1 G | 0.21 | 0.06 |
| `base_unsat_16` | 0.067 G | 0.068 G | 0.98 | 1.0 |

**A structured sample** (`sample_pinned.tsv`, `--memory-limit 5000`): the
three largest cells (by off-arm decisions) of each regressing family and the
two largest of each gaining one, plus the two near-cap cells of §2 – 39 cells.

| | cells | instructions geomean on / off | total instructions | decisions |
|---|---:|---|---|---|
| `unsat`, valid twins | 21 | **7.67** (0.60 – 76.9); 18 above 1.1, 13 above 3 | 19.1 G → 432.3 G | 238 K → 1.50 M |
| `sat`, invalid twins | 18 | **1.30** (0.33 – 3.24); 11 above 1.1, 6 at or below 0.9 | **2,803 G → 4,515 G (× 1.61)** | 93.5 M → 11.5 M |

The worst cells:

| cell | off | on | on / off |
|---|---:|---:|---:|
| `swap_t1_pp_sf_ai_00010_009` | 0.72 G | 55.2 G | **76.9** |
| `swap_t3_pp_sf_ai_00010_001` | 1.09 G | 73.0 G | 66.9 |
| `swap_t1_pp_sf_ai_00010_002` | 2.68 G | 86.0 G | 32.1 |
| `storecomm_invalid_t1_np_sf_ni` (largest) | 96.8 G | 296.6 G | 3.06 |
| `storeinv_invalid_t1_pp_sf_ai_00008_001` | 292 G | 945 G | 3.24 |

The project's probe corpus: geomean **0.921 over 25 cells**; its QF_AUFLIA
array cells range 0.346 (`storecomm_invalid_t1_np_nf_ni_00010_002`) to 1.596
(`…_00020_001`, 26.3 G → 41.9 G for 359 K → 58 K decisions).

## 5. Why the unsatisfiable twins regress: what the engine's conflicts teach

`pp-invariant` has no comparison atom of its own: no `<`, `≤`, `>` or `≥`,
no `distinct`, no syntactic disequality – 44 equalities of an `Int` term to a
numeral, 214 `ite`s over `Int` and 8 `select`s. The 2-variable order atoms
the engine sees are all minted by the solver. Which minting path exactly was
not traced; the candidates are the `ite` expansions' term equalities under both
polarities, through arithmetic's own disequality handling (the previous study,
§5: "the order atoms come from arithmetic's own disequality handling"). With
the knob on the engine itself raises **158 of the 283** conflicts there (608
of 735 on the chain, 707 of 2,784 on `dlx-dmem`): the trajectory moves through
the engine, not around it.

What CDCL learns from them (`conflicts.py`, `nixie-conflict` lines):

| `pp-invariant` | off | on |
|---|---:|---:|
| conflicts | 91 | 283 |
| at the final check | 9 | 8 |
| at assignment, theory | 63 | 253 (158 engine) |
| mean learned length, theory-assign | 4.1 | 2.6 |
| learned lengths, theory-assign | mostly 3–4 | **unit 28, binary 135** |
| units that backjump to level 0 | 2 | **28** |

The engine's cycle conflicts yield *pairwise order-consistency* clauses – "not
both `b < c` and `c < a`" – one pair at a time. That is transitivity, which
CDCL can only enumerate, in place of the fewer and broader clauses the late
final-check conflicts produced; each of the 28 units discards the whole search
above level 0 for one fact. On the store chains the same small early clauses
are exactly what prunes the search (290 K → 73 K decisions): there the order
constraints are the obstacle, on a processor-invariant proof they are
incidental. It is a trade-off of the engine's **conflict-only** integration,
and the signature says those units should have been **propagations**: the
codebase withholds them on the general path by design ("the closure stays a
conflict engine only, so mixed problems keep their clause budget",
`combine.rs`, `feed_dense_edges`), and the sparse engine has no occurrence
lists at all.

**The skipped probe is not it.** After a fed 2-variable atom the engine's
`Consistent` suppresses the simplex's cheap crossed-bound probe
(`constraints.rs`, `dl_exact`). Experiment A (`expA_probe_not_skipped.patch`)
runs the probe regardless under the knob: **identical to the knob-on
trajectory to the counter on all eight cells** (`pp-invariant`, the fixture,
`base_sat_24`, `rep_sat_16`, `rep_sat_24`, `dlx-dmem`, `dlx-pc`,
`dlx-regfile`). And that
is by construction, not coincidence: every atom keeps its own slack row, so
the only column whose bounds can have crossed right after a fed atom is that
atom's own, and a crossing there is a complementary difference atom on the
same row – a 2-edge negative cycle the engine reports itself. The probe, which
does not pivot, cannot see after a fed atom anything the engine misses.

## 6. Why it costs: the engine's bill

A census of the sparse engine's checks in one run (`bin/nixie-diag`,
`dlcensus.py`, knob on):

| cell | conflicts | seeded checks | **full checks** | new-var | stale | cycle-explain | nodes at a full check |
|---|---:|---:|---:|---:|---:|---:|---|
| `swap_t1_pp_sf_ai_00010_009` (× 77) | 11,440 | 480,763 | **26,158** | 12,551 | 8,572 | 5,034 | 103 mean |
| `storeinv_invalid_…_00008_001` (lost at 60 s) | 18,892 | 3,011,721 | **86,089** | 55,511 | 17,803 | 12,736 | 195 |
| `storecomm_invalid_t1_np_nf_ni_00030_001` | 1,676 | 3,285,963 | **1,519,215** | 1,517,532 | 4 | 1,676 | 523 |
| `pp-invariant` | 284 | 25,972 | 3,095 | 2,707 | 223 | 156 | 74 |
| store chain 16 | 735 | 127,081 | 6,720 | 5,452 | 613 | 601 | 52 |

Three sources, each in the code:

1. **`new-var`** – `add_constraint_inc` forces a full multi-source SPFA when an
   endpoint has no cached distance. The terms are few (≤ 134 nodes on the
   × 77 cell) yet it fires 12,551 times, because every backtrack to level 0
   runs `TheoryManager::on_backtrack`'s congruence-loss backstop
   (`theory_manager.rs`, `resync_theory_state`), which resets every theory, and
   `DiffLogicSolver::reset` wipes the graph's vocabulary
   (`ConstraintGraph::reset` is `*self = Self::new(..)`). The replay then finds
   every endpoint new, and each pays a full check – consistent with ~19 resyncs
   re-interning ~141 nodes each on `pp-invariant` (2,707) and ~94 × 134 on the
   × 77 cell (12,551); the resyncs were not counted directly.
2. **`stale`** – every `pop` sets `distances_valid = false`, so the first edge
   after every backtrack is a full check.
3. **`cycle-explain`** – a seeded run that finds a cycle cannot explain it and
   re-runs the full SPFA: one per engine conflict.

**The soft reset, measured** (`softreset_prototype.patch`: `reset` keeps the
vocabulary with `ConstraintGraph::clear`, drops every constraint, distance and
bookmark as before; the first edge after it has no distance and takes the full
check path, so the potentials are re-established as they were):

| cell | full checks | instructions | trajectory |
|---|---|---|---|
| `storecomm_invalid_t1_np_nf_ni_00030_001` | 1,519,215 → **4,264** | 398 G → **217 G** (off: 233 G) | identical (1,676 c / 163,538 d) |
| `pp-invariant` | 3,095 → 539 | 0.949 G → 0.901 G | identical |
| store chain 16 | 6,720 → 1,164 | 4.64 G → 3.62 G | 735 → 571 c |
| store chain 24 | – | 100.1 G → 55.5 G | 4,823 → 3,494 c |
| `swap_t1_pp_sf_ai_00010_009` (× 77) | 26,158 → 13,743 | 55.2 G → **58.5 G** | 11,440 → 10,428 c |
| `storeinv_invalid_…_00008_001` | 86,089 → 31,647 | 945 G → 956 G | ≈ same |
| `dlx-pc` | – | 46.9 G → **86.4 G** | 5,079 → 7,226 c |
| `dlx-dmem` | – | 17.4 G → 23.8 G | 2,784 → 3,836 c |

Two readings.

- **Where the trajectory is unchanged the saving is exact.** On the one cell
  where it is, 1,514,951 fewer full checks bought 181.2 G: **≈ 0.12 M
  instructions per full check**, net of the seeded check that replaced it
  (3.29 M → 4.80 M seeded), on a graph of 523–995 nodes; and the on-arm fell
  below the off-arm (× 1.71 → × 0.93). On the large satisfiable cells the
  resync's full checks *are* the engine's bill.
- **It is a heuristic change wearing a cost change's clothes.** Node numbering
  differs, so which cycle is explained differs: better on the chains, worse on
  `dlx-pc`. And on the × 77 cell, where there are only 26 K full checks (~3 G
  at that rate) against 480 K seeded ones, removing half of them bought
  nothing.

**What remains on the conflict-dense cells is inferred, not profiled** (no
sampling on this box): on `swap_t1_pp_sf_ai_00010_009` the off-arm spends
0.72 G on 16 K decisions (~45 K each); the on-arm's 176 K decisions at that
rate is ~8 G, its 26 K full checks ~3 G; the other ~44 G of 55 G is 480 K
seeded checks, **≈ 90 K instructions each**. Each seeded check allocates and
zeroes three `Vec`s of the graph's size before relaxing with `Rational64`
arithmetic (`Spfa::seed_from`: `parent_edge`, `in_queue`, `count`), so its cost
is O(nodes) allocated plus O(affected) relaxed, and the on-arm runs ~2.7
seeded checks per decision.

## 7. A bare `distinct` never reaches the engine

The handoff asked for "a large `distinct`". `gen_distinct.py N`: N `Int`
constants, `distinct`, boxed to exactly N values, with reads so the goal is a
general mix. **Identical counters in both arms at N = 12, 24, 48, 96, 192 and
384** (0 conflicts; `unknown` from N = 96, in a few seconds and after 64
rounds – not the clock; what ends it was not traced). A permutation is
settled by propagation before any order atom is asserted, so the clique the
code's comment warns about ("quadratic checks over a quadratically growing
tableau") is not where the cost is realised. It is realised by order-heavy
searches with many conflicts and many level-0 backtracks – §6's cells.

## 8. Not done

- **Walls on a quiet box.** None was available (load 24–48 all day). Every
  wall above is context only. The paired walls the handoff asked for remain
  due, and §4 predicts what they will show.
- **The 63 `unknown`/`unknown` cells** (by z3: 60 `sat`, mostly
  `storecomm_invalid_*`, `pipeline-invalid` among them; 3 `unsat`: `pp-dmem`,
  `pp-regfile`, `pp-TakenBranch-s2e`). A 1 M-conflict budget was started and
  stopped: its
  first six cells had not finished after 29 minutes on a loaded box. Whether
  the knob adds coverage there is not established; it cannot rescue the
  default.
- **A profile.** `perf record` needs a lower `perf_event_paranoid` than this
  box allows; §6's per-seeded-check cost is by subtraction. **Profiled the
  same day, with callgrind** –
  [`2026-12-19-dl-engine-profiled-and-relaxed.md`](2026-12-19-dl-engine-profiled-and-relaxed.md):
  that cost is the relaxation's rational arithmetic, not the scratch `Vec`s
  §6 ends with.
- `pp-dmem`, `pp-regfile`, `pp-TakenBranch-s2e` beyond 120 s.

## 9. What a next version needs, in order

The knob stays off. Nothing in §2–§7 says the idea is wrong: on satisfiable
cells the search is 8× smaller. What is wrong is its price and its behaviour on
proofs, and both are concrete.

1. **The resync's full checks.** Keep the sparse engine's vocabulary across
   `resync_theory_state` – as a distinct operation from a reset that may follow
   a recycled term manager, not by changing `reset` globally (§6's prototype is
   the measurement, not the landing shape). Then re-measure the trajectories it
   moves; `dlx-pc` is the control.
2. **The seeded check's fixed cost.** Allocate `parent_edge`, `in_queue`,
   `count` once per graph size and clear only what the run touched; then look at
   the `Rational64` relaxation. This is on the **default** path of QF_IDL,
   QF_UFIDL and QF_RDL, so it wants the perf gate and a differential whatever
   the knob does. **Done the same day, in reverse order** –
   [`2026-12-19-dl-engine-profiled-and-relaxed.md`](2026-12-19-dl-engine-profiled-and-relaxed.md):
   the `Vec`s are 0.5 % of a run, the relaxation's `Ratio<i64>` arithmetic is
   37–39 % of the engine, and its integer path lands with every counter
   identical.
3. **The stale check after every pop.** Trail the potentials per level so a pop
   restores them; and explain a cycle from the seeded run's own path instead of
   a full SPFA.
4. **Propagation, not conflict, on the general path.** The 28 units and 135
   binaries of `pp-invariant` are facts a propagating difference engine would
   have asserted before any decision. It is a feature, with the clause-budget
   question the code already records.
5. **Until then, an opt-in for a consumer whose goals have the shape.** The
   store chains of #158 (§4: `rep_sat_24` × 0.21, `rep_sat_16` × 0.65) are
   where it pays today.
