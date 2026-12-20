# Handoff – `NIXIE_DL_ANY_ENDPOINT` measured on all of QF_AUFLIA (#246): the knob stays off, and why it costs what it costs

**Handoff** – 2026-12-19, on `main` @ `e0d3db4f`. It continues
[`2026-12-19-perf-backlog-four-rows.md`](2026-12-19-perf-backlog-four-rows.md)
(its first "next"), and records
[`../studies/2026-12-19-dl-any-endpoint-whole-logic.md`](../studies/2026-12-19-dl-any-endpoint-whole-logic.md).
Rows worked: #246 (answered), #147 (its price found). Rows not touched: #145,
#148, #158, #235, the rest of #215. Issues opened: none that day; the follow-ups are #260–#264, numbered in
[`2026-12-19-dl-engine-relaxation.md`](2026-12-19-dl-engine-relaxation.md).

## Read this first

Five things cost the most to learn today.

1. **The counters a change is landed on are not its cost.** The knob was
   landed on decisions (4–8× lower). In retired instructions it is flat on
   its own cells (`base_sat_24`: decisions × 0.16, instructions × 0.97) and
   × 1.6 in total on the 18 largest satisfiable cells of the logic. A search
   change is measured in pinned instructions over the cells that moved, or it
   is not measured.
2. **A verdict near a time cap is not a verdict.** Under load, a 60 s cap
   showed one cell lost and three gained. Under `--conflict-limit 250000`
   (deterministic) it was 0 / 0 / 0: the "loss" solves with fewer conflicts
   and 7× fewer decisions, the "gains" solve in the off-arm too, for 100×
   more decisions. Use the budget; the clock only lies quietly.
3. **`perf stat` counts on this box; `perf record` does not**
   (`perf_event_paranoid=2`, no root). To attribute a cost, find a pair of
   runs with an identical trajectory and different work, and divide.
4. **The sparse difference engine's full checks have three sources, and the
   largest is the level-0 resync.** `TheoryManager::on_backtrack`'s
   backstop resets every theory; `DiffLogicSolver::reset` wipes the graph's
   vocabulary; the replay finds every endpoint new, and each pays a full
   SPFA. One cell ran 1,519,215 of them.
5. **`pkill -f PATTERN` matches the shell that runs it.** It killed mine.
   Kill by PID from a `ps | grep '[p]attern'` list.

## The answer

**#246: the knob does not become the default.** Sound on all 1,303 cells (0
disagreements with z3 in either arm, 482 of 482 models valid, the project's
probe corpus bit-identical outside QF_AUFLIA). But in instructions it loses on
both sides of the satisfiability split: on the `unsat` "valid" twins, geomean
× 7.7 and up to × 77; on the `sat` "invalid" twins, where decisions fall
79 %, × 1.6 in total. The study's §4 has the tables; `agent/memory/guides/
environment.md`'s row is right as it stands (off), and the knob's own doc
comment in `nixie-solver/src/knobs.rs` still gives only `pp-invariant`'s
conflicts as its reason – it should carry the instruction ratios.

## Per row

**#246 – the whole-logic A/B.** Done, except the walls on a quiet box (§8 of
the study). The 63 cells neither arm decides were not settled: a 1 M-conflict
budget did not finish its first six cells in 29 minutes under load, and was
stopped. That cannot rescue the default; it is a coverage question for a
consumer that opts in.

**#147 – the "budgeted feasibility check in its cheapest form" has a price.**
Three parts of it, each counted on a diagnostic build (the study's §6):

- the resync's full checks (`new-var`). A one-line prototype that keeps the
  vocabulary across `reset` removes them (1,519,215 → 4,264 on one cell) and,
  where the trajectory is unchanged, buys exactly 0.12 M instructions per
  check – and takes that cell below the off-arm. But it renumbers nodes, so it
  moves other trajectories both ways (`dlx-pc` 5,079 → 7,226 conflicts, × 0.54
  in instructions). Not landed; `softreset_prototype.patch`.
- the per-edge seeded check: ≈ 90 K instructions each by subtraction on the
  conflict-dense cells, where the full checks are few. Each call allocates
  three `Vec`s of the graph's size. **This is on the default path of QF_IDL,
  QF_UFIDL and QF_RDL**, whatever the knob does.
- the stale check after every pop, and the full check per conflict.

And the search trade-off: on the unsatisfiable twins the engine's early
cycle conflicts teach pairwise order clauses (on `pp-invariant`: 28 units, all
backjumping to level 0, and 135 binaries), in place of the broader late ones.
The skipped crossed-bound probe is **not** the cause: experiment A
(`expA_probe_not_skipped.patch`) is identical to the counter on eight cells,
and is so by construction.

**#158, #145, #148, #235 – not touched.** Their entries in the previous
handoff stand.

## What landed

Nothing in the solver. Two experiments are on the branch
`perf/dl-any-endpoint-probe` (pushed), each committed as `wip` and labelled
not for landing; `main` is unchanged by them. Docs: the study and this page.

## Gates

None due: docs only. On this branch: `cargo deny check bans`, `clock-gate`,
`env-gate`, `doc-gate`, `manifest-gate`, `unsafe-gate`, run before landing
(the bar's §1.5). No suite was due: no solving path changed.

## Artifacts (dev box, gitignored, `outputs/s246/`)

* `ab.py BIN KNOB CAP MEM JOBS LIST OUT` – the whole-logic paired A/B, arms
  back to back per cell, order alternated, resumable; `AB_CONFLICT_LIMIT=N`
  in the environment adds a budget. `oracle.py` – z3 per cell.
  `summarize.py AB.tsv Z3.tsv` – the verdict matrix, soundness, gains and
  losses, counter deltas, by family.
* `pinned.py` / `ab2.py` – pinned instruction counts (one binary both arms /
  two wrappers); `conflicts.py BIN FILE ON` – what CDCL learns per path;
  `dlcensus.py FILE` (`DLBIN=` to choose the binary) – the engine's checks.
* Data: `auflia60.tsv`, `auflia_z3.tsv`, `controls_pinned.tsv`,
  `sample_pinned.tsv`, `chains_pinned.tsv`, `softreset_pinned.tsv`,
  `on_sat_models.tsv`, `smt_probe_ab.log`. Binaries: `bin/nixie-head-e0d3db4f`
  (`main`), `bin/nixie-diag` (trajectory-identical, trace lines under
  `nixie_dl`), `bin/nixie-soft` (the prototype). Target dir
  `/media/data/proj/nixie-target-246` (own; not the previous handoff's).
* `outputs/s215/check_model.py` is fixed for an empty model (it asserted
  `(and)`, a z3 parse error it scored as a rejection).

## Corrections made during the day

The first model validation printed one `REJECTED`: a validator bug on an
empty model, identical in both arms. The study's first draft put a `HEAD`
number in the prototype's table and said every count had repeated twice; both
are corrected in it. An earlier reading of mine – that the full checks were
most of the engine's bill – held on the large `sat` cells and was wrong on the
conflict-dense ones, where the seeded checks are.

## Next, in order

1. **The engine's fixed costs, on the default path** (QF_IDL, QF_UFIDL,
   QF_RDL): allocate `Spfa::seed_from`'s three scratch `Vec`s once per graph
   size and clear only what the run touched; then the `Rational64`
   relaxation. Measure with `dlcensus.py` and pinned instructions on the
   QF_IDL / QF_UFIDL cells of `smt_probe_cells.txt`; gate as a solving-path
   change. **Done the same day** –
   [`2026-12-19-dl-engine-relaxation.md`](2026-12-19-dl-engine-relaxation.md):
   the `Vec`s are 0.5 % of a run; the cost was the relaxation's rational
   arithmetic, and its integer path landed with every counter identical.
2. **The resync's vocabulary**, as an operation distinct from a reset (a
   reset may follow a recycled term manager), with `dlx-pc` as the control for
   the trajectories it moves. **#263.**
3. **Propagation on the general path** – the design the `pp-invariant`
   signature asks for; the clause-budget question is recorded in the code.
   Recorded on #147 (comment of 2026-12-20).
4. **Walls on a quiet box** for the knob, and the 63 undecided cells under a
   budget that finishes – for an opt-in consumer whose goals have the
   store-chain shape of #158 (`rep_sat_24` × 0.21), not for the default. Under
   #246.
5. The previous handoff's items 2–5: #148's design question, #158's lemma
   count, #235, the rest of #215.
