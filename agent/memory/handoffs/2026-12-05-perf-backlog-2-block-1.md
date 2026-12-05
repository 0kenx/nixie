# Handoff – the second performance backlog, first landing: the tight rhombus, the NEC searches measured

**Handoff** – 2026-12-05, on `main` after the landing (it started at
`6ff57ef1`, the end of #125's sixth block).  The open perf issues after
#125's list, in order: #140 landed, #139 measured with the study's verdict.
Remaining: #141, #142 (the VeryMax NIA witnesses), #138 (the QE decision,
not a perf item), #143 (the shadow modules' techniques).  The previous
page ([`2026-12-05-issue-125-block-6b.md`](2026-12-05-issue-125-block-6b.md))
has the context and the findings this block did not reach.

## What landed, in order

| commit | issue | what |
|---|---|---|
| `5e59577e` | #140 | two boxed rows nearly parallel are refuted by their integer combination, before the cuts (`studies/2026-12-05-issue-140-tight-rhombus.md`) |
| `11284780` | #139 | the attribution, a knob that does not help, and the profile (`studies/2026-12-05-issue-139-lookup-table-decisions.md`); nothing landed |
| (this commit) | – | handoff, `BASELINE` re-pinned to `11284780` |

## What each measured

| item | before | after |
|---|---|---|
| #140, SMT-LIB `QF_LIA/tightrhombus`, 22 files | sizes 3–10 `unknown` after 1.6–7.9 G instructions; sizes 0–2 decided | every file `unsat` in 3.4–3.9 M |
| #140, ordinary LIA, 45 cells of QF_LIA / IDL / UFIDL / UFLIA | | verdicts and counters identical, instructions 1.0005, worst 1.0029; no cell paired a row |
| #139, `int_from_list` / `checkpass_pwd` at 5 000 conflicts | 4.0 s / 6.2 s | the same with the guard hint; no verdict within 60 s either way |

Why #140 landed: the refutation is exact (the combination's interval is
implied by its bounds; the factor is the coefficients' gcd), the gate is
cost-only, the controls (a box with room for a lattice point, the shape
over `Real`) stay satisfiable, and the 45 ordinary cells pay a journal
entry per two-term assertion and nothing else.  Why #139 did not: the
attribution confirms the issue's reading – 57 717 decisions in the first
1 100 conflicts, 217 on the input's atoms, the rest on comparisons between
lookup results whose guards are open – and the heuristic it suggests
(guards first) changes the order and not the conflict count; z3 solves
the file with the same shape at a quarter of the cost per decision, and
the profile puts 62 % of the search in the trail's replay into the
theories.  That constant, and a nested flattening of tables of tables, are
what to measure next.

## Gates at the landing (`11284780`)

* `just verify` green (the env and config gates had the legend's term
  switch moved into the knob table, `NIXIE_TRACE_DECISIONS_FULL`, and the
  environment page regenerated).
* `just t nixie-theories`: 2 148 passed, the standing timeout;
  `nixie-solver`: 2 610 passed, the three standing timeouts.  `just test`
  on the rebased landing: 11 288 run, 11 284 pass, the four standing
  load timeouts.
* `bench/perf_gate/run_gate.sh`, against `a2e8eee3`: conflicts 1.000,
  decisions 1.000 on all 9 cells, wall 0.98, PASS (one earlier run under
  the concurrent `just test` load hit a cell's time cap in one arm and
  reported a verdict mismatch; the quiet rerun and the one before it pass).
* The 25 probe cells: verdicts and counters identical, instruction geomean
  1.0010; the 45 LIA cells (QF_LIA / IDL / UFIDL / UFLIA, the list in
  `/tmp/i125/lia_cells_rel.txt`): 1.0003, worst 1.0029.
* The 270-cell differential: 184 solved / 184 agree / 0 disagreements on
  the `5e59577e` tree before the rebases, then 181, 183 and 183 / 183 / 0
  on the three rebased landings – the count is z3's own timeouts under
  load; Nixie's verdicts are the same 270.

## Findings on the way

* #139's: the replay's per-decision constant (`process_constraint` and the
  assert paths, 16 theory propagations per decision on that shape) and
  the one-level flattening of nested lookup tables.
* The earlier pages' findings stand: the LIA final check's BigInt
  snapshot, the per-assertion pipeline, the balanced branch-and-bound's
  depth limit, the one-position stuttering cycle, the private chain.

## Artifacts

* `precompile/11284780/nixie` is the landing binary and the perf gate's
  `BASELINE` from this landing on (re-pinned from `a2e8eee3`).
* `/tmp/i125/i139/` holds the NEC traces (`full.log`, the legend with
  terms, the pprof collapses); `/tmp/i125/lia_cells_rel.txt` the 45 LIA
  probe cells; `/tmp/i125/diff-140/` the differential of `5e59577e`.

## The next block

#141 and #142 – the VeryMax witnesses (a ternary integer witness by a
budgeted symbolic search; the integer-infeasible `ex16` and Collatz
branches that admit real solutions) – then the #125 findings in the order
their numbers ask.
