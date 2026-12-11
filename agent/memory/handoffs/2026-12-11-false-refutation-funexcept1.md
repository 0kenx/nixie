# Handoff – the false refutation explained and fixed (issue #206)

**Handoff** – 2026-12-11, after `2026-12-10-relevancy-in-the-checker.md`.
Branch `fix/pin-propagation-conflict-reason` on `main` @ `b9437e5b`. The
study is
[`../studies/2026-12-11-false-refutation-funexcept1.md`](../studies/2026-12-11-false-refutation-funexcept1.md).

## What landed

* **#206**: `TheoryManager::derive_bound_propagations`
  (`nixie-solver/src/solver/theory_manager/pin_propagation.rs`) – when a
  bound on a witness decides an arrangement atom that is already assigned
  the other way, the conflict cited the trigger's bounds and the atom, and
  not the other witness's bound the decision rests on. The clause is now
  the propagation's own (`¬B₁ ∨ … ∨ ¬Bₘ ∨ A`). Tests in
  `pin_propagation_tests.rs`: the clause cites all three atoms; with the
  other witness unbounded nothing is learned.
* That was the false deadlock of `FunExcept1.tla` under the relevancy arm:
  the first learned clause in creation order that makes the base-level data
  inconsistent is `(> 1 w) ∨ ¬(< w w')`, learned from a theory conflict of
  exactly those two literals, both decisions – `conflict_from_terms` called
  from that branch.

**On the plain search the branch fires too**: with the old code and
`NIXIE_THEORY_CONFLICT_DUMP`, z3 finds the invalid conflict on `pr.tla`
(578 of 934 expressible dumped conflicts in 100 s), `FunExcept1.tla` (152
of 264) and `mis.tla` (16 of 256). No wrong verdict came of it there –
`pr.tla` and `FunExcept1` time out, `mis.tla` answers `unknown` – and the
253-cell parity shows none. After the fix: 0 invalid on the same cells.

## Gates

* `nixie-solver` lib and integration, knob off: 2 697 pass, one timeout
  under the load (`bv_odd_width_blast_differential`, as on `main`).
  `nixie-tla` + `nixie-tla-check`: 733 pass, 1 skipped.
* clippy and rustfmt clean on the three files touched.
* **The 253-cell parity on the fix: 0 MISMATCH** – 116 Agree-Ok, 35
  Agree-Viol, 8 + 12 stutter, 9 refused, 11 Declined, 18 Inconclusive, 44
  OracleFailed – and every cell's verdict and class as in the 12-10
  standing (`outputs/perf-pin-2026-12-11/parity.log`; the one "Aborted"
  line is the harness's memory cap on the same cell as on `main`).
* z3 differential, 60 s timeout, models validated: 0 soundness flags, 0
  disagreements; 101 `sat`, 94 models valid, 7 with no model text (as
  before); one verdict change against the `915bd24d` run –
  `gryzzles.39.lp` `sat` → timeout at 56 s (a timeout in the earlier
  `fix5` run too: the load). `outputs/perf-pin-2026-12-11/diff.log`.
* Under the arm with the kept storm switch (scratch build): no deadlock –
  undecided past 240 s; of 6 742 dumped conflicts the 123 expressible are
  valid (212 of 327 were invalid before).

## Open, in order

1. The arm's six red tests and its wiring through the checker's typed
   configuration – done in `2026-12-11-relevancy-open-ends.md`.
2. `NIXIE_THEORY_CONFLICT_DUMP` cannot express what it dumps on most of
   the corpus: a term it cannot name prints as `(_term TermId(6))` and a
   reserved name is declared with a raw backslash; 28–100 % of a cell's
   files are unparseable as written (the `nixie_core::ast::pp` printer).
   The check that found this defect is one z3 call per file once they
   parse; making the dump whole is a small, separate job.
3. The nine timeout cells under the arm are where they were: six in the
   satisfiable full-length query over functions of sets, two in unsat
   invariant queries, `pr.tla` undecided in seconds.

## Tools of the day

* The clause-level audit is scratch, re-created from study §9 when needed;
  the kept binaries are `outputs/perf-audit-2026-12-11/nixie-tla-audit`
  (storm switch `NIXIE_SET_STORM`, old conflict code `NIXIE_PIN_OLD`,
  channel off `NIXIE_NO_PIN`, the captures under `NIXIE_AUDIT_LEARN`) and
  `outputs/perf-pin-2026-12-11/{nixie,nixie-tla}-pin` (the fix).
* The dump check: `outputs/perf-audit-2026-12-11/chk_conflicts.py <dir>`
  – z3 over each file after sanitizing its declarations (`sat` is an
  invalid conflict, a z3 error an inexpressible file) – and
  `scan_conflicts.py <cells> <cap> <workers>` over the corpus's
  set-bearing cells. Start there next time, then `#[track_caller]` on
  `conflict_from_terms`.
