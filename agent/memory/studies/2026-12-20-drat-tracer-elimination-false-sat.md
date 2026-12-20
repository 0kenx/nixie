# The DRAT tracer, the elimination and a false `sat`

> **Study** – dated 2026-12-20; issue #226.  `main` at `d40e0234` is the
> base.  Two findings under `Solver::enable_drat_proof`: a `sat` with a model
> of nothing, and a proof no checker accepts.  Both are fixed, with a pin
> each; the measurements are these.

## Question

#226 reports that under the crate's DRAT tracer the solve of the CNF nixie
blasts for `QF_BV/Sage2/bench_4683.smt2` answered `sat` on an unsatisfiable
formula, with a model that violated 449 original clauses, and that the
proof of a traced solve is not checkable even where the verdict is right.
What in the tracer's path makes the elimination unsound, and what keeps the
proof from a checker?

## Method

- **Input.**  `bench_4683.smt2` through z3 4.16.0's `(apply (then simplify))`
  (the file's `check-sat` and `exit` removed), the goal reconstructed as
  SMT-LIB with the original declarations, then nixie's own
  `NIXIE_DUMP_CNF`: 147,543 variables, 471,276 clauses (31,765 units on the
  trail, 208,481 binary, 230,929 ternary).  This is not the issue's
  72,148-variable file; the blast has changed since.  It reproduces both
  findings.
- **The elimination clock.**  At the default 2,000 conflicts this CNF is
  refuted a little before the first elimination round.  The probe example
  of the session set `SolverConfig::elim_interval` to 1,000, 300 and 50, so
  that the mid-search elimination runs; nothing else differs from the
  CaDiCaL preset.
- **Checkers.**  `drat-trim` (`marijnheule/drat-trim`, built with
  `-std=gnu11`), in its default backward mode and in forward mode with RUP
  alone (`-f -U`), which honours deletions line by line.  The integration
  test `nixie-sat/tests/drat_tracer_soundness.rs` replays proofs with a
  forward checker of its own and agrees with `drat-trim -f -U`.
- **Audit.**  The 99 `satcomp2025` instances under 450 KB plain, traced,
  release build, 60 s cap: every `unsat` proof through `drat-trim`, every
  printed model checked against its clause list by an independent script.

## What was wrong

Nine defects, each on the path a tracer switches on:

| | Site | Defect | Seen as |
|---|---|---|---|
| 1 | `congruence.rs`, `congruence_clause` | `dedup()` removes adjacent repeats only; an XOR whose negated output is among its inputs lifts to `(¬o ∨ a ∨ ¬o)` | a learned clause with a repeated literal; the database invariant fails in a debug build |
| 2 | `xor.rs`, `XorDetector::detect_xor_of_size` | the parity classes come in the iteration order of a std `HashMap`, seeded per process | no two runs of one file write the same proof |
| 3 | `eliminate.rs`, `elim_add_resolvents` | under DRAT every unit id reads 0 (the tables were LRAT-only), and a missing id was taken as a reason to drop the resolvent while both parents were retired | **the false `sat`**: 12,743 resolvents dropped on one run |
| 4 | `propagate.rs`, `probe.rs`, `learn.rs` | three hyper-binary learners add clauses with no line | deletions of clauses the checker never held |
| 5 | `learn.rs`, vivification | learned clauses shortened in place, no line, under either tracer | lemmas not RUP |
| 6 | `learn.rs`, `force_level0` | every caller's permanent level-0 fact goes on the trail with no line | the last gap of `c7552` |
| 7 | `eliminate.rs`, `ElimResolve::Unit` | elimination's own unit resolvents are logged under LRAT alone | a resolvent that drops such a literal is not RUP forward |
| 8 | `learn.rs`, `remove_literal_opts` | the strengthening is logged after the rewrite, so it deletes the clause it just added | a deletion of the clause the solver keeps |
| 9 | `learn.rs`/`search_ext.rs`, the `Sat` exits | the reconstruction is checked by a `debug_assert!` on an exit the main `solve` path never takes | a model of nothing goes out, from release and debug builds alike |

Defect 3 is the false answer.  For a correct elimination every assignment
of the remaining clauses extends to a model; with a resolvent missing, one
does not, and the reconstruction oscillates for good.  The trace of one
pivot shows it: a 29-literal clause and a binary over the same variable
flip it one way and the other for all eight passes, and the resolvent that
would forbid that is nowhere in the database.

## Numbers

Release builds, tracer on, the full CNF.

| Arm | Base `d40e0234` | Fixed |
|---|---|---|
| default clock | `unsat`; `drat-trim` backward VERIFIED (3 runs; proof 3.39–3.50 MB, a different file each run) | `unsat`; VERIFIED backward and forward; the same bytes each run |
| clock at 1,000 conflicts | **`sat`**, 1,001 conflicts, 83.9 K variables eliminated, 870 / 877 / 1,582 original clauses violated (3 runs) | `unsat`, 2,177 conflicts, 52,803 eliminated; VERIFIED both modes |
| clock at 300 | – | `unsat`, 2,043 conflicts; VERIFIED both modes |
| `NO_ELIM=1`, `NO_BVE=1` (base) | `unsat`; VERIFIED | – |

The audit, 99 instances, 60 s cap.

| Binary | `unsat`, proof verified | `unsat`, proof refused | `sat`, model valid | `sat`, invalid model | beyond the cap |
|---|---:|---:|---:|---:|---:|
| base | 5 | 1 | 8 | **39** | 46 |
| after defects 1–5 and 9 | 5 | 3 (`c7552`, `SCPC-500-5`, `AProVE07-21`) | 8 | 0 | 83 |
| after all nine | 8 | 0 | 11 | 0 | 80 |

The cap is wall-clock, and the box carried other work while the last row
ran: nineteen instances decided against fifty-three in the first.  Of the
decided, nothing is wrong in the last row; the three refusals of the row
before are on instances the last row also decided.

The base build was quick where it was wrong.  On `c7552`, unsatisfiable, it
answered `sat` with a model violating one clause.  A like-for-like pass of
the fixed build over the 53 instances the base decided, stopped at 40:
6 proofs verified, 8 models valid, nothing wrong, 26 beyond the cap.  A
formula that has lost resolvents is easier to satisfy; the base's quick
answers were artifacts of that.

The three refusals of the middle row went away with defects 6 and 7, and
no other change between the two rows touches a line the checker reads:
`c7552`'s proof verified once `force_level0` logged its units, before the
elimination's own were.

## Verdict

- Every resolvent is added under a DRAT tracer, and under an LRAT tracer a
  pivot whose resolvent cannot be hinted is not eliminated.
- The clause and unit ids are kept under either tracer; a level-0 fact is
  logged when it is established, by propagation, by probing or by the
  elimination; the hyper binaries and vivification's rewrites are logged.
- The reconstruction is checked at the `Sat` exits in every build:
  `unknown` in release, a panic in debug.
- The XOR classes are listed by their variable sets.
- A debug build under a DRAT tracer asserts that every clause the search
  propagates with or deletes is one the proof holds; it is what named
  defects 4–8, after reading had found 1–3 and 5.
- `spec/system/sat-core.md` §3 and §4 state the rules.

Three pins under the tracer, each failing on the base tree:
`c7552`'s proof replays; a satisfiable cut publishes a model of the
formula; an unsatisfiable cut is refuted.  The full CNF was not minimized
to the last two: the base build's `sat` on a sub-formula is not evidence of
the defect unless the fixed build refutes the same sub-formula, and the
first minimizer, which kept `sat` alone, collapsed the file to one clause.

## The landing gate

- Perf gate against the pinned `750bab4b`: conflicts geomean 0.701,
  decisions 0.806, wall 0.81 over the eight decided cells (the gain of
  everything landed since that commit); one cell, `WS_500_16_90_70`, over
  its 150 s wall cap in the candidate only.
- Perf gate against `main` (`d40e0234`) itself: conflicts geomean 1.000,
  decisions 1.000, wall 0.95, every decided cell bit-identical, and
  `WS_500_16_90_70` beyond the cap in both arms – the earlier mismatch was
  the machine's load, not the change.  Without a tracer nothing in it
  moves a counter, as the design meant.
- A proof written for a `sat` verdict is not finalized by the solver: a
  reader flushes it first (the test does).
