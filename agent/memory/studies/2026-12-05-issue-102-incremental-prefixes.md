# Study · Issue #102: what the growing context pays for, check after check

**Study** – 2026-12-05, on `main` at `f1de2fe5` (issue #125's sixth
block).  Issue #102 asked to retain the SAT and theory root prefixes across
checks so that an append-only session replays only its suffix, and to
instrument first: old and new root literals, root SAT propagations, full
rebuilds by reason.  The instrumentation landed; neither half did.  The
SAT half made the root propagations linear and moved no instruction count
to speak of, and turned out to be heuristically load-bearing (below); the
theory half's ceiling is a quarter of the script it was designed for.  The
scripts are `bench/incremental/` (`gen.py`), whole-process instructions
through the CLI on core 3.

## The counters (the issue's first acceptance)

`nixie --stats` prints `; stats incr: checks, root_lit, old, new, rebases
by reason, root_props`.  On the three scripts of #72 at `n = 2 000`:

| script | checks | root literals replayed | of them old | new | rebuilds (entry / pop) | root SAT propagations, before → after |
|---|---:|---:|---:|---:|---:|---:|
| growing (LIA, a bound and a check per step) | 2 000 | 2 001 000 | 1 999 000 | 2 000 | 2 000 / 0 | 2 000 → 2 000 |
| assuming (Boolean, two units and a `check-sat-assuming` per step) | 2 000 | 4 002 000 | 3 999 999 | 2 001 | 2 000 / 2 000 | **4 002 000 → 8 000** |
| pushpop (LIA, n root bounds, then `push`/`assert`/`check`/`pop` per step) | 2 000 | 4 002 000 | 3 999 999 | 2 001 | 2 000 / 2 000 | 6 004 000 → 8 000 |

Every root literal is replayed into fresh theory solvers at every check
(`theory_props = root_lit`), and 99.9 % of them were on the root trail at
the check before – the prefix a retention would spare.  The SAT half was
the triangular term: a `pop` rewound the propagation head to the start of
the trail, so every scoped check re-propagated every retained unit.

## The SAT half: tried, measured, not landed

`Solver::push` propagated the root level to completion before the scope
opened, and `Solver::pop` restored the propagation head `push` saved
instead of rewinding it to the start of the trail.  Units asserted since
the last solve sit on the trail with their implications underived; a
scope's solve derived them into the suffix the pop discards, and the full
rewind existed to re-derive them.  With the prefix propagated at `push`,
its consequences sat in the retained prefix with reasons in surviving
clauses, and the saved head was the exact boundary of what the scope
derived.

Measured on the candidate: `assuming` at 500 / 1 000 / 2 000, root
propagations 250 500 / 1 001 000 / 4 002 000 → 1 000 / 2 000 / 4 000 and
instructions 0.985; `pushpop` 0.999; `growing` and `chain` 1.000.  The
quadratic counter was gone and the instruction count barely moved, because
propagation is a tenth of the `assuming` script: the rest is per-check work
proportional to the goal – the model's publication (`settle_published_model`,
`printed_model_falsifies`, `build_class_values`) and the goal surveys that
re-run when the assertion set changes (`StaticFeatures::collect`,
`collect_int_uf_args`, the bag/set/fp surveys, `goal_is_quantified`,
`printed_constants`), each rebuilding its `TermId` sets – in the pprof of
`assuming_500`, 40 % of the samples are hash-set inserts and rehashes under
those passes.  That is the per-assertion pipeline the block's handoff
records (16.5 k instructions per `(assert true)`), paid again at every
check whose goal changed.

**Why it is not landed.**  Two things the differential found.  First, a
wrong `Sat` in the making: the premise that the clauses a pop leaves are
the clauses the push saw fails for `add_clause_at_root` inside a scope –
the clause outlives the pop, its watches sit on literals the scope retains,
and its unit consequence lands in the suffix
(`root_clause::random_interleavings_agree_with_brute_force`, seed 53).  A
rewind of the open scope's saved head to the clause's earliest retained
literal fixed it.  Second, and decisive: the rewind is not heuristically
inert.  Re-dequeuing the retained literals runs the lazy hyper-binary
resolution and the restart ticks of a propagation over them, and the next
search runs on the clauses and the schedule that leaves behind.  With the
head restored, `nixie-tla-check`'s bounded query of ELECT (`tests/
unbounded.rs::the_bounded_answer_is_not_the_proof`) went from 196
conflicts to beyond its budget at depth 3: 9 conflicts against 8 at the
first candidate of depth 2, 1 088 against 157 three candidates later,
`Unknown` against `NoViolationWithin(3)`.  Either half alone keeps the
test green; together they are the regime above.  A 1.5 % instruction
change that rewrites the search's trajectory on a corpus the gates carry
is not a landing (`spec/system/measurement.md` §3.6); the pop keeps its
rewind, and its comment records why.

## What did not land: the theory half, and why

**The replay is not what the growing script pays for.**  The profile of
`growing_1000` (pprof, 250 Hz): `final_check_before_bv_exchange` 48 %, of
which `lia_branch_and_bound` 30 % – `snapshot_lia_model` 13 % and
`lia_cuts_then_bnb` 18 %, with `Ratio<BigInt>::new` at 16 % and `BigInt::gcd`
at 10 % (every integer variable's exact point value as a `BigRational` at
every check's final check) – and `Simplex::check` 15 %; `on_assignment`
(the replay proper) 6 %, with what it triggers in a fresh tableau –
`patch_int_columns` 7 %, `delta_instantiation_exact` 6 %,
`rehome_stranded_row_bounds` 4 %; the published model's settling 14 %.

An oracle bounds what a perfect retention could save: with the replay
skipped (`NIXIE_ORACLE_SKIP_REPLAY`, unsound, an upper bound since the
final check then runs on an empty tableau) `growing_500` costs 3.90 G
against 16.69 G, `growing_1000` 15.4 G against 75.9 G, `pushpop_500` 7.49 G
against 33.4 G.  A real retention keeps the tableau, so it keeps the final
check's O(k) snapshot and `Simplex::check`; what it removes is the replay
path and its pivots, a quarter of the script.  The growth exponent would
stay near 2.2 (the measured 2.18 and 2.30 on `growing`), far from the
acceptance's 1.2.

**Why the quarter is not worth the design yet.**  A retention across
checks must leave the theory solvers' base scope in place while every
search round takes a fresh `TheoryManager` whose state is rebuilt per
round: the shadow trail (`assignment_trail`, `trail_index`, the level
stamps), the per-round memos (`processed_equalities`, `asserted_arith_eqs`
– the memo whose absence let the replay re-assert every surviving equality
against kept rows, the read6 0.18 s → 22 s regression `resync_theory_state`
records), `interned_bv_constants`, the `bool_true_node`/`bool_false_node`
caches, the eager EUF intern.  Each would have to be validated against the
retained solvers at every entry, with a fallback for every mismatch, and
the scope depth is left several deep by a `Sat` search with no manager to
pop it.  `spec/system/measurement.md` §3.6 lands a design of that risk for
a measured quarter, not for a ceiling.

## The finding the measurement names

**The LIA final check snapshots every integer variable in BigInt
rationals, at every check.**  `ArithSolver::snapshot_lia_model` calls
`point_value_exact` (a `BigRational` widening) for every integer variable,
then `fract`, `ceil`/`floor` and the ± 1 narrowing on `BigRational`, before
the branch-and-bound looks at integrality – 30 % of the growing script and
the largest single term, though every value here is a small integer.  A
narrow fast path (`Ratio<i64>` arithmetic with checked operations and the
exact widening only on overflow or for wide points) would keep the
publication exact and remove most of it; the same churn is paid by every
`sat` LIA check's model publication.  It is a separate item, pre-registered
here with these numbers.

## End-to-end (`main`, `nixie --stats`, peak RSS via `ru_maxrss`)

| script | 500 | 1 000 | 2 000 | exponents | peak RSS at 2 000 |
|---|---:|---:|---:|---|---:|
| growing | 16.69 G | 75.94 G | 374.7 G | 2.19, 2.30 | 65 MB |
| assuming | 2.88 G | 11.26 G | 44.47 G | 1.96, 1.98 | 50 MB |
| pushpop | 33.39 G | 160.67 G | 851.2 G | 2.27, 2.41 | 69 MB |
| chain | 100: 2.03 G | 200: 21.94 G | 400: 367.4 G | 3.44, 4.06 | – |

The landed instrumentation moves none of them (1.000 on all four): each
exponent is the per-check O(k) work above.
