# The soundness record

> **Record** – a dated census of the wrong answers found in this solver, a
> row per wrong answer, and the test that pins each.  Started 2026-12-20
> (issue #253) from the nine studies whose names say a wrong answer was
> found, folded in as the first rows, and the one found that day.  The
> invariants the rows rest on are [`spec/system/soundness-ledger.md`](../../spec/system/soundness-ledger.md);
> this page says when each was found, by what, and how it was answered.
> `just ledger-gate` fails on a row whose study or pin is not in the tree.

## 1. How to read a row

- **Accepted** – what the solver said: a wrong `sat` is a model for a
  formula that has none; a wrong `unsat` a refutation of one that has a
  model; a *false refutation* is a wrong `unsat` that a front end reported
  as a fact about the thing it models.
- **Layer** – where the cause was, not where it showed.
- **Found by** – fuzz, differential, corpus, measurement, a front end, or
  by hand.
- **On `main`** – how long the wrong answer was reachable, as far as the
  study and the pins say; "not recorded" where they do not.
- **Pinned by** – a test that fails without the fix, by its nextest name.
- **Met by users** – no study records a user's report of any of these; the
  column is therefore not kept, and this sentence is the record of that.

## 2. The rows

| # | Found | Accepted | What was wrong | Layer | Found by | On `main` | Pinned by |
|---|---|---|---|---|---|---|---|
| R1 | 2026-08-21 | wrong `sat` | theory atoms assigned their negative polarity were not enforced against the final arithmetic model (`QF_UFIDL/pete`, `cxs-bp`; `QF_ANIA`) | theory combination: the Nelson–Oppen arrangement | differential (parity snapshots showed them as timeouts until the search got fast) | the study left it unfixed; the arrangement round pinned it on 2026-09-05 | `nixie-solver::integration arrangement_round_regressions::pete_5s_family_instance_is_unsat`; `…::nonconvex_ufidl_arrangement_is_checked` |
| R2 | 2026-09-07 | wrong `sat` | the eager bit-vector dispatch's linearity gate passed undetermined atoms (fail-open) over a nonlinear parity obstruction | eager dispatch and its model-evaluation gate, four layers | a stage of a differential sweep; the chain reproduced by reverting the gate | the gate landed with stage 4; the layer-4 fix with the study; the pin on 2026-09-08 | `nixie-solver::integration bv_eager_fragment_regressions::obstruction_family_never_answers_sat_on_any_path` |
| R3 | 2026-09-09 | wrong `sat` | finite-exhaustion MBQI trusted a coverage claim computed from a different source than its enumeration (`UF/20190906-CLEARSY/0016/00779`) | quantifiers: `mbqi` exhaustion | the corpus | found and fixed the same day | `nixie-solver::integration mbqi_exhaustion_soundness::truncated_pool_over_uninterpreted_sort_is_never_wrong`; `…::late_falsifier_in_big_pool_is_never_sat` |
| R4 | 2026-09-10 | wrong `unsat` | `Reason::Binary(Lit)` for a binary implication: analysis dropped antecedents and learned over-strong clauses (`si2-b03m`, `circuit_48in64out`) | SAT core: conflict analysis | measurement (a counters study; SAT instances turned `unsat`) | never: reverted before any commit | `nixie-sat solver::binary_reason_tests::a_binary_implication_cites_its_clause_as_the_reason`; `…::the_contraposed_implication_cites_the_same_clause` (added 2026-12-20) |
| R5 | 2026-09-13 | wrong `sat` | a string equality that was not a top-level assertion was never decided | strings and finite sets: the equality decision | the TLA+ front end (`nixie-tla-check`) | found and fixed the same day | `nixie-solver::integration finite_sets_decision::distinct_string_literals_cannot_be_equal`; `…::a_variable_cannot_equal_two_string_literals`; `…::variables_at_distinct_literals_are_distinct` |
| R6 | 2026-09-18 | wrong `sat` | the fold's exact-duplicate retire could retire an original in favour of a learned twin, which the next elimination purged (`b21`, `b22`, `s38584`, `bv_ILA`) | SAT core: the ELS fold and elimination | measurement: 33 verdict mismatches in a 300-cell run of a slice that was then not landed | latent on `main`; the owner rule landed 2026-09-20 | `nixie-sat::integration fold_dedup_owner_rule::fold_dedup_never_retires_original_for_learned_owner`; `…::fold_dedup_survives_learned_twin_purge` |
| R7 | 2026-09-23 | wrong `sat` | a contradiction among equated stores observed nothing the lazy array axioms were gated on: no `select` on a store's own index | arrays: the axiom instantiator | digging past a TLA+ trace-decoder symptom | found and fixed the same day; the original pin module is gone from the tree, and the pin was restored 2026-12-20 | `nixie-solver::integration equality_only_array_self_read::two_stores_colliding_through_an_equated_pair_are_unsat`; `…::a_store_chained_through_an_equality_cannot_keep_the_old_value` |
| R8 | 2026-12-11 | false refutation | an arrangement atom refuted by two bounds was learned with one (`FunExcept1.tla`, under the relevancy arm) | theory combination: arrangement pins | the TLA+ model checker | found and fixed the same day | `nixie-solver solver::theory_manager::pin_propagation_tests::an_arrangement_atom_refuted_by_a_bound_cites_the_other_witnesss_bound` |
| R9 | 2026-12-13 | wrong `unsat` | the LIA solver refuted a satisfiable conjunction of `div` and `mod` definitions, behind Spacer's "no progress" exits | arithmetic: `div`/`mod` semantics in the LIA solver | the CHC corpus (`s_split_18`, `fib_bench_safe_v1`) | found and fixed the same day | `nixie-solver::integration false_unsat_lia_divmod::two_divmod_definitions_with_model_four_are_sat` |
| R10 | 2026-12-18 | wrong `sat`, and proofs no checker accepted | under the DRAT tracer the elimination dropped every resolvent with a level-0 literal (12,743 on one instance) and retired both parents; nothing checked the reconstruction; derived clauses, rewrites and level-0 facts went unlogged | SAT core: elimination, and the proof | by hand, `drat-trim` on a proof of #172 | 2026-12-18 to 2026-12-20 (#265) | `nixie-sat::integration drat_tracer_soundness::bench_4683_elimination_does_not_answer_sat_on_an_unsatisfiable_formula`; `…::c7552_traced_proof_is_rup_checkable`; `nixie-sat solver::retired_clause_tests::solve_never_publishes_a_model_that_leaves_a_retired_clause_false` |
| R11 | 2026-12-21 | wrong `NoError` (a proof of nothing) | the explicit search kept an invariant's verdict by the values of what it reads, and its read set left out a monotone read (`\A t \in died : t \in told`): a removal from the set turned the predicate false under a kept `true`; under `--reduce` the same read made an addition to the set invisible, and the reduction skipped the violating state | explicit-state search: `actions::reads_of` and the ample-set visibility | a front end's corpus (`mitos` #1885: `BuiltWatches`' mutant that TLC fails) | 2026-12-19 to 2026-12-21 (the memo and the monotone reading, #268 and #272) | `nixie-tla-check::integration reduce::a_subset_invariant_is_kept_by_the_set_it_is_a_subset_of`; `…::an_addition_to_the_set_an_invariant_is_a_subset_of_is_visible_to_the_reduction`; `nixie-tla-explicit actions::tests::a_checked_predicate_reads_a_set_it_ranges_over_and_a_set_it_is_a_subset_of` |
| R12 | 2026-12-21 | wrong `NoError`, or a wrong violation, by specification | a member with arguments through a substituting instance bound each substitution to the value pushed before its own and the first names to the arguments: `I!F(1)` through `WITH c <- 5` read `c` as `1` and the parameter as `5`, so every such call checked another action (`Hosted`'s `I!Live(0)` read the kernel's record as an integer) | the TLA+ front end's lowering: `Frame::PushInstanceCtx` | a front end's corpus (`mitos` #1885: `Hosted` after its properties lowered) | 2026-11-28 to 2026-12-21 (since the lowering was split into frames); the one test of the shape, `a + c`, could not tell | `nixie-tla::integration instance::a_member_with_arguments_through_a_substituting_instance_binds_each_to_its_own` |
| R13 | 2026-12-21 | wrong `NoError` (a property proved that a mutant breaks) | the behaviour form folded a guarded fairness's guard through a definition but not through the configuration's `x <- Def` replacement: `RestartIsOwed` was read as the module's `Returns` while the lowering had `Mut_NoRestart`, and the fairness it guarded was assumed where the specification had none | the behaviour form: `Walk::fold` in `behavior.rs` | a front end's corpus (`mitos` #1885: the `tla-sanity` of `BuiltServices`, `NoRestart`) | never: introduced by the fix that lets a guard fold through a definition, and caught by that sanity run in the same session, before any commit | `nixie-tla-check::integration explicit::a_guard_the_configuration_replaces_is_read_as_replaced`; `nixie-tla-syntax::integration behavior::a_guard_the_configuration_replaces_is_read_as_replaced` |
| R14 | 2026-12-23 | wrong `NoError` | a `SPECIFICATION` that is a member of an unnamed `INSTANCE Base WITH N <- 3` was read in `Base` without the instance: `N` was the root's own `N`, and an invariant that fails at 3 was proved at 1, by the explicit search and by the bounded checker's induction; with no `N` at the root the term was not ground, and the answer `Unknown` | the behaviour form: `visible_definition` in `behavior.rs` returned the body and not the instance | by hand, extending a refusal a front end had met (`mitos`), against TLC | since 2026-11-26 (`SPECIFICATION` read at all) | `nixie-tla-check::integration instanced_spec::a_spec_keeps_the_substitution_of_the_instance_it_comes_by` |
| R15 | 2026-12-23 | wrong `NoError` (a property proved that fails) | the guard of a guarded fairness (`F => WF_x(Next)`) of a specification read through `G == INSTANCE Guard WITH F <- ~F` was settled by the root's `F`, and the fairness assumed where the specification has none | the behaviour form: `Walk::fold_at` in `behavior.rs` | by hand, with R14, against TLC | since a formula is read through an instance (2026-12-21 or 22) | `nixie-tla-check::integration instanced_spec::a_fairness_guard_is_settled_under_the_instance_s_substitution` |
| R16 | 2026-12-25 | wrong `unsat` | an interned atom row of the simplex detached from the row that defined it, on a QF_LIA goal whose constants sat near 2^62, and the LP was refuted through the row's stale bound: the debug build's atom-row canary stopped on it, and release had nothing between the row and the verdict | arithmetic: the stranding of an atom row, at `ArithSolver::check`'s refutations | a seeded fuzz over near-limit constants with every verdict compared against z3 (`studies/2026-12-25-near-limit-constants.md`); z3's model checked by hand in exact integers | not recorded before 2026-12-25; answered `unknown` from the day it was found, its cause unfound | `nixie-solver::integration near_limit_literal_regressions::a_refutation_through_a_detached_row_is_unknown_not_unsat` |

### The studies

R1 `studies/2026-08-arithmetic-negated-atoms-false-sat.md` · R2
`studies/2026-09-07-ring-elim-false-sat-root-cause.md` · R3
`studies/2026-09-09-clearsy-uf-false-sat.md` · R4
`studies/2026-09-10-binary-reason-false-unsat.md` · R5
`studies/2026-09-13-string-literal-distinctness-false-sat.md` · R6
`studies/2026-09-18-fold-dedup-false-sat.md` · R7
`studies/2026-09-23-equality-only-array-false-sat.md` · R8
`studies/2026-12-11-false-refutation-funexcept1.md` · R9
`studies/2026-12-13-false-unsat-lia-divmod.md` · R10
`studies/2026-12-20-drat-tracer-elimination-false-sat.md` · R11, R12 and
R13 `studies/2026-12-21-explicit-reads-and-instances.md` · R14 and R15
`studies/2026-12-23-tla-instances-and-edges.md`, all under
`agent/memory/`.

## 3. Counted

- **Sixteen wrong answers in four months** (2026-08 to 2026-12): seven
  wrong `sat`, four wrong `unsat`, one of the four a false refutation a
  front end reported, and five wrong answers of the model checker's own
  (R11 to R15): a proof of nothing, four times, and a lowering that checked
  another action.
- **By layer.**  SAT core 3 (R4, R6, R10); theory combination 2 (R1, R8);
  arithmetic 2 (R9, R16); arrays 1 (R7); strings and finite sets 1 (R5);
  quantifiers 1 (R3); the eager bit-vector dispatch 1 (R2); the TLA+ front
  end 5 (R11, the explicit search; R12, the lowering; R13 to R15, the
  behaviour form).
- **Found by.**  a corpus or a differential 4 (R1, R3, R6, R9); a front
  end 3 (R5, R7, R8); a front end's corpus 3 (R11, R12, R13); measurement
  1 (R4); a proof checker, by hand 1 (R10); by hand against TLC 2 (R14, R15); a study's own stage 1 (R2); a seeded
  fuzz 1 (R16).
- **Never on `main`.**  2 (R4, reverted before any commit; R13, introduced
  and caught by the sanity run of the session that fixed it).
- **Fixed the day it was found.**  10 (R3, R5, R7, R8, R9, R11 to R15);
  and one answered `unknown` the day it was found with its cause unfound
  (R16).
- **Pins restored or added by this census.**  2 (R4, R7): the first had
  none, the second's module had left the tree.

## 4. What this census is not

- **Not complete.**  It counts the studies whose names say a wrong answer
  was found, and one more.  Studies with other names carry wrong answers
  too: `2026-09-13-lia-wide-literal-arithmetic.md` (a false `sat` under a
  panic, and ninety-six numbered items of work behind it), the
  `2026-09-09-bv-false-sat.md` handoff, and
  two of the eighteen soundness pins under `nixie-sat/tests/` whose
  headers record one – `reduce_arm_soundness.rs` (a satisfiable instance
  the cadical-reduce arms once answered `unsat`) and
  `minimizer_chrono_soundness.rs` (a false `unsat` from over-strong
  clause minimization).  A row is added when a wrong answer is found or
  when an older one is read and dated; neither has been done for those.
- **Not a measure of what reached a user.**  No study records one.
- **Not the planted-fault score of the solver.**  The one here is of the
  certified gate's checker, below.

## 5. The planted-fault score of the certified gate

The checker of a Farkas certificate shares no code with the search that
proposes it; the sweep's first law is that every proposal is accepted
(`the_sweep_every_certificate_the_search_proposes_the_checker_accepts`).
The score asks the other thing.  Measured 2026-12-20 at the branch of
#253, by `nixie-solver solver::certification::lia::tests::the_planted_fault_score_of_the_checker`
(40,000 seeded conjunctions over four integer variables, each disequality
split into its branches; 4.8 s).

| | Count |
|---|---:|
| certificates the search proposed, all accepted as proposed | 1,989 |
| faults planted where they change what the certificate claims | 39,528 |
| of those, refused | **39,528** (1.0000) |
| controls, which must be accepted: summands re-ordered; every multiplier doubled | 1,989 + 1,989 planted, 0 refused |
| plantings skipped as no change of claim: a row identical to its neighbour; a cut no live sum derives from | 4; 4,087 |

The faults: a multiplier zeroed (6,701), raised (6,701), lowered (4,487);
a summand naming its neighbour row (6,697); a summand dropped (6,701); the
last summand repeated (1,989); a live cut's multiple nudged (2,692); a
live cut's denominator nudged (3,560).  Every one refused.

Two things the first run taught, and the test now states.  Planted
indiscriminately – on cuts nothing derives from, between rows that differ
only in slack – 66,820 of 69,486 faults were refused (0.9616): the rest are
certificates that still prove the lemma, which a checker whose rules are a
proof calculus is right to accept.  And "used" is transitive: a cut named
only by cuts nobody names changes nothing the final sum rests on.

The controls are what keep the score from being the checker refusing
everything: 1,989 proposals and 3,978 harmless changes accepted, against
39,528 breaking changes refused.
