# The soundness ledger

**Scope.** The invariants a verdict rests on, and the tests that hold each.
A verdict is `sat`, `unsat` or `unknown`, from any entry point; a model, a
core or a proof published with it rests on the same invariants.

The ledger is held to the tree by `just ledger-gate`
([`verification.md`](verification.md) §3): every test a row names is a
function in the crate's sources, and a row with no test fails the gate.  A
test that holds an invariant is named here when it is written, and the row
is rewritten when the test is; a row whose tests are all gone is a defect
of the tree, not of the ledger.  The dated census of wrong answers the rows
come from is the record under `agent/memory/soundness-record.md`; this page
carries no state of the tree but the names.

## 1. The invariants

Each row: the invariant, where it is stated as a rule, and the tests that
hold it, by their `cargo nextest` names.

| # | Invariant | Rule | Held by |
|---|---|---|---|
| I1 | **A model is checked before it is published.**  A `sat` hands out an assignment that satisfies every active assertion and every clause the search retired. | [`solver.md`](solver.md) §6.2; [`sat-core.md`](sat-core.md) §3 | `nixie-sat solver::retired_clause_tests::solve_never_publishes_a_model_that_leaves_a_retired_clause_false`; `nixie-sat::integration drat_tracer_soundness::bench_4683_elimination_publishes_a_model_of_the_formula`; `nixie-sat::integration elimination_model_reconstruction::elimination_model_reconstruction_structured_random`; `nixie-sat::integration elimination_model_reconstruction::elimination_model_reconstruction_larger_instances`; `nixie-solver solver::user_propagation::tests::model_gate_checks_certificates_independently_of_search`; `nixie-solver solver::uf_consistency::tests::function_certificate_budget_exhaustion_is_not_success` |
| I2 | **Exhaustion never fabricates.**  A budget's end, an undecidable atom, an overflow the solver cannot represent: `unknown`, never a verdict. | [`verification.md`](verification.md) §2.4; [`overview.md`](overview.md) §3 | `nixie-solver::integration arith_wide_literal_regressions::nested_constant_overflow_never_answers_wrongly`; `nixie-solver::integration mbqi_exhaustion_soundness::infinite_sort_never_claims_exhaustion`; `nixie-solver::integration mbqi_exhaustion_soundness::truncated_pool_over_uninterpreted_sort_is_never_wrong`; `nixie-sat::integration audit_sat_p3::solve_returns_unknown_when_conflict_budget_exhausted`; `nixie-cli::integration audit_cli_p2::timeout_bounds_a_hard_instance_and_reports_unknown` |
| I3 | **A theory lemma joins a refutation only after a checker accepts it**, and the checker shares no code with the search. | [`proof-and-certification.md`](proof-and-certification.md) §3, §4; [`solver.md`](solver.md) §10 | `nixie-solver solver::certification::lia::tests::the_sweep_every_certificate_the_search_proposes_the_checker_accepts`; `nixie-solver solver::certification::lia::tests::the_planted_fault_score_of_the_checker`; `nixie-solver solver::certification::lia::tests::a_changed_certificate_is_refused_by_the_checker`; `nixie-solver solver::certification::euf_lemma_tests::non_valid_lemma_rejected`; `nixie-solver solver::certification::cp_proof::tests::reconstructs_without_any_main_search_leaves_and_rejects_false_unsat` |
| I4 | **A cache's answer is a function of its key.**  Nothing cached outlives what it was keyed by: a model change, an assertion, a pop. | this page; [`solver.md`](solver.md) §4 | `nixie-solver::integration bv_ring_elim_regressions::preprocess_cache_invalidates_on_assert_and_pop`; `nixie-solver::integration bv_ring_elim_regressions::preprocess_cache_double_run_stays_correct`; `nixie-solver solver::sequence::tests::evaluator_caches_do_not_survive_model_changes_or_failed_walks`; `nixie-solver solver::array_completion_certify::tests::publication_attempts_share_the_query_cap_and_cached_checks_get_a_new_budget` |
| I5 | **An eliminated variable's clauses are all kept, and its model reconstructed from all of them.**  A pivot is eliminated with every resolvent, or not at all. | [`sat-core.md`](sat-core.md) §3 rules 2, 4, 6 | `nixie-sat::integration drat_tracer_soundness::bench_4683_elimination_does_not_answer_sat_on_an_unsatisfiable_formula`; `nixie-sat::integration elimination_soundness_regressions::elimination_crn_11_99_u_is_unsat`; `nixie-sat::integration fold_dedup_owner_rule::fold_dedup_never_retires_original_for_learned_owner`; `nixie-sat::integration reduce_arm_soundness::adaptive_reduce_never_yields_wrong_unsat` |
| I6 | **A run does not depend on the process.**  The same input, the same configuration, the same counters and the same proof. | [`sat-core.md`](sat-core.md) §3 rule 5; [`measurement.md`](measurement.md) §1 | `nixie-sat xor::tests::test_xor_detector_lists_the_classes_by_their_variable_sets`; `nixie-sat::integration rng_seed_reproducibility::*`; `nixie-sat solver::propagation::kernel_tests::paired_solves_match_truth_models_and_independent_lrat` |
| I7 | **A proof under a tracer is accepted by a checker**, forward with its deletions honoured; and the search never uses a clause the proof does not hold. | [`sat-core.md`](sat-core.md) §4 | `nixie-sat::integration drat_tracer_soundness::c7552_traced_proof_is_rup_checkable`; `nixie-sat::integration inprocess_drat_deletion::solved_instance_with_inprocessing_logs_pure_and_subsumed_deletions_to_drat`; `nixie-sat::integration pr26_lrat_proof_regressions::*` |
| I8 | **An integer that overflows is a panic in every build** that ships. | [`engineering.md`](engineering.md) §1.4; ADR [0032](../ADRs/0032-overflow-is-a-panic-in-every-build.md) | `just overflow-gate` (the compiler's flags, per profile); `nixie-nostd-smoke` (run by `just verify`: catches the panic of an overflowing addition); `nixie-solver::integration arith_wide_literal_regressions::equal_pin_endpoint_reasons_cite_their_own_side` |
| I9 | **The solver compiles no native code and links no foreign library.** | the README's first paragraph | `nixie::front_page the_solver_graph_compiles_no_native_code`; `nixie::front_page the_library_stack_links_only_the_system_libraries`; `nixie::front_page the_workspace_compiles_c_only_where_the_readme_says` |
| I10 | **A test that cannot run its input never reports success.** | [`verification.md`](verification.md) §2.3, §5 | `nixie-testcorpus tests::missing_file_panics_with_actionable_diagnosis`; `nixie-testcorpus tests::missing_path_require_panics_loudly`; `nixie-testcorpus tests::missing_tracked_fixture_names_a_broken_checkout` |
| I11 | **Propagation is at a fixpoint before a `sat`**, and a theory's unit on the last open variable is not a `sat`. | [`verification.md`](verification.md) §2; [`solver.md`](solver.md) §3 | `nixie-sat::integration cdclt_propagation_fixpoint_soundness::theory_unit_lemma_on_last_open_var_must_not_yield_sat`; `nixie-sat::integration cdclt_propagation_fixpoint_soundness::cdclt_random_differential_vs_brute_force`; `nixie-sat::integration cdclt_propagation_fixpoint_soundness::theory_unit_lemma_sat_model_satisfies_every_original_clause` |
| I12 | **A reason cites the clause that propagated it.**  Conflict analysis loads what the trail names. | [`sat-core.md`](sat-core.md) §1 | `nixie-sat solver::binary_reason_tests::a_binary_implication_cites_its_clause_as_the_reason`; `nixie-sat solver::binary_reason_tests::the_contraposed_implication_cites_the_same_clause` |
| I13 | **A budget's end is a verdict, the stack's included.** A recursive walker refused a level of the stack budget returns a stand-in; the check answers `unknown`, names the budget, publishes nothing, and stays so until `reset`. | [`solver.md`](solver.md) §9, [`verification.md`](verification.md) §2.8 | `nixie-solver stack_budget::a_check_that_spends_the_budget_answers_unknown_and_names_it`; `nixie-solver stack_budget::a_solver_that_spent_its_budget_stays_unknown_until_it_is_reset`; `nixie-solver stack_budget::a_check_whose_walk_fits_the_budget_is_answered`; `nixie-solver stack_budget::an_adder_chain_that_overflowed_a_small_stack_now_ends_in_unknown`; `nixie-tla-syntax stack_budget::a_deeply_nested_algorithm_is_the_budget_s_error_once_it_is_spent`; `nixie-tla-syntax stack_budget::a_deeply_nested_algorithm_translates_with_the_budget_lifted`; `nixie-base stack::tests::a_walk_is_refused_before_the_stack_runs_out_and_the_refusal_is_taken_once`; `nixie-base stack::tests::a_guarded_walk_on_a_small_stack_stops_at_its_budget` |

## 2. Rules

1. An invariant enters the ledger with its first test; a soundness fix
   enters with the test that fails without it
   ([`verification.md`](verification.md) §2.2), and that test's name joins
   the row the fix belongs to.
2. A row names tests by their `cargo nextest` names, and nothing else: a
   script, a bench or a recipe is named in prose where no test can hold the
   invariant (I8's gate), never in place of a test that could.
3. `just ledger-gate` fails on a row with no named test, on a name whose
   function is not in the tree, and on a census row (the record) whose
   study or pin is missing.
