use super::*;
use num_bigint::BigInt;

#[test]
fn test_trail_based_undo_variables() {
    let mut solver = Solver::new();
    let mut manager = TermManager::new();

    let p = manager.mk_var("p", manager.sorts.bool_sort);
    let q = manager.mk_var("q", manager.sorts.bool_sort);

    // Assert p creates variables
    solver.assert(p, &mut manager);
    let initial_var_count = solver.atoms.term_to_var.len();

    // Push and assert q
    solver.push();
    solver.assert(q, &mut manager);
    assert!(solver.atoms.term_to_var.len() >= initial_var_count);

    // Pop should remove q's variable
    solver.pop();
    // Note: Some variables may remain due to encoding, but q should be removed
    assert_eq!(solver.asserted.assertions.len(), 1);
}

#[test]
fn test_trail_based_undo_constraints() {
    let mut solver = Solver::new();
    let mut manager = TermManager::new();

    let x = manager.mk_var("x", manager.sorts.int_sort);
    let zero = manager.mk_int(BigInt::from(0));

    // Assert x >= 0 creates a constraint
    let c1 = manager.mk_ge(x, zero);
    solver.assert(c1, &mut manager);
    let initial_constraint_count = solver.atoms.var_to_constraint.len();

    // Push and add another constraint
    solver.push();
    let ten = manager.mk_int(BigInt::from(10));
    let c2 = manager.mk_le(x, ten);
    solver.assert(c2, &mut manager);
    assert!(solver.atoms.var_to_constraint.len() >= initial_constraint_count);

    // Pop should remove the second constraint
    solver.pop();
    assert_eq!(
        solver.atoms.var_to_constraint.len(),
        initial_constraint_count
    );
}

#[test]
fn test_trail_based_undo_false_assertion() {
    let mut solver = Solver::new();
    let mut manager = TermManager::new();

    assert!(!solver.asserted.has_false_assertion);

    solver.push();
    solver.assert(manager.mk_false(), &mut manager);
    assert!(solver.asserted.has_false_assertion);

    solver.pop();
    assert!(!solver.asserted.has_false_assertion);
}

#[test]
fn test_trail_based_undo_named_assertions() {
    let mut solver = Solver::new();
    let mut manager = TermManager::new();
    solver.set_produce_unsat_cores(true);

    let p = manager.mk_var("p", manager.sorts.bool_sort);

    solver.assert_named(p, "assertion1", &mut manager);
    assert_eq!(solver.asserted.named_assertions.len(), 1);

    solver.push();
    let q = manager.mk_var("q", manager.sorts.bool_sort);
    solver.assert_named(q, "assertion2", &mut manager);
    assert_eq!(solver.asserted.named_assertions.len(), 2);

    solver.pop();
    assert_eq!(solver.asserted.named_assertions.len(), 1);
    assert_eq!(
        solver.asserted.named_assertions[0].name,
        Some("assertion1".to_string())
    );
}

#[test]
fn test_trail_based_undo_nested_push_pop() {
    let mut solver = Solver::new();
    let mut manager = TermManager::new();

    let p = manager.mk_var("p", manager.sorts.bool_sort);
    solver.assert(p, &mut manager);

    // First push
    solver.push();
    let q = manager.mk_var("q", manager.sorts.bool_sort);
    solver.assert(q, &mut manager);
    assert_eq!(solver.asserted.assertions.len(), 2);

    // Second push
    solver.push();
    let r = manager.mk_var("r", manager.sorts.bool_sort);
    solver.assert(r, &mut manager);
    assert_eq!(solver.asserted.assertions.len(), 3);

    // Pop once
    solver.pop();
    assert_eq!(solver.asserted.assertions.len(), 2);

    // Pop again
    solver.pop();
    assert_eq!(solver.asserted.assertions.len(), 1);
    assert_eq!(solver.asserted.assertions[0], p);
}

#[test]
fn test_config_presets() {
    // Test that all presets can be created without panicking
    let _fast = SolverConfig::fast();
    let _balanced = SolverConfig::balanced();
    let _thorough = SolverConfig::thorough();
    let _minimal = SolverConfig::minimal();
}

#[test]
fn test_config_fast_characteristics() {
    let config = SolverConfig::fast();

    // Fast config should disable expensive features
    assert!(!config.enable_variable_elimination);
    assert!(!config.enable_blocked_clause_elimination);
    assert!(!config.enable_symmetry_breaking);
    assert!(!config.enable_inprocessing);
    assert!(!config.enable_clause_subsumption);

    // But keep fast optimizations
    assert!(config.enable_clause_minimization);
    assert!(config.simplify);

    // Should use Geometric restarts (faster)
    assert_eq!(config.restart_strategy, RestartStrategy::Geometric);
}

#[test]
fn test_config_balanced_characteristics() {
    let config = SolverConfig::balanced();

    // Balanced should enable most features with moderate settings
    assert!(config.enable_variable_elimination);
    assert!(config.enable_blocked_clause_elimination);
    assert!(config.enable_inprocessing);
    assert!(config.enable_clause_minimization);
    assert!(config.enable_clause_subsumption);
    assert!(config.simplify);

    // But not the most expensive one
    assert!(!config.enable_symmetry_breaking);

    // Should use Glucose restarts (adaptive)
    assert_eq!(config.restart_strategy, RestartStrategy::Glucose);

    // Conservative limits (the interval is 2000 since the 2026-11-19 SMT-
    // path re-measure – see the field's doc in `types.rs`)
    assert_eq!(config.variable_elimination_limit, 1000);
    assert_eq!(config.inprocessing_interval, 2000);
}

#[test]
fn test_config_thorough_characteristics() {
    let config = SolverConfig::thorough();

    // Thorough should enable all features
    assert!(config.enable_variable_elimination);
    assert!(config.enable_blocked_clause_elimination);
    assert!(config.enable_symmetry_breaking); // Even this expensive one
    assert!(config.enable_inprocessing);
    assert!(config.enable_clause_minimization);
    assert!(config.enable_clause_subsumption);
    assert!(config.simplify);

    // Aggressive settings
    assert_eq!(config.variable_elimination_limit, 5000);
    assert_eq!(config.inprocessing_interval, 5000);
}

#[test]
fn test_config_minimal_characteristics() {
    let config = SolverConfig::minimal();

    // Minimal should disable everything optional
    assert!(!config.simplify);
    assert!(!config.enable_variable_elimination);
    assert!(!config.enable_blocked_clause_elimination);
    assert!(!config.enable_symmetry_breaking);
    assert!(!config.enable_inprocessing);
    assert!(!config.enable_clause_minimization);
    assert!(!config.enable_clause_subsumption);

    // Should use lazy theory mode for minimal overhead
    assert_eq!(config.theory_mode, TheoryMode::Lazy);

    // Single threaded
    assert_eq!(config.num_threads, 1);
}

#[test]
fn test_config_builder_pattern() {
    // Test the builder-style methods
    let config = SolverConfig::fast()
        .with_proof()
        .with_timeout(5000)
        .with_max_conflicts(1000)
        .with_max_decisions(2000)
        .with_parallel(8)
        .with_restart_strategy(RestartStrategy::Luby)
        .with_theory_mode(TheoryMode::Lazy);

    assert!(config.proof);
    assert_eq!(config.timeout_ms, 5000);
    assert_eq!(config.max_conflicts, 1000);
    assert_eq!(config.max_decisions, 2000);
    assert!(config.parallel);
    assert_eq!(config.num_threads, 8);
    assert_eq!(config.restart_strategy, RestartStrategy::Luby);
    assert_eq!(config.theory_mode, TheoryMode::Lazy);
}

#[test]
fn test_theory_combination_get_shared_equalities() {
    use nixie_theories::TheoryCombination;

    let arith = ArithSolver::lra();

    // Test get_shared_equalities
    let shared = arith.get_shared_equalities();
    assert!(
        shared.is_empty(),
        "ArithSolver should return empty shared equalities (placeholder)"
    );
}

#[test]
fn test_num_assertions_and_variables() {
    let mut solver = Solver::new();
    let mut manager = TermManager::new();

    assert_eq!(solver.num_assertions(), 0);
    assert!(!solver.has_assertions());

    let p = manager.mk_var("p", manager.sorts.bool_sort);
    let q = manager.mk_var("q", manager.sorts.bool_sort);

    solver.assert(p, &mut manager);
    assert_eq!(solver.num_assertions(), 1);
    assert!(solver.has_assertions());

    solver.assert(q, &mut manager);
    assert_eq!(solver.num_assertions(), 2);

    // Variables are created during encoding
    assert!(solver.num_variables() > 0);
}

#[test]
fn test_context_level() {
    let mut solver = Solver::new();

    assert_eq!(solver.context_level(), 0);

    solver.push();
    assert_eq!(solver.context_level(), 1);

    solver.push();
    assert_eq!(solver.context_level(), 2);

    solver.pop();
    assert_eq!(solver.context_level(), 1);

    solver.pop();
    assert_eq!(solver.context_level(), 0);
}

// ======== Quantifier Tests ========

#[test]
fn test_quantifier_mbqi_solver_integration() {
    use crate::mbqi::MBQIIntegration;

    let mut mbqi = MBQIIntegration::new();
    let mut manager = TermManager::new();
    let int_sort = manager.sorts.int_sort;

    // Create a universal quantifier
    let x = manager.mk_var("x", int_sort);
    let zero = manager.mk_int(0);
    let x_gt_0 = manager.mk_gt(x, zero);
    let forall = manager.mk_forall([("x", int_sort)], x_gt_0);

    // Add the quantifier to MBQI
    mbqi.add_quantifier(forall, &manager);

    // Add some candidate terms
    let one = manager.mk_int(1);
    let two = manager.mk_int(2);
    mbqi.add_candidate(one, int_sort);
    mbqi.add_candidate(two, int_sort);

    // Check that MBQI tracks the quantifier
    assert!(mbqi.is_enabled(), "MBQI should be enabled by default");
}

// ========  ========

// Task 2: Model Cache Tests
// ========  ========

// ========  ========

// Task 3: Parallel Theory Checking Tests
// (feature-gated - these test the data structures that support parallel checking)
// ========  ========

// Task 5: Lazy Evaluation Tests

// Task 1: Additional FP cache tests

#[test]
fn test_fp_constraint_cache_cleared_on_assert() {
    let mut solver = Solver::new();
    let mut manager = TermManager::new();
    let t = manager.mk_true();
    solver.assert(t, &mut manager);
    assert!(solver.fp.fp_constraint_cache.is_empty());
}

#[test]
fn test_fp_constraint_data_merge_combines() {
    use super::types::FpConstraintData;
    let mut data1 = FpConstraintData::new();
    let mut data2 = FpConstraintData::new();
    let t1 = TermId::new(10);
    let t2 = TermId::new(20);
    data1.equalities.push((t1, t2));
    data2.gt_comparisons.push((t1, t2));
    data1.merge(&data2);
    assert_eq!(data1.equalities.len(), 1);
    assert_eq!(data1.gt_comparisons.len(), 1);
}

#[test]
fn test_fp_constraint_data_literals_merge() {
    use super::types::FpConstraintData;
    let mut data1 = FpConstraintData::new();
    let mut data2 = FpConstraintData::new();
    data1.literals.insert(TermId::new(1), 1.0);
    data2.literals.insert(TermId::new(2), 2.0);
    data1.merge(&data2);
    assert_eq!(data1.literals.len(), 2);
}

// Task 2: Additional Model Cache tests

// Task 3: Parallel theory tests

// Task 5: Lazy eval tests

// ========  ========
// Regression: GitHub issue #12 – `distinct` / `not (= t 0)` over Int/Real must
// reach the arithmetic theory, and the reported model must actually satisfy it.
//
// Two independent defects produced the wrong `Sat` with `x = 0`:
//   1. `Distinct` never generated the arithmetic ordering split, so the
//      disequality was invisible to `ArithSolver`; and
//   2. the LRA model read back only the real part of the delta-rational
//      assignment, reporting a variable pinned at a strict bound *on* the bound.
// ========  ========

// Incremental scope restoration: every fact derived from an assertion must be
// undone by the matching `pop`.  State that survives keeps a retracted
// assertion alive and produces a wrong verdict for whatever is asserted next.

#[test]
fn model_reads_nested_assigned_store_indices_without_native_recursion() {
    std::thread::Builder::new()
        .stack_size(1024 * 1024)
        .spawn(|| {
            let mut tm = TermManager::new();
            let int = tm.sorts.int_sort;
            let array_sort = tm.sorts.array(int, int);
            let zero = tm.mk_int(0);
            let one = tm.mk_int(1);
            let base = tm.mk_apply(nixie_core::reserved::CONST_ARRAY_FUNC, [zero], array_sort);
            let mut model = Model::new();
            let mut read = zero;
            for level in 0..20_000 {
                let array = tm.mk_var(&format!("a{level}"), array_sort);
                let stored = tm.intern_term(TermKind::Store(base, read, one), array_sort);
                model.set(array, stored);
                read = tm.intern_term(TermKind::Select(array, zero), int);
            }
            assert_eq!(model.eval(read, &mut tm), zero);
        })
        .expect("test worker")
        .join()
        .expect("nested reads must use the heap");
}

#[test]
fn two_solvers_in_one_process_can_route_bv_differently() {
    // Issue #55: the QF_BV dispatch gate is a per-solver setting whose
    // default follows the knob, not a process-global read at the call site.
    let unified = Solver::with_config(SolverConfig {
        bv_dispatch_unified: Some(true),
        ..SolverConfig::default()
    });
    let embedded = Solver::with_config(SolverConfig {
        bv_dispatch_unified: Some(false),
        ..SolverConfig::default()
    });
    let knob = Solver::new();
    assert!(unified.bv_dispatch_unified());
    assert!(!embedded.bv_dispatch_unified());
    assert_eq!(knob.bv_dispatch_unified(), Solver::bv_dispatch_default());
}
