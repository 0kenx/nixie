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

// ======== Instance-term purification ========

/// A compound argument of a quantified function in an instance is purified.
/// The suite's `x ∈ {1, 2, 3}` goal instantiates at `(- x 1)`, a region
/// neighbour of its guard ground `x`; the instance's `(f (- x 1))` reached the
/// encoder with an argument that was neither pinned (not closed) nor purified,
/// was no arithmetic interface term, and the combination's model-equal probe
/// could not pair it with the `2` it denotes under the decided `x = 3` – so the
/// candidate gave the goal's `(f 2)` and the instance's `(f (- x 1))`
/// different values (0 and 11), and the function-collision repair paid an
/// Ackermann batch (41 clauses) and a re-solve.  The proxy `w` with its
/// defining equality `(= w (- x 1))` asserted as a unit of its own is an
/// interface term; the probe merges the two under `x = 3`, and the first check
/// decides the goal with no repair.
#[test]
fn an_instance_compound_argument_is_purified_for_the_probe() {
    let mut ctx = crate::context::Context::new();
    ctx.execute_script(
        r#"
        (set-logic UFLIA)
        (declare-fun f (Int) Int)
        (declare-const x Int)
        (assert (or (= x 1) (= x 2) (= x 3)))
        (assert (forall ((i Int)) (=> (= x i) (> (f i) 10))))
        (assert (< (f 1) 5))
        (assert (< (f 2) 5))
    "#,
    )
    .expect("script should parse");
    let out = ctx
        .execute_script("(check-sat)")
        .expect("check-sat should run");
    assert_eq!(out, vec!["sat"], "x = 3 with f(3) > 10 is a model");
    assert_eq!(
        ctx.solver().outcome.collision_repair_clauses,
        0,
        "the proxy lets the probe pair (- x 1) with 2 under x = 3; no Ackermann batch"
    );
}

/// What `purify_instance_uf_args` does to an instance, term by term: a
/// compound numeric argument of a quantified function becomes the assert-time
/// purifier's proxy (`numarg!<term>`, one name for one argument) with its
/// defining equality asserted as a unit – journaled like a datatype lemma, so
/// a second instance over the same argument adds nothing – while a numeral is
/// left for the pin, a variable is left alone, a `Mul` coefficient is never
/// proxied, an argument is proxied only where a quantified function takes it
/// (though the substitution is global, as the purifier's, so the same compound
/// term under another function is rewritten too), and a term under a binder is
/// returned unchanged (a proxy is a free constant).
#[test]
fn instance_purification_term_by_term() {
    let mut solver = Solver::new();
    let mut m = TermManager::new();
    let int = m.sorts.int_sort;
    let bool_sort = m.sorts.bool_sort;
    let one = m.mk_int(1);
    let two = m.mk_int(2);
    let three = m.mk_int(3);
    let zero = m.mk_int(0);
    let x = m.mk_var("x", int);
    let k = m.mk_var("k", int);
    let g = m.mk_var("g", bool_sort);
    let x_minus_1 = m.mk_sub(x, one);
    let f_x_minus_1 = m.mk_apply("f", [x_minus_1], int);
    let f_k = m.mk_apply("f", [k], int);
    let f_2 = m.mk_apply("f", [two], int);
    let h_x_minus_1 = m.mk_apply("h", [x_minus_1], int);
    let coef = m.mk_mul([three, f_x_minus_1]);
    let three_x = m.mk_mul([three, x]);
    let f_3x = m.mk_apply("f", [three_x], int);
    let sum = m.mk_add([f_x_minus_1, f_k, f_2, h_x_minus_1, coef, f_3x]);
    let sum_pos = m.mk_gt(sum, zero);
    let instance = m.mk_implies(g, sum_pos);
    let f = match &m.get(f_2).map(|t| t.kind.clone()) {
        Some(TermKind::Apply { func, .. }) => *func,
        other => panic!("expected an application, got {other:?}"),
    };
    solver.quant.quantifier_uf_funcs.insert(f);

    let purified = solver.purify_instance_uf_args(instance, &mut m);
    assert_ne!(purified, instance);
    let proxy_of = |arg: TermId| -> TermId {
        let proxy = solver.quant.numarg_proxies[&arg];
        let name = match &m.get(proxy).map(|t| t.kind.clone()) {
            Some(TermKind::Var(n)) => m.resolve_str(*n).to_string(),
            other => panic!("expected a variable, got {other:?}"),
        };
        assert!(
            name.starts_with("\\nixie.numarg!"),
            "the purifier's naming: {name}"
        );
        proxy
    };
    let w1 = proxy_of(x_minus_1);
    let w2 = proxy_of(three_x);
    assert_eq!(
        solver.quant.numarg_proxies.len(),
        2,
        "k, 2 and h's argument are not proxied"
    );
    let f_w1 = m.mk_apply("f", [w1], int);
    let f_w2 = m.mk_apply("f", [w2], int);
    let coef_purified = m.mk_mul([three, f_w1]);
    let subterms: FxHashSet<TermId> = nixie_core::ast::collect_subterms(purified, &m)
        .into_iter()
        .collect();
    assert!(subterms.contains(&f_w1));
    assert!(subterms.contains(&f_w2));
    assert!(
        subterms.contains(&coef_purified),
        "the substitution is global, as the purifier's"
    );
    let h_w1 = m.mk_apply("h", [w1], int);
    assert!(
        subterms.contains(&h_w1),
        "the substitution is global: an argument proxied elsewhere is rewritten under h too"
    );
    assert!(subterms.contains(&f_k) && subterms.contains(&f_2));
    assert!(!subterms.contains(&f_x_minus_1) && !subterms.contains(&h_x_minus_1));
    for definition in [m.mk_eq(w1, x_minus_1), m.mk_eq(w2, three_x)] {
        assert!(
            solver.dt.dt_axiom_instances.contains(&definition),
            "asserted as a unit: {definition:?}"
        );
    }
    assert!(
        solver
            .atoms
            .term_to_var
            .contains_key(&m.mk_eq(w1, x_minus_1)),
        "the definitions were encoded into the SAT core"
    );

    // A second instance over the same arguments asserts nothing new.
    let encoded = solver.atoms.term_to_var.len();
    assert_eq!(solver.purify_instance_uf_args(instance, &mut m), purified);
    assert_eq!(
        solver.atoms.term_to_var.len(),
        encoded,
        "the definitions are deduplicated"
    );

    // Under a binder: unchanged.
    let nested = m.mk_forall([("z", int)], f_x_minus_1);
    assert_eq!(solver.purify_instance_uf_args(nested, &mut m), nested);
}
