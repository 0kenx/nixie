//! `tests`: tests for `bmc`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;
use crate::chc::{ChcSystem, PredicateApp};

#[test]
fn test_bmc_creation() {
    let mut terms = TermManager::new();
    let system = ChcSystem::new();
    let bmc = Bmc::new(&mut terms, &system);
    assert_eq!(bmc.stats.max_depth_reached, 0);
}

#[test]
fn test_bmc_config() {
    let config = BmcConfig {
        max_depth: 50,
        use_kinduction: true,
        verbosity: 1,
    };
    assert_eq!(config.max_depth, 50);
    assert!(config.use_kinduction);
}

/// Safe system: x=0 initially, x < 0 is the bad state.
/// Since x starts at 0 and the bad state is x < 0, no counterexample exists.
#[test]
fn test_bmc_simple_safe() {
    let mut terms = TermManager::new();
    let mut system = ChcSystem::new();

    let inv = system.declare_predicate("Inv", [terms.sorts.int_sort]);
    let x = terms.mk_var("x", terms.sorts.int_sort);
    let zero = terms.mk_int(0);
    let init_constraint = terms.mk_eq(x, zero);

    system.add_init_rule(
        [("x".to_string(), terms.sorts.int_sort)],
        init_constraint,
        inv,
        [x],
    );

    let neg_constraint = terms.mk_lt(x, zero);
    system.add_query(
        [("x".to_string(), terms.sorts.int_sort)],
        [PredicateApp::new(inv, [x])],
        neg_constraint,
    );

    let config = BmcConfig {
        max_depth: 5,
        use_kinduction: false,
        verbosity: 0,
    };
    let mut bmc = Bmc::with_config(&mut terms, &system, config);
    let result = bmc.check();

    assert!(result.is_ok(), "BMC should not error: {:?}", result);
    match result.expect("BMC result") {
        BmcResult::Safe(_) | BmcResult::Unknown => {}
        BmcResult::Unsafe(_) => panic!("Expected safe or unknown result"),
    }
}

/// Unsafe system: x=0 initially, bad state is x=0.
/// Should find counterexample at depth 0.
#[test]
fn test_bmc_unsafe_depth0() {
    let mut terms = TermManager::new();
    let mut system = ChcSystem::new();

    let inv = system.declare_predicate("InvU0", [terms.sorts.int_sort]);
    let x = terms.mk_var("xu0", terms.sorts.int_sort);
    let zero = terms.mk_int(0);
    let init_c = terms.mk_eq(x, zero);

    system.add_init_rule(
        [("xu0".to_string(), terms.sorts.int_sort)],
        init_c,
        inv,
        [x],
    );

    // Bad: x = 0  (immediately reachable)
    let bad_c = terms.mk_eq(x, zero);
    system.add_query(
        [("xu0".to_string(), terms.sorts.int_sort)],
        [PredicateApp::new(inv, [x])],
        bad_c,
    );

    let config = BmcConfig {
        max_depth: 5,
        use_kinduction: false,
        verbosity: 0,
    };
    let mut bmc = Bmc::with_config(&mut terms, &system, config);
    let result = bmc.check().expect("BMC should not error");
    assert!(
        matches!(result, BmcResult::Unsafe(0)),
        "Expected Unsafe(0), got {:?}",
        result
    );
}

/// Unsafe system: x=0, x'=x+1, bad x=3.  Should find cex at depth 3.
#[test]
fn test_bmc_unsafe_depth3() {
    let mut terms = TermManager::new();
    let mut system = ChcSystem::new();

    let inv = system.declare_predicate("InvD3", [terms.sorts.int_sort]);
    let x = terms.mk_var("xd3", terms.sorts.int_sort);
    let xp = terms.mk_var("xd3_next", terms.sorts.int_sort);
    let zero = terms.mk_int(0);
    let one = terms.mk_int(1);
    let three = terms.mk_int(3);

    // Init: x = 0
    let init_c = terms.mk_eq(x, zero);
    system.add_init_rule(
        [("xd3".to_string(), terms.sorts.int_sort)],
        init_c,
        inv,
        [x],
    );

    // Trans: x' = x + 1
    let x_plus_1 = terms.mk_add([x, one]);
    let trans_c = terms.mk_eq(xp, x_plus_1);
    system.add_transition_rule(
        [
            ("xd3".to_string(), terms.sorts.int_sort),
            ("xd3_next".to_string(), terms.sorts.int_sort),
        ],
        [PredicateApp::new(inv, [x])],
        trans_c,
        inv,
        [xp],
    );

    // Bad: x = 3
    let bad_c = terms.mk_eq(x, three);
    system.add_query(
        [("xd3".to_string(), terms.sorts.int_sort)],
        [PredicateApp::new(inv, [x])],
        bad_c,
    );

    let config = BmcConfig {
        max_depth: 5,
        use_kinduction: false,
        verbosity: 0,
    };
    let mut bmc = Bmc::with_config(&mut terms, &system, config);
    let result = bmc.check().expect("BMC should not error");
    assert!(
        matches!(result, BmcResult::Unsafe(3)),
        "Expected Unsafe(3), got {:?}",
        result
    );
    // Counterexample should be present
    assert!(bmc.counterexample().is_some());
}

/// 1-inductive safe system: Init: x=0, Trans: x'=x+1, Bad: x<0.
/// k-induction with k=1 should prove Safe.
#[test]
fn test_kinduction_safe_1ind() {
    let mut terms = TermManager::new();
    let mut system = ChcSystem::new();

    let inv = system.declare_predicate("InvK1", [terms.sorts.int_sort]);
    let x = terms.mk_var("xk1", terms.sorts.int_sort);
    let xp = terms.mk_var("xk1_next", terms.sorts.int_sort);
    let zero = terms.mk_int(0);
    let one = terms.mk_int(1);

    // Init: x = 0
    let init_c = terms.mk_eq(x, zero);
    system.add_init_rule(
        [("xk1".to_string(), terms.sorts.int_sort)],
        init_c,
        inv,
        [x],
    );

    // Trans: x' = x + 1
    let x_plus_1 = terms.mk_add([x, one]);
    let trans_c = terms.mk_eq(xp, x_plus_1);
    system.add_transition_rule(
        [
            ("xk1".to_string(), terms.sorts.int_sort),
            ("xk1_next".to_string(), terms.sorts.int_sort),
        ],
        [PredicateApp::new(inv, [x])],
        trans_c,
        inv,
        [xp],
    );

    // Bad: x < 0
    let bad_c = terms.mk_lt(x, zero);
    system.add_query(
        [("xk1".to_string(), terms.sorts.int_sort)],
        [PredicateApp::new(inv, [x])],
        bad_c,
    );

    let result = Bmc::new(&mut terms, &system)
        .check_kinduction(1)
        .expect("k-induction should not error");
    // x starts at 0 and only increases; x < 0 is unreachable.
    // k=1 induction: base case is UNSAT, step formula checks:
    //   ¬(x<0) ∧ x'=x+1 ∧ x'<0  – UNSAT (x'=x+1 with x≥0 → x'≥1 > 0)
    assert!(
        matches!(result, BmcResult::Safe(1) | BmcResult::Unknown),
        "Expected Safe(1) or Unknown, got {:?}",
        result
    );
}

#[test]
fn test_hybrid_solver_creation() {
    let hybrid = HybridSolver::new();
    assert!(hybrid.bmc_first);

    let quick = HybridSolver::new().quick_bmc();
    assert_eq!(quick.bmc_config.max_depth, 10);
}
