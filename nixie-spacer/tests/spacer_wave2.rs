//! Wave-2 integration tests for nixie-spacer.
//!
//! Covers:
//! * SP-01 – inductive (MIC) generalization is wired into the PDR engine: a
//!   safe instance still verifies with generalization enabled.
//! * The unsafe path still surfaces a concrete counterexample.

use nixie_core::TermManager;
use nixie_spacer::chc::{ChcSystem, PredicateApp};
use nixie_spacer::pdr::{Spacer, SpacerConfig, SpacerResult};

/// Build a safe single-predicate linear system:
/// `x = 0 => Inv(x)`, `Inv(x) ∧ x' = x + 1 ∧ x' < 10 => Inv(x')`,
/// query `Inv(x) ∧ x < 0 => false`. The invariant `x >= 0` proves safety.
fn build_safe_system(terms: &mut TermManager) -> ChcSystem {
    let mut system = ChcSystem::new();
    let inv = system.declare_predicate("Inv", [terms.sorts.int_sort]);

    let x = terms.mk_var("x", terms.sorts.int_sort);
    let zero = terms.mk_int(0);
    let init = terms.mk_eq(x, zero);
    system.add_init_rule([("x".to_string(), terms.sorts.int_sort)], init, inv, [x]);

    let xp = terms.mk_var("x'", terms.sorts.int_sort);
    let one = terms.mk_int(1);
    let ten = terms.mk_int(10);
    let x_plus_one = terms.mk_add([x, one]);
    let step = terms.mk_eq(xp, x_plus_one);
    let bound = terms.mk_lt(xp, ten);
    let trans = terms.mk_and([step, bound]);
    system.add_transition_rule(
        [
            ("x".to_string(), terms.sorts.int_sort),
            ("x'".to_string(), terms.sorts.int_sort),
        ],
        [PredicateApp::new(inv, [x])],
        trans,
        inv,
        [xp],
    );

    let neg = terms.mk_lt(x, zero);
    system.add_query(
        [("x".to_string(), terms.sorts.int_sort)],
        [PredicateApp::new(inv, [x])],
        neg,
    );
    system
}

/// Build an unsafe system: `x = 0 => Inv(x)`, `Inv(x) ∧ x' = x + 1 => Inv(x')`,
/// query `Inv(x) ∧ x = 2 => false`. `x = 2` is reachable in two steps.
fn build_unsafe_system(terms: &mut TermManager) -> ChcSystem {
    let mut system = ChcSystem::new();
    let inv = system.declare_predicate("Inv", [terms.sorts.int_sort]);

    let x = terms.mk_var("x", terms.sorts.int_sort);
    let zero = terms.mk_int(0);
    let init = terms.mk_eq(x, zero);
    system.add_init_rule([("x".to_string(), terms.sorts.int_sort)], init, inv, [x]);

    let xp = terms.mk_var("x'", terms.sorts.int_sort);
    let one = terms.mk_int(1);
    let x_plus_one = terms.mk_add([x, one]);
    let trans = terms.mk_eq(xp, x_plus_one);
    system.add_transition_rule(
        [
            ("x".to_string(), terms.sorts.int_sort),
            ("x'".to_string(), terms.sorts.int_sort),
        ],
        [PredicateApp::new(inv, [x])],
        trans,
        inv,
        [xp],
    );

    let two = terms.mk_int(2);
    let bad = terms.mk_eq(x, two);
    system.add_query(
        [("x".to_string(), terms.sorts.int_sort)],
        [PredicateApp::new(inv, [x])],
        bad,
    );
    system
}

#[test]
fn safe_instance_verifies_with_generalization_enabled() {
    let mut terms = TermManager::new();
    let system = build_safe_system(&mut terms);

    let config = SpacerConfig {
        use_inductive_gen: true,
        ..SpacerConfig::default()
    };
    let mut spacer = Spacer::with_config(&mut terms, &system, config);
    let result = spacer.solve();
    assert_eq!(
        result.ok(),
        Some(SpacerResult::Safe),
        "safe instance must verify with inductive generalization on"
    );
}

#[test]
fn unsafe_instance_yields_counterexample() {
    let mut terms = TermManager::new();
    let system = build_unsafe_system(&mut terms);

    let mut spacer = Spacer::new(&mut terms, &system);
    let result = spacer.solve();
    assert_eq!(
        result.ok(),
        Some(SpacerResult::Unsafe),
        "x = 2 is reachable, so the system is unsafe"
    );
    assert!(
        spacer.counterexample().is_some(),
        "an Unsafe verdict must carry a concrete counterexample trace"
    );
}
