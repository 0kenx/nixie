//! `tests`: tests for `lia2card`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;
use crate::ast::TermManager;

#[test]
fn test_lia2card_config_default() {
    let config = Lia2CardConfig::default();
    assert_eq!(config.encoding, CardinalityEncoding::SequentialCounter);
    assert_eq!(config.sequential_counter_threshold, 100);
    assert!(config.use_commander_for_amo);
}

#[test]
fn test_cardinality_constraint_types() {
    let vars = vec![];

    let amo = CardinalityConstraint::AtMost {
        k: 1,
        vars: vars.clone(),
    };
    let alo = CardinalityConstraint::AtLeast {
        k: 1,
        vars: vars.clone(),
    };
    let eo = CardinalityConstraint::Exactly { k: 1, vars };

    // Just ensure they compile and debug correctly
    assert!(format!("{:?}", amo).contains("AtMost"));
    assert!(format!("{:?}", alo).contains("AtLeast"));
    assert!(format!("{:?}", eo).contains("Exactly"));
}

#[test]
fn test_lia2card_identify_zero_one_vars() {
    let mut manager = TermManager::new();
    let int_sort = manager.sorts.int_sort;

    // Create x >= 0 and x <= 1
    let x = manager.mk_var("x", int_sort);
    let c0 = manager.mk_int(BigInt::from(0));
    let c1 = manager.mk_int(BigInt::from(1));
    let ge = manager.mk_ge(x, c0);
    let le = manager.mk_le(x, c1);

    let goal = Goal::new(vec![ge, le]);
    let mut tactic = Lia2CardTactic::new(&mut manager);
    tactic.identify_zero_one_vars(&goal.assertions);

    // x should be identified as 0-1 bounded
    assert!(!tactic.zero_one_vars.is_empty());
}

#[test]
fn test_lia2card_extract_sum() {
    let mut manager = TermManager::new();
    let int_sort = manager.sorts.int_sort;

    let x = manager.mk_var("x", int_sort);
    let y = manager.mk_var("y", int_sort);
    let sum = manager.mk_add([x, y]);

    let tactic = Lia2CardTactic::new(&mut manager);
    let vars = tactic.extract_sum(sum);

    assert!(vars.is_some());
    assert_eq!(vars.expect("test operation should succeed").len(), 2);
}

#[test]
fn test_lia2card_encode_amo_pairwise() {
    let mut manager = TermManager::new();
    let bool_sort = manager.sorts.bool_sort;

    let x = manager.mk_var("x", bool_sort);
    let y = manager.mk_var("y", bool_sort);
    let z = manager.mk_var("z", bool_sort);
    let vars = vec![x, y, z];

    let mut tactic = Lia2CardTactic::new(&mut manager);
    let clauses = tactic.encode_amo_pairwise(&vars);

    // Pairwise for 3 vars should produce 3 clauses: (xy), (xz), (yz)
    assert_eq!(clauses.len(), 3);
}

#[test]
fn test_lia2card_not_applicable() {
    let mut manager = TermManager::new();
    let int_sort = manager.sorts.int_sort;

    // Create x + y = 5 without 0-1 bounds
    let x = manager.mk_var("x", int_sort);
    let y = manager.mk_var("y", int_sort);
    let sum = manager.mk_add([x, y]);
    let c5 = manager.mk_int(BigInt::from(5));
    let eq = manager.mk_eq(sum, c5);

    let goal = Goal::new(vec![eq]);
    let mut tactic = Lia2CardTactic::new(&mut manager);
    let result = tactic.apply_mut(&goal);

    assert!(matches!(result, Ok(TacticResult::NotApplicable)));
}

#[test]
fn test_stateless_wrapper() {
    let tactic = StatelessLia2CardTactic::new();
    assert_eq!(tactic.name(), "lia2card");

    let goal = Goal::empty();
    let result = tactic.apply(&goal);
    assert!(matches!(result, Ok(TacticResult::NotApplicable)));
}
