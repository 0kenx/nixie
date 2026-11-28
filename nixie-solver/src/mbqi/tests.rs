//! `tests`: tests for `mbqi`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;
use nixie_core::interner::Key;

#[test]
fn test_quantified_formula_creation() {
    let qf = QuantifiedFormula::new(TermId::new(1), SmallVec::new(), TermId::new(2), true);
    assert!(qf.is_universal);
    assert_eq!(qf.instantiation_count, 0);
    assert!(qf.can_instantiate());
}

#[test]
fn test_quantified_formula_priority() {
    let mut qf = QuantifiedFormula::with_params(
        TermId::new(1),
        SmallVec::new(),
        TermId::new(2),
        true,
        100,
        2.0,
    );
    let initial_priority = qf.priority_score();
    qf.record_instantiation();
    let after_priority = qf.priority_score();
    // Priority should decrease after instantiation
    assert!(after_priority < initial_priority);
}

#[test]
fn test_instantiation_binding_key() {
    let mut subst = FxHashMap::default();
    subst.insert(
        Spur::try_from_usize(1).expect("valid spur"),
        TermId::new(10),
    );
    subst.insert(
        Spur::try_from_usize(2).expect("valid spur"),
        TermId::new(20),
    );

    let inst = Instantiation::new(TermId::new(1), subst, TermId::new(3), 0);
    let key = inst.binding_key();
    assert_eq!(key.len(), 2);
    // Should be sorted
    assert!(key[0].0 <= key[1].0);
}

#[test]
fn test_mbqi_result_predicates() {
    let sat = MBQIResult::Satisfied;
    assert!(sat.is_sat());
    assert!(!sat.is_unsat());
    assert!(!sat.has_instantiations());

    let conflict = MBQIResult::Conflict {
        quantifier: TermId::new(1),
        reason: vec![],
    };
    assert!(!conflict.is_sat());
    assert!(conflict.is_unsat());

    let inst = MBQIResult::NewInstantiations(vec![]);
    assert!(inst.has_instantiations());
    assert_eq!(inst.num_instantiations(), 0);
}

#[test]
fn test_stats_initialization() {
    let stats = MBQIStats::new();
    assert_eq!(stats.num_quantifiers, 0);
    assert_eq!(stats.total_instantiations, 0);
    assert_eq!(stats.avg_instantiations_per_check(), 0.0);
}

#[test]
fn test_stats_averages() {
    let mut stats = MBQIStats::new();
    stats.num_checks = 10;
    stats.total_instantiations = 50;
    stats.total_time_us = 1000;

    assert_eq!(stats.avg_instantiations_per_check(), 5.0);
    assert_eq!(stats.avg_time_per_check_us(), 100.0);
}

#[test]
fn test_instantiation_reason_display() {
    assert_eq!(
        format!("{}", InstantiationReason::ModelBased),
        "model-based"
    );
    assert_eq!(format!("{}", InstantiationReason::EMatching), "e-matching");
    assert_eq!(format!("{}", InstantiationReason::Conflict), "conflict");
}
