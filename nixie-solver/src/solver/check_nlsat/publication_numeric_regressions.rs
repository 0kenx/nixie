//! `publication_numeric_regressions`: tests for `check_nlsat`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;
use num_bigint::BigInt;

#[test]
fn wide_real_witnesses_are_never_rounded_or_defaulted() {
    let mut manager = TermManager::new();
    let solver = Solver::new();
    for value in [
        BigRational::new(BigInt::from(1) << 130usize, BigInt::from(3)),
        BigRational::new(BigInt::from(1), BigInt::from(1) << 130usize),
        BigRational::new(-(BigInt::from(1) << 130usize), BigInt::from(7)),
    ] {
        let term = big_rational_to_real_term(&mut manager, &value);
        assert_eq!(
            manager.get(term).map(|n| n.sort),
            Some(manager.sorts.real_sort)
        );
        let read = super::super::array_completion_certify::evaluate_closed_value_pure(
            &solver, term, &manager,
        );
        assert_eq!(read.and_then(|v| v.to_big()), Some(value));
    }
}

#[test]
fn fractional_integer_witnesses_are_rejected_before_installation() {
    let mut manager = TermManager::new();
    let x = manager.mk_var("x", manager.sorts.int_sort);
    let mut solver = Solver::new();
    let witness = NlSatModel {
        assignments: std::collections::HashMap::from([(x, BigRational::new(1.into(), 2.into()))]),
        ..NlSatModel::default()
    };
    assert!(!solver.install_nl_model(witness, &mut manager));
    assert!(solver.outcome.model.is_none());
}
