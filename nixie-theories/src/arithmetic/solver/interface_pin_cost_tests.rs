//! `interface_pin_cost_tests`: the test module of `solver`, in a file of its own so the
//! production file holds no test code (issue #64).

#![cfg(test)]

use super::*;

#[test]
fn numeral_interface_entailment_requires_a_live_pin_across_pop() {
    use crate::Theory;
    let mut solver = ArithSolver::lra();
    let x = TermId::new(1);
    let four = TermId::new(2);
    let lower = TermId::new(10);
    let upper = TermId::new(11);
    let one = Rational64::one();
    let value = Rational64::from_integer(4);
    solver.assert_ge(&[(x, one)], value, lower);
    solver.assert_le(&[(x, one)], value, upper);
    assert!(matches!(solver.check(), Ok(TheoryResult::Sat)));
    assert_eq!(solver.entailed_equal_reason(x, four), None);

    solver.push();
    solver.assert_eq(&[(four, one)], value, four);
    assert!(matches!(solver.check(), Ok(TheoryResult::Sat)));
    assert!(solver.entailed_equal_reason(x, four).is_some());
    solver.pop();
    assert!(matches!(solver.check(), Ok(TheoryResult::Sat)));
    assert_eq!(solver.entailed_equal_reason(x, four), None);

    // Interning survives pop; the equality fact does not. Re-pinning is
    // required before arithmetic may justify the congruence f(x) = f(4).
    solver.assert_eq(&[(four, one)], value, four);
    assert!(matches!(solver.check(), Ok(TheoryResult::Sat)));
    let reasons = solver.entailed_equal_reason(x, four).expect("live pin");
    assert!(reasons.iter().all(|r| [lower, upper, four].contains(r)));
    solver.reset();
    assert_eq!(solver.entailed_equal_reason(x, four), None);
}
