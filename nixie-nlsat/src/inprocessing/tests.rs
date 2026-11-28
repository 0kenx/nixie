//! `tests`: tests for `inprocessing`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;
use crate::types::BoolVar;

fn make_literal(var: BoolVar, sign: bool) -> Literal {
    Literal::new(var, sign)
}

#[test]
fn test_subsumption_basic() {
    // {x1} subsumes {x1, x2}
    let c = vec![make_literal(0, true)];
    let d = vec![make_literal(0, true), make_literal(1, true)];

    assert!(Inprocessor::subsumes(&c, &d));
    assert!(!Inprocessor::subsumes(&d, &c));
}

#[test]
fn test_subsumption_same_size() {
    // {x1, x2} subsumes {x1, x2}
    let c = vec![make_literal(0, true), make_literal(1, true)];
    let d = vec![make_literal(0, true), make_literal(1, true)];

    assert!(Inprocessor::subsumes(&c, &d));
}

#[test]
fn test_subsumption_different_literals() {
    // {x1, x2} does not subsume {x1, x3}
    let c = vec![make_literal(0, true), make_literal(1, true)];
    let d = vec![make_literal(0, true), make_literal(2, true)];

    assert!(!Inprocessor::subsumes(&c, &d));
}

#[test]
fn test_self_subsumption() {
    // {x1} self-subsumes {x1, ~x2} ∪ {x2} = can remove ~x2 from {x1, ~x2}
    // This means: {x1, x2} and {x1, ~x2} -> strengthen to {x1}

    let c = vec![make_literal(0, true), make_literal(1, true)];
    let d = vec![make_literal(0, true), make_literal(1, false)];

    assert_eq!(
        Inprocessor::self_subsumes(&c, &d),
        Some(make_literal(1, false))
    );
}

#[test]
fn test_self_subsumption_none() {
    let c = vec![make_literal(0, true), make_literal(1, true)];
    let d = vec![make_literal(0, true), make_literal(2, true)];

    assert_eq!(Inprocessor::self_subsumes(&c, &d), None);
}
