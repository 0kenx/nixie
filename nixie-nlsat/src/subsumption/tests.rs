//! `tests`: tests for `subsumption`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;

fn make_clause(literals: Vec<Literal>) -> Clause {
    let max_var = literals.iter().map(|lit| lit.var()).max().unwrap_or(0);
    Clause::new(literals, max_var, false, 0)
}

#[test]
fn test_subsumes_basic() {
    let config = SubsumptionConfig::default();
    let mut checker = SubsumptionChecker::new(config);

    // (x1) subsumes (x1 ∨ x2)
    let c1 = make_clause(vec![Literal::positive(1)]);
    let c2 = make_clause(vec![Literal::positive(1), Literal::positive(2)]);

    assert!(checker.subsumes(&c1, &c2));
    assert!(!checker.subsumes(&c2, &c1));
}
