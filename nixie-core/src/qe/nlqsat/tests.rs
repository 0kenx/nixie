//! `tests`: tests for `nlqsat`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;

#[test]
fn test_creation() {
    let solver = NlqsatSolver::new();
    assert_eq!(solver.stats().vars_eliminated, 0);
}

#[test]
fn test_solve_atom() {
    let mut solver = NlqsatSolver::new();

    let formula = Formula::Atom {
        poly: vec![],
        cmp: ComparisonOp::Eq,
    };

    let result = solver.solve(&formula);

    assert_eq!(result, NlqsatResult::Sat);
}

#[test]
fn test_solve_conjunction() {
    let mut solver = NlqsatSolver::new();

    let formula = Formula::And(vec![
        Formula::Atom {
            poly: vec![],
            cmp: ComparisonOp::Eq,
        },
        Formula::Atom {
            poly: vec![],
            cmp: ComparisonOp::Le,
        },
    ]);

    let result = solver.solve(&formula);

    assert_eq!(result, NlqsatResult::Sat);
}

#[test]
fn test_generate_sample_points() {
    let solver = NlqsatSolver::new();

    let points = solver.generate_sample_points();

    assert!(!points.is_empty());
}

#[test]
fn test_quantified_formula() {
    let mut solver = NlqsatSolver::new();

    let qf = QuantifiedFormula {
        quantifier: QuantifierType::Exists,
        var: 0,
        body: Box::new(Formula::Atom {
            poly: vec![],
            cmp: ComparisonOp::Eq,
        }),
    };

    let formula = Formula::Quantified(qf);
    let _result = solver.solve(&formula);

    assert_eq!(solver.stats().vars_eliminated, 1);
}
