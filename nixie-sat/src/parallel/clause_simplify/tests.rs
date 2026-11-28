//! `tests`: tests for `clause_simplify`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;
use crate::Lit;

fn make_clause(lits: Vec<i32>) -> Clause {
    let clause_lits: Vec<Lit> = lits.into_iter().map(Lit::from_dimacs).collect();
    Clause::new(clause_lits, false)
}

#[test]
fn test_tautology_detection() {
    let simplifier = ParallelClauseSimplifier::default_config();

    let taut = make_clause(vec![1, -1, 2]);
    assert!(simplifier.is_tautology(&taut));

    let non_taut = make_clause(vec![1, 2, 3]);
    assert!(!simplifier.is_tautology(&non_taut));
}

#[test]
fn test_subsumption() {
    let simplifier = ParallelClauseSimplifier::default_config();

    let a = make_clause(vec![1, 2]);
    let b = make_clause(vec![1, 2, 3]);

    assert!(simplifier.subsumes(&a, &b)); // a subsumes b
    assert!(!simplifier.subsumes(&b, &a)); // b does not subsume a
}

#[test]
fn test_simplification() {
    let simplifier = ParallelClauseSimplifier::default_config();

    let clauses = vec![
        make_clause(vec![1, 2]),
        make_clause(vec![1, 2, 3]), // subsumed by first
        make_clause(vec![1, -1]),   // tautology
    ];

    let result = simplifier.simplify(&clauses);
    assert!(result.tautology_count > 0);
    assert!(result.subsumed_count > 0);
}
