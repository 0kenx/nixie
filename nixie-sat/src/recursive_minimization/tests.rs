//! `tests`: tests for `recursive_minimization`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;
use crate::clause::ClauseDatabase;
use crate::literal::{Lit, Var};
use crate::trail::Reason;

#[test]
fn test_recursive_minimizer_creation() {
    let minimizer = RecursiveMinimizer::new(10);
    assert_eq!(minimizer.status.len(), 20); // 2 * num_vars
}

#[test]
fn test_recursive_minimizer_resize() {
    let mut minimizer = RecursiveMinimizer::new(10);
    minimizer.resize(20);
    assert_eq!(minimizer.status.len(), 40);
}

#[test]
fn test_recursive_minimizer_stats() {
    let minimizer = RecursiveMinimizer::new(10);
    let stats = minimizer.stats();
    assert_eq!(stats.clauses_minimized, 0);
    assert_eq!(stats.literals_removed, 0);
    assert_eq!(stats.recursive_checks, 0);
}

#[test]
fn test_minimize_empty_clause() {
    let mut minimizer = RecursiveMinimizer::new(10);
    let db = ClauseDatabase::new();
    let reasons = vec![Reason::Decision; 10];
    let level = vec![0; 10];

    let clause: Vec<Lit> = vec![];
    let result = minimizer.minimize(&clause, &db, &reasons, &level, 0);
    assert_eq!(result.len(), 0);
}

#[test]
fn test_minimize_unit_clause() {
    let mut minimizer = RecursiveMinimizer::new(10);
    let db = ClauseDatabase::new();
    let reasons = vec![Reason::Decision; 10];
    let level = vec![0; 10];

    let clause = vec![Lit::pos(Var::new(0))];
    let result = minimizer.minimize(&clause, &db, &reasons, &level, 0);
    assert_eq!(result.len(), 1);
}
