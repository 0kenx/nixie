//! `tests`: tests for `hyper_binary`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;
use crate::literal::Var;

#[test]
fn test_hyper_binary_resolver_creation() {
    let resolver = HyperBinaryResolver::new();
    assert_eq!(resolver.implications.len(), 0);
}

#[test]
fn test_add_binary_clause() {
    let mut resolver = HyperBinaryResolver::new();
    resolver.resize(10);

    let a = Lit::pos(Var::new(0));
    let b = Lit::pos(Var::new(1));

    resolver.add_binary_clause(a, b);

    // Check implications: ~a => b and ~b => a
    let not_a_idx = (!a).code() as usize;
    let not_b_idx = (!b).code() as usize;

    assert!(resolver.implications[not_a_idx].contains(&b));
    assert!(resolver.implications[not_b_idx].contains(&a));
}

#[test]
fn test_simple_probe() {
    let mut resolver = HyperBinaryResolver::new();
    resolver.resize(10);

    // Add binary clauses: (a v b) and (b v c)
    let a = Lit::pos(Var::new(0));
    let b = Lit::pos(Var::new(1));
    let c = Lit::pos(Var::new(2));

    resolver.add_binary_clause(a, b);
    resolver.add_binary_clause(b, c);

    // Probe ~a should imply b and c
    let results = resolver.probe(!a);

    assert!(!results.is_empty());
    // Should find that ~a => b and ~a => c
}

#[test]
fn test_conflict_detection() {
    let mut resolver = HyperBinaryResolver::new();
    resolver.resize(10);

    // Add contradictory binary clauses
    let a = Lit::pos(Var::new(0));
    let b = Lit::pos(Var::new(1));

    // (!a v b) and (!a v !b) means: a => b and a => !b (conflict when a is true)
    resolver.add_binary_clause(!a, b);
    resolver.add_binary_clause(!a, !b);

    let results = resolver.probe(a);

    // Should detect conflict
    assert!(
        results
            .iter()
            .any(|r| matches!(r, HbrResult::Conflict { .. }))
    );
}

#[test]
fn test_double_probe_unit() {
    let mut resolver = HyperBinaryResolver::new();
    resolver.resize(10);

    let a = Lit::pos(Var::new(0));
    let b = Lit::pos(Var::new(1));

    // a => b (so ~a conflicts)
    resolver.add_binary_clause(a, b);
    resolver.add_binary_clause(a, !b); // a implies both b and ~b

    let results = resolver.double_probe(a);

    // Should find that a must be false (unit clause ~a)
    assert!(
        results
            .iter()
            .any(|r| matches!(r, HbrResult::UnitClause { .. }))
    );
}

#[test]
fn test_stats_tracking() {
    let mut resolver = HyperBinaryResolver::new();
    resolver.resize(10);

    let a = Lit::pos(Var::new(0));
    let b = Lit::pos(Var::new(1));

    resolver.add_binary_clause(a, b);
    resolver.probe(a);

    assert_eq!(resolver.stats().hbr_attempts, 1);
    assert_eq!(resolver.stats().literals_probed, 1);
}

#[test]
fn test_clear() {
    let mut resolver = HyperBinaryResolver::new();
    resolver.resize(10);

    let a = Lit::pos(Var::new(0));
    let b = Lit::pos(Var::new(1));

    resolver.add_binary_clause(a, b);
    resolver.clear();

    assert!(resolver.implications.iter().all(|v| v.is_empty()));
}

#[test]
fn test_reset_stats() {
    let mut resolver = HyperBinaryResolver::new();
    resolver.resize(10);

    resolver.probe(Lit::pos(Var::new(0)));
    resolver.reset_stats();

    assert_eq!(resolver.stats().hbr_attempts, 0);
}
