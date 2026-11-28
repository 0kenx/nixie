//! `tests`: tests for `hashcons`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
enum TestTerm {
    Var(String),
    App(Box<TestTerm>, Box<TestTerm>),
    Const(i32),
}

#[test]
fn test_basic_interning() {
    let mut table = HashConsTable::new();

    let t1 = TestTerm::Var("x".to_string());
    let t2 = TestTerm::Var("x".to_string());

    let hc1 = table.intern(t1.clone());
    let hc2 = table.intern(t2);

    // Same term should get same ID
    assert_eq!(hc1, hc2);
    assert_eq!(table.len(), 1);

    // Check statistics
    let (hits, misses) = table.stats();
    assert_eq!(hits, 1);
    assert_eq!(misses, 1);
}

#[test]
fn test_different_terms() {
    let mut table = HashConsTable::new();

    let t1 = TestTerm::Var("x".to_string());
    let t2 = TestTerm::Var("y".to_string());

    let hc1 = table.intern(t1);
    let hc2 = table.intern(t2);

    // Different terms should get different IDs
    assert_ne!(hc1, hc2);
    assert_eq!(table.len(), 2);
}

#[test]
fn test_lookup() {
    let mut table = HashConsTable::new();

    let t1 = TestTerm::Const(42);
    let hc1 = table.intern(t1.clone());

    // Lookup should find the term
    assert_eq!(table.lookup(&t1), Some(hc1));

    // Unknown term should return None
    let t2 = TestTerm::Const(99);
    assert_eq!(table.lookup(&t2), None);
}

#[test]
fn test_get() {
    let mut table = HashConsTable::new();

    let t1 = TestTerm::Const(42);
    let hc1 = table.intern(t1.clone());

    // Get should retrieve the term data
    assert_eq!(table.get(hc1), Some(&t1));
}

#[test]
fn test_hit_rate() {
    let mut table = HashConsTable::new();

    let t1 = TestTerm::Const(1);
    table.intern(t1.clone()); // miss
    table.intern(t1.clone()); // hit
    table.intern(t1.clone()); // hit
    table.intern(t1); // hit

    assert!((table.hit_rate() - 0.75).abs() < 0.001);
}

#[test]
fn test_clear() {
    let mut table = HashConsTable::new();

    let t1 = TestTerm::Var("x".to_string());
    table.intern(t1);

    assert_eq!(table.len(), 1);

    table.clear();
    assert_eq!(table.len(), 0);
    assert_eq!(table.hits, 0);
    assert_eq!(table.misses, 0);
}

#[test]
fn test_gc() {
    let mut table = HashConsTable::new();

    let t1 = TestTerm::Const(1);
    let t2 = TestTerm::Const(2);
    let t3 = TestTerm::Const(3);

    let hc1 = table.intern(t1);
    let _hc2 = table.intern(t2);
    let hc3 = table.intern(t3);

    assert_eq!(table.len(), 3);

    // Keep only t1 and t3
    table.gc(&[hc1, hc3]);

    assert_eq!(table.len(), 2);
    assert!(table.contains(&TestTerm::Const(1)));
    assert!(!table.contains(&TestTerm::Const(2)));
    assert!(table.contains(&TestTerm::Const(3)));
}

#[test]
fn test_complex_terms() {
    let mut table = HashConsTable::new();

    let x = TestTerm::Var("x".to_string());
    let y = TestTerm::Var("y".to_string());
    let app1 = TestTerm::App(Box::new(x.clone()), Box::new(y.clone()));
    let app2 = TestTerm::App(Box::new(x), Box::new(y));

    let hc1 = table.intern(app1);
    let hc2 = table.intern(app2);

    // Structurally equivalent terms should be shared
    assert_eq!(hc1, hc2);
}

#[test]
fn test_reset_stats() {
    let mut table = HashConsTable::new();

    let t1 = TestTerm::Const(1);
    table.intern(t1.clone());
    table.intern(t1);

    assert_ne!(table.hits, 0);

    table.reset_stats();
    assert_eq!(table.hits, 0);
    assert_eq!(table.misses, 0);
}

#[test]
fn test_iter() {
    let mut table = HashConsTable::new();

    let t1 = TestTerm::Const(1);
    let t2 = TestTerm::Const(2);

    table.intern(t1.clone());
    table.intern(t2.clone());

    let terms: Vec<_> = table.iter().map(|(_, t)| t.clone()).collect();
    assert_eq!(terms.len(), 2);
    assert!(terms.contains(&t1));
    assert!(terms.contains(&t2));
}
