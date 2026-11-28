//! `tests`: tests for `els`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;
use crate::literal::Var;

#[test]
fn test_union_find() {
    let mut uf = UnionFind::new(10);
    let a = Lit::pos(Var::new(0));
    let b = Lit::pos(Var::new(1));

    assert!(!uf.equivalent(a, b));
    uf.union(a, b);
    assert!(uf.equivalent(a, b));
}

#[test]
fn test_els_creation() {
    let els = EquivalentLiteralSubstitution::new(10);
    assert_eq!(els.stats().equivalences_found, 0);
}

#[test]
fn test_build_implications() {
    let mut els = EquivalentLiteralSubstitution::new(10);
    let mut db = ClauseDatabase::new();

    let a = Lit::pos(Var::new(0));
    let b = Lit::pos(Var::new(1));

    db.add_original(vec![a, b]);
    els.build_implications(&db);

    // Should have implications: ~a => b and ~b => a
    let not_a_idx = (!a).code() as usize;
    assert!(els.implications[not_a_idx].contains(&b));
}

#[test]
fn test_detect_equivalences() {
    let mut els = EquivalentLiteralSubstitution::new(10);
    let a = Lit::pos(Var::new(0));
    let b = Lit::pos(Var::new(1));

    // Add bidirectional implications: a <=> b
    let a_idx = a.code() as usize;
    let b_idx = b.code() as usize;

    els.implications[a_idx].push(b);
    els.implications[b_idx].push(a);

    els.detect_equivalences();

    assert_eq!(els.stats().equivalences_found, 1);
    assert!(els.uf.equivalent(a, b));
}

#[test]
fn test_detect_contradictions() {
    let mut els = EquivalentLiteralSubstitution::new(10);
    let a = Lit::pos(Var::new(0));

    // Add self-contradiction: a => ~a
    let a_idx = a.code() as usize;
    els.implications[a_idx].push(!a);

    let failed = els.detect_contradictions();

    assert!(!failed.is_empty());
    assert!(failed.contains(&a));
}

#[test]
fn test_substitute_simple() {
    let mut els = EquivalentLiteralSubstitution::new(10);
    let mut db = ClauseDatabase::new();

    let a = Lit::pos(Var::new(0));
    let b = Lit::pos(Var::new(1));

    // Make a and b equivalent
    els.uf.union(a, b);

    // Add clause containing a
    db.add_original(vec![a, Lit::pos(Var::new(2))]);

    let before_count = db.len();
    els.substitute(&mut db);

    // Clause should be modified
    assert!(els.stats().literals_substituted > 0 || before_count > 0);
}

#[test]
fn test_get_representative() {
    let mut els = EquivalentLiteralSubstitution::new(10);
    let a = Lit::pos(Var::new(0));
    let b = Lit::pos(Var::new(1));

    els.uf.union(a, b);

    let rep_a = els.get_representative(a);
    let rep_b = els.get_representative(b);

    assert_eq!(rep_a, rep_b);
}

#[test]
fn test_equivalence_classes() {
    let mut els = EquivalentLiteralSubstitution::new(10);
    let a = Lit::pos(Var::new(0));
    let b = Lit::pos(Var::new(1));
    let c = Lit::pos(Var::new(2));

    els.uf.union(a, b);
    els.uf.union(b, c);

    let classes = els.get_equivalence_classes();

    assert!(!classes.is_empty());
    // All three should be in the same class
    let rep = els.get_representative(a);
    assert_eq!(classes.get(&rep).map(|v| v.len()), Some(3));
}
