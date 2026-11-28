//! `tests`: tests for `clause`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;

#[test]
fn test_clause_basic() {
    let lits = vec![
        Literal::positive(0),
        Literal::negative(1),
        Literal::positive(2),
    ];
    let clause = Clause::new(lits, 0, false, 0);

    assert_eq!(clause.len(), 3);
    assert!(!clause.is_unit());
    assert!(!clause.is_binary());
    assert!(!clause.is_learned());
    assert!(clause.contains(Literal::positive(0)));
    assert!(clause.contains(Literal::negative(1)));
    assert!(!clause.contains(Literal::positive(1)));
}

#[test]
fn test_clause_unit() {
    let clause = Clause::unit(Literal::positive(5), 0, 0);
    assert!(clause.is_unit());
    assert_eq!(clause.first(), Some(Literal::positive(5)));
}

#[test]
fn test_clause_database() {
    let mut db = ClauseDatabase::new();

    // Add a clause
    let id1 = db.add(vec![Literal::positive(0), Literal::negative(1)], 0, false);
    assert_eq!(db.num_clauses(), 1);

    // Add a learned clause
    let id2 = db.add(vec![Literal::positive(2), Literal::positive(3)], 0, true);
    assert_eq!(db.num_clauses(), 2);
    assert_eq!(db.num_learned(), 1);

    // Get clause
    let c1 = db.get(id1).expect("key should exist in map");
    assert!(!c1.is_learned());
    assert_eq!(c1.len(), 2);

    let c2 = db.get(id2).expect("key should exist in map");
    assert!(c2.is_learned());
}

#[test]
fn test_clause_database_watches() {
    let mut db = ClauseDatabase::new();

    // Add a clause [a, b, c]
    let id = db.add(
        vec![
            Literal::positive(0),
            Literal::positive(1),
            Literal::positive(2),
        ],
        0,
        false,
    );

    // Watches should be on ~a and ~b
    assert_eq!(db.watches(Literal::negative(0)).len(), 1);
    assert_eq!(db.watches(Literal::negative(1)).len(), 1);
    assert_eq!(db.watches(Literal::negative(2)).len(), 0);
    assert_eq!(db.watches(Literal::negative(0))[0].clause_id, id);
}

#[test]
fn test_clause_database_remove() {
    let mut db = ClauseDatabase::new();

    let id1 = db.add(vec![Literal::positive(0), Literal::negative(1)], 0, false);
    let _id2 = db.add(vec![Literal::positive(2), Literal::positive(3)], 0, true);

    assert_eq!(db.num_clauses(), 2);
    assert_eq!(db.num_learned(), 1);

    db.remove(id1);
    assert_eq!(db.num_clauses(), 1);
    assert!(db.get(id1).is_none());
}

// Property-based tests
use proptest::prelude::*;

proptest! {
    /// Property: Clause length matches number of literals
    #[test]
    fn prop_clause_length_matches_literals(lits in prop::collection::vec(0u32..100, 1..20)) {
        let literals: Vec<_> = lits.iter().enumerate()
            .map(|(i, &v)| if i % 2 == 0 { Literal::positive(v) } else { Literal::negative(v) })
            .collect();
        let clause = Clause::new(literals.clone(), 0, false, 0);

        prop_assert_eq!(clause.len(), literals.len());
        prop_assert_eq!(clause.is_empty(), literals.is_empty());
    }

    /// Property: Unit clause has exactly one literal
    #[test]
    fn prop_unit_clause_has_one_literal(var in 0u32..1000, sign: bool) {
        let lit = Literal::new(var, sign);
        let clause = Clause::unit(lit, 0, 0);

        prop_assert!(clause.is_unit());
        prop_assert_eq!(clause.len(), 1);
        prop_assert_eq!(clause.first(), Some(lit));
    }

    /// Property: Binary clause has exactly two literals
    #[test]
    fn prop_binary_clause_has_two_literals(v1 in 0u32..500, v2 in 500u32..1000, s1: bool, s2: bool) {
        let lit1 = Literal::new(v1, s1);
        let lit2 = Literal::new(v2, s2);
        let clause = Clause::binary(lit1, lit2, 0, 0);

        prop_assert!(clause.is_binary());
        prop_assert_eq!(clause.len(), 2);
    }

    /// Property: Clause contains exactly its literals
    #[test]
    fn prop_clause_contains_its_literals(lits in prop::collection::vec(0u32..50, 1..10)) {
        let literals: Vec<_> = lits.iter().enumerate()
            .map(|(i, &v)| if i % 2 == 0 { Literal::positive(v) } else { Literal::negative(v) })
            .collect();
        let clause = Clause::new(literals.clone(), 0, false, 0);

        for lit in &literals {
            prop_assert!(clause.contains(*lit));
        }
    }

    /// Property: Activity bumping increases activity
    #[test]
    fn prop_activity_bump_increases(delta in 0.1f64..100.0) {
        let mut clause = Clause::new(vec![Literal::positive(0)], 0, false, 0);
        let initial = clause.activity();

        clause.bump_activity(delta);

        prop_assert!(clause.activity() > initial);
        prop_assert!((clause.activity() - initial - delta).abs() < 1e-10);
    }

    /// Property: LBD can be set and retrieved
    #[test]
    fn prop_lbd_set_get(lbd in 0u32..100) {
        let mut clause = Clause::new(vec![Literal::positive(0)], 0, false, 0);
        clause.set_lbd(lbd);

        prop_assert_eq!(clause.lbd(), lbd);
    }

    /// Property: ClauseDatabase preserves clause count
    #[test]
    fn prop_database_preserves_count(num_clauses in 1usize..50) {
        let mut db = ClauseDatabase::new();

        for i in 0..num_clauses {
            db.add(vec![Literal::positive(i as u32)], 0, i % 2 == 0);
        }

        prop_assert_eq!(db.num_clauses(), num_clauses);
    }

    /// Property: Retrieved clauses match added clauses
    #[test]
    fn prop_database_get_matches_add(var in 0u32..100, sign: bool) {
        let mut db = ClauseDatabase::new();
        let lit = Literal::new(var, sign);
        let id = db.add(vec![lit], 0, false);

        let clause = db.get(id);
        prop_assert!(clause.is_some());

        let clause = clause.expect("test operation should succeed");
        prop_assert_eq!(clause.len(), 1);
        prop_assert!(clause.contains(lit));
    }
}
