//! `tests`: tests for `occurrence`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;
use crate::literal::Var;

#[test]
fn test_occurrence_list_creation() {
    let list = OccurrenceList::new();
    assert_eq!(list.occurrences.len(), 0);
}

#[test]
fn test_add_and_get() {
    let mut list = OccurrenceList::new();
    list.resize(10);

    let lit = Lit::pos(Var::new(0));
    list.add(lit, ClauseId(1));
    list.add(lit, ClauseId(2));

    let occurrences = list.get(lit);
    assert_eq!(occurrences.len(), 2);
    assert!(occurrences.contains(&ClauseId(1)));
    assert!(occurrences.contains(&ClauseId(2)));
}

#[test]
fn test_duplicate_add() {
    let mut list = OccurrenceList::new();
    list.resize(10);

    let lit = Lit::pos(Var::new(0));
    list.add(lit, ClauseId(1));
    list.add(lit, ClauseId(1)); // Duplicate

    assert_eq!(list.count(lit), 1);
}

#[test]
fn test_remove() {
    let mut list = OccurrenceList::new();
    list.resize(10);

    let lit = Lit::pos(Var::new(0));
    list.add(lit, ClauseId(1));
    list.add(lit, ClauseId(2));

    list.remove(lit, ClauseId(1));

    let occurrences = list.get(lit);
    assert_eq!(occurrences.len(), 1);
    assert!(occurrences.contains(&ClauseId(2)));
}

#[test]
fn test_count() {
    let mut list = OccurrenceList::new();
    list.resize(10);

    let lit = Lit::pos(Var::new(0));
    list.add(lit, ClauseId(1));
    list.add(lit, ClauseId(2));
    list.add(lit, ClauseId(3));

    assert_eq!(list.count(lit), 3);
}

#[test]
fn test_has_occurrences() {
    let mut list = OccurrenceList::new();
    list.resize(10);

    let lit = Lit::pos(Var::new(0));
    assert!(!list.has_occurrences(lit));

    list.add(lit, ClauseId(1));
    assert!(list.has_occurrences(lit));
}

#[test]
fn test_var_occurrence_count() {
    let mut list = OccurrenceList::new();
    list.resize(10);

    let pos_lit = Lit::pos(Var::new(0));
    let neg_lit = Lit::neg(Var::new(0));

    list.add(pos_lit, ClauseId(1));
    list.add(pos_lit, ClauseId(2));
    list.add(neg_lit, ClauseId(3));

    assert_eq!(list.var_occurrence_count(0), 3);
}

#[test]
fn test_clear_literal() {
    let mut list = OccurrenceList::new();
    list.resize(10);

    let lit = Lit::pos(Var::new(0));
    list.add(lit, ClauseId(1));
    list.add(lit, ClauseId(2));

    list.clear_literal(lit);

    assert_eq!(list.count(lit), 0);
}

#[test]
fn test_clear() {
    let mut list = OccurrenceList::new();
    list.resize(10);

    list.add(Lit::pos(Var::new(0)), ClauseId(1));
    list.add(Lit::neg(Var::new(1)), ClauseId(2));

    list.clear();

    assert_eq!(list.count(Lit::pos(Var::new(0))), 0);
    assert_eq!(list.count(Lit::neg(Var::new(1))), 0);
}

#[test]
fn test_update_stats() {
    let mut list = OccurrenceList::new();
    list.resize(10);

    list.add(Lit::pos(Var::new(0)), ClauseId(1));
    list.add(Lit::pos(Var::new(0)), ClauseId(2));
    list.add(Lit::neg(Var::new(1)), ClauseId(3));

    list.update_stats();

    let stats = list.stats();
    assert_eq!(stats.total_occurrences, 3);
    assert_eq!(stats.active_literals, 2);
    assert_eq!(stats.max_occurrences, 2);
}

#[test]
fn test_find_common_clauses() {
    let mut list = OccurrenceList::new();
    list.resize(10);

    let lit1 = Lit::pos(Var::new(0));
    let lit2 = Lit::pos(Var::new(1));

    list.add(lit1, ClauseId(1));
    list.add(lit1, ClauseId(2));
    list.add(lit2, ClauseId(2));
    list.add(lit2, ClauseId(3));

    let common = list.find_common_clauses(&[lit1, lit2]);
    assert_eq!(common.len(), 1);
    assert!(common.contains(&ClauseId(2)));
}

#[test]
fn test_find_pure_literals() {
    let mut list = OccurrenceList::new();
    list.resize(10);

    // Variable 0: only positive occurrences (pure)
    list.add(Lit::pos(Var::new(0)), ClauseId(1));
    list.add(Lit::pos(Var::new(0)), ClauseId(2));

    // Variable 1: both polarities (not pure)
    list.add(Lit::pos(Var::new(1)), ClauseId(3));
    list.add(Lit::neg(Var::new(1)), ClauseId(4));

    // Variable 2: only negative occurrences (pure)
    list.add(Lit::neg(Var::new(2)), ClauseId(5));

    let pure = list.find_pure_literals();
    assert_eq!(pure.len(), 2);
    assert!(pure.contains(&Lit::pos(Var::new(0))));
    assert!(pure.contains(&Lit::neg(Var::new(2))));
}

#[test]
fn test_resize() {
    let mut list = OccurrenceList::new();
    list.resize(5);

    assert!(list.occurrences.len() >= 10); // 5 vars * 2 literals

    list.resize(10);
    assert!(list.occurrences.len() >= 20); // 10 vars * 2 literals
}
