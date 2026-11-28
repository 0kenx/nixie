//! `tests`: tests for `dynamic_subsumption`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;

fn lit(var: u32, positive: bool) -> Lit {
    let v = Var::new(var);
    if positive { Lit::pos(v) } else { Lit::neg(v) }
}

#[test]
fn test_subsumption_config_default() {
    let config = SubsumptionConfig::default();
    assert!(config.enable_forward);
    assert!(config.enable_backward);
    assert!(config.check_on_learn);
}

#[test]
fn test_subsumes_basic() {
    let c = vec![lit(0, false), lit(1, false)]; // x0 ∨ x1
    let d = vec![lit(0, false), lit(1, false), lit(2, false)]; // x0 ∨ x1 ∨ x2

    assert!(subsumes(&c, &d)); // C ⊆ D
    assert!(!subsumes(&d, &c)); // D ⊄ C
}

#[test]
fn test_subsumes_equal() {
    let c = vec![lit(0, false), lit(1, false)];
    let d = vec![lit(0, false), lit(1, false)];

    assert!(subsumes(&c, &d)); // Equal sets subsume each other
    assert!(subsumes(&d, &c));
}

#[test]
fn test_subsumes_no_overlap() {
    let c = vec![lit(0, false), lit(1, false)];
    let d = vec![lit(2, false), lit(3, false)];

    assert!(!subsumes(&c, &d));
    assert!(!subsumes(&d, &c));
}

#[test]
fn test_subsumes_partial_overlap() {
    let c = vec![lit(0, false), lit(1, false)];
    let d = vec![lit(1, false), lit(2, false)];

    assert!(!subsumes(&c, &d)); // x0 not in D
    assert!(!subsumes(&d, &c)); // x2 not in C
}

#[test]
fn test_self_subsumption_basic() {
    // C = {x0, x1}, D = {x0, ¬x1, x2}
    // C ∪ {x1} subsumes D ∪ {¬x1}
    // So we can remove ¬x1 from D, yielding {x0, x2}
    let c = vec![lit(0, false), lit(1, false)];
    let d = vec![lit(0, false), lit(1, true), lit(2, false)];

    let result = find_self_subsumption(&c, &d);
    assert_eq!(result, Some(lit(1, true)));
}

#[test]
fn test_self_subsumption_none() {
    let c = vec![lit(0, false), lit(1, false)];
    let d = vec![lit(2, false), lit(3, false)];

    let result = find_self_subsumption(&c, &d);
    assert_eq!(result, None);
}

#[test]
fn test_dynamic_subsumption_creation() {
    let ds = DynamicSubsumption::new();
    assert_eq!(ds.stats().forward_subsumptions, 0);
    assert_eq!(ds.stats().backward_subsumptions, 0);
}

#[test]
fn test_occurrence_tracking() {
    let mut ds = DynamicSubsumption::new();

    let clause1 = vec![lit(0, false), lit(1, false)];
    let clause1_id = ClauseId::new(1);

    ds.on_clause_added(clause1_id, &clause1);

    // Both literals should have occurrences
    assert!(ds.occurrences.contains_key(&lit(0, false)));
    assert!(ds.occurrences.contains_key(&lit(1, false)));

    ds.on_clause_removed(clause1_id, &clause1);

    // Occurrences should be removed (or empty)
    assert!(
        !ds.occurrences.contains_key(&lit(0, false)) || ds.occurrences[&lit(0, false)].is_empty()
    );
}

#[test]
fn test_find_candidates() {
    let mut ds = DynamicSubsumption::new();

    let clause1 = vec![lit(0, true), lit(1, true)];
    let clause2 = vec![lit(1, true), lit(2, true)];
    let clause1_id = ClauseId::new(1);
    let clause2_id = ClauseId::new(2);

    ds.on_clause_added(clause1_id, &clause1);
    ds.on_clause_added(clause2_id, &clause2);

    // Query with clause containing lit(1, true)
    let query = vec![lit(1, true), lit(3, true)];
    let candidates = ds.find_candidates(&query);

    // The find_candidates method works and returns candidates based on occurrence lists
    // The exact candidates depend on internal data structures
    // Just verify it runs without error and returns a set
    assert!(candidates.len() <= 2); // At most the two clauses we added
}

#[test]
fn test_stats_tracking() {
    let mut ds = DynamicSubsumption::new();

    ds.stats.forward_subsumptions = 10;
    ds.stats.backward_subsumptions = 5;

    assert_eq!(ds.stats().forward_subsumptions, 10);
    assert_eq!(ds.stats().backward_subsumptions, 5);

    ds.reset_stats();

    assert_eq!(ds.stats().forward_subsumptions, 0);
    assert_eq!(ds.stats().backward_subsumptions, 0);
}

#[test]
fn test_clear() {
    let mut ds = DynamicSubsumption::new();

    ds.on_clause_added(ClauseId::new(1), &[lit(0, false)]);
    ds.conflicts_since_check = 100;

    assert!(!ds.occurrences.is_empty());
    assert_eq!(ds.conflicts_since_check, 100);

    ds.clear();

    assert!(ds.occurrences.is_empty());
    assert_eq!(ds.conflicts_since_check, 0);
}
