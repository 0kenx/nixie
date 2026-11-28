//! `tests`: tests for `reach`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;

#[test]
fn test_reach_fact_creation() {
    let mut store = ReachFactStore::new();
    let pred = PredId::new(0);
    let fact = nixie_core::TermId::new(42);
    let rule = RuleId::new(0);

    let id = store.add(pred, fact, rule, true);
    let reach_fact = store.get(id).expect("key should exist in map");

    assert!(reach_fact.is_init());
    assert_eq!(reach_fact.rule(), rule);
    assert_eq!(reach_fact.fact, fact);
}

#[test]
fn test_reach_fact_justification() {
    let mut store = ReachFactStore::new();
    let pred = PredId::new(0);
    let rule = RuleId::new(0);

    let fact1 = nixie_core::TermId::new(1);
    let fact2 = nixie_core::TermId::new(2);

    let id1 = store.add(pred, fact1, rule, true);
    let id2 = store.add(pred, fact2, rule, false);

    // Add justification
    store
        .get_mut(id2)
        .expect("test operation should succeed")
        .add_justification(id1);

    let reach_fact = store.get(id2).expect("key should exist in map");
    assert_eq!(reach_fact.justifications(), &[id1]);
}

#[test]
fn test_counterexample() {
    let mut cex = Counterexample::new();
    let pred = PredId::new(0);
    let state = nixie_core::TermId::new(42);

    cex.push(CexState {
        pred,
        state,
        rule: None,
        assignments: SmallVec::new(),
    });

    assert_eq!(cex.len(), 1);
    assert!(!cex.is_spurious());

    cex.mark_spurious();
    assert!(cex.is_spurious());
}

#[test]
fn test_under_approximation() {
    let mut under = UnderApproximation::new();
    let pred = PredId::new(0);
    let state1 = nixie_core::TermId::new(1);
    let state2 = nixie_core::TermId::new(2);

    under.add(pred, state1);
    under.add(pred, state2);

    assert!(under.contains(pred, state1));
    assert!(under.contains(pred, state2));
    assert!(!under.contains(pred, nixie_core::TermId::new(3)));
}

#[test]
fn test_over_approximation() {
    let mut over = OverApproximation::new();
    let pred = PredId::new(0);
    let lemma1 = nixie_core::TermId::new(1);
    let lemma2 = nixie_core::TermId::new(2);

    over.add_blocked(pred, 1, lemma1);
    over.add_blocked(pred, 2, lemma2);

    // Level 1 should see lemmas at 1 and 2
    let blocked: Vec<_> = over.blocked_at(pred, 1).collect();
    assert_eq!(blocked.len(), 2);

    // Level 2 should only see lemma at 2
    let blocked: Vec<_> = over.blocked_at(pred, 2).collect();
    assert_eq!(blocked.len(), 1);
}

#[test]
fn test_generalization() {
    let cube = [
        nixie_core::TermId::new(1),
        nixie_core::TermId::new(2),
        nixie_core::TermId::new(3),
    ];
    let mut generalization = Generalization::new(cube);

    assert_eq!(generalization.cube.len(), 3);
    assert!(!generalization.inductive);

    generalization.drop_literal(nixie_core::TermId::new(2));
    generalization.mark_inductive();

    assert!(generalization.inductive);
    assert_eq!(generalization.dropped.len(), 1);
}
