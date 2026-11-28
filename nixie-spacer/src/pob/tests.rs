//! `tests`: tests for `pob`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;

#[test]
fn test_pob_creation() {
    let id = PobId::new(0);
    let pred = PredId::new(0);
    let post = nixie_core::TermId::new(42);
    let pob = Pob::new(id, pred, post, 1, 0);

    assert_eq!(pob.level(), 1);
    assert_eq!(pob.depth(), 0);
    assert!(!pob.is_closed());
    assert!(pob.is_root());
}

#[test]
fn test_pob_derived() {
    let id = PobId::new(1);
    let pred = PredId::new(0);
    let post = nixie_core::TermId::new(42);
    let parent = PobId::new(0);
    let pob = Pob::derived(id, pred, post, 2, 1, parent);

    assert_eq!(pob.parent(), Some(parent));
    assert!(!pob.is_root());
}

#[test]
fn test_pob_queue() {
    let mut queue = PobQueue::new();
    let pred = PredId::new(0);

    let post1 = nixie_core::TermId::new(1);
    let post2 = nixie_core::TermId::new(2);
    let post3 = nixie_core::TermId::new(3);

    // Add POBs at different levels
    let _id3 = queue.create(pred, post3, 3, 0);
    let id1 = queue.create(pred, post1, 1, 0);
    let _id2 = queue.create(pred, post2, 2, 0);

    // Should pop in level order (lowest first)
    let popped = queue.pop();
    assert_eq!(popped, Some(id1));
}

#[test]
fn test_pob_close() {
    let mut queue = PobQueue::new();
    let pred = PredId::new(0);
    let post = nixie_core::TermId::new(42);
    let lemma = LemmaId::new(0);

    let id = queue.create(pred, post, 1, 0);
    assert!(!queue.is_empty());

    queue.close(id, lemma);
    assert!(queue.is_empty());

    let pob = queue.get(id).expect("key should exist in map");
    assert!(pob.is_closed());
    assert_eq!(pob.blocking_lemma(), Some(lemma));
}

#[test]
fn test_pob_trace() {
    let mut queue = PobQueue::new();
    let pred = PredId::new(0);

    let post1 = nixie_core::TermId::new(1);
    let post2 = nixie_core::TermId::new(2);
    let post3 = nixie_core::TermId::new(3);

    let id1 = queue.create(pred, post1, 1, 0);
    let id2 = queue.create_derived(pred, post2, 2, 1, id1);
    let id3 = queue.create_derived(pred, post3, 3, 2, id2);

    let trace = queue.trace_to_root(id3);
    assert_eq!(trace, vec![id1, id2, id3]);
}

#[test]
fn test_pob_manager() {
    let mut manager = PobManager::new();
    let pred1 = PredId::new(0);
    let pred2 = PredId::new(1);

    let post1 = nixie_core::TermId::new(1);
    let post2 = nixie_core::TermId::new(2);

    let id1 = manager.create(pred1, post1, 2, 0);
    let id2 = manager.create(pred2, post2, 1, 0);

    // Should pop id2 first (lower level)
    let popped = manager.pop();
    assert_eq!(popped, Some(id2));

    let popped = manager.pop();
    assert_eq!(popped, Some(id1));
}

// ========  ========
// Regression tests for the `sweep-backend-misc` triage sweep.
// ========  ========

/// `is_subsumed` used to ignore its `post` parameter entirely and
/// report *any* closed POB at a high-enough level as a subsumer. This
/// verifies it now performs a real semantic check: a closed POB only
/// subsumes `post` when `post` actually implies the closed POB's
/// state.
#[test]
fn test_is_subsumed_checks_actual_implication() {
    let mut terms = TermManager::new();
    let mut system = ChcSystem::new();
    let pred = system.declare_predicate("SubsInv", [terms.sorts.int_sort]);

    let x = terms.mk_var("subs_x", terms.sorts.int_sort);
    let zero = terms.mk_int(0);
    let ninety_nine = terms.mk_int(99);
    let five = terms.mk_int(5);
    let neg_five = terms.mk_int(-5);

    // A closed POB whose state is "x = 99": entirely unrelated to
    // anything we'll query below.
    let mut queue = PobQueue::new();
    let unrelated_post = terms.mk_eq(x, ninety_nine);
    let unrelated_id = queue.create(pred, unrelated_post, 2, 0);
    queue.close(unrelated_id, LemmaId::new(0));

    let query_post = terms.mk_eq(x, five);

    // Only the unrelated closed POB exists so far: x=5 must NOT be
    // reported as subsumed merely because *some* closed POB exists at
    // this level (the old bug's exact failure mode).
    let subsumed_by_unrelated = queue
        .is_subsumed(&mut terms, &system, pred, query_post, 2)
        .expect("SMT query should not error");
    assert!(
        !subsumed_by_unrelated,
        "an unrelated closed POB (x=99) must not subsume x=5"
    );

    // Now add a closed POB whose state is the genuinely more general
    // "x >= 0": x=5 implies x>=0, so it must now be subsumed.
    let general_post = terms.mk_ge(x, zero);
    let general_id = queue.create(pred, general_post, 2, 0);
    queue.close(general_id, LemmaId::new(1));

    let subsumed_by_general = queue
        .is_subsumed(&mut terms, &system, pred, query_post, 2)
        .expect("SMT query should not error");
    assert!(
        subsumed_by_general,
        "x=5 implies the closed POB's x>=0, so it must be subsumed"
    );

    // x=-5 does NOT imply x>=0 and has nothing to do with x=99
    // either, so it must not be considered subsumed by either closed
    // POB.
    let neg_query_post = terms.mk_eq(x, neg_five);
    let neg_subsumed = queue
        .is_subsumed(&mut terms, &system, pred, neg_query_post, 2)
        .expect("SMT query should not error");
    assert!(
        !neg_subsumed,
        "x=-5 is not implied by either closed POB's state"
    );
}
