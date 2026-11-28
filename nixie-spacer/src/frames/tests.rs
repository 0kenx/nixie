//! `tests`: tests for `frames`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;

#[test]
fn test_lemma_creation() {
    let id = LemmaId::new(0);
    let formula = nixie_core::TermId::new(42);
    let lemma = Lemma::new(id, formula, 1);

    assert_eq!(lemma.level(), 1);
    assert_eq!(lemma.init_level(), 1);
    assert!(!lemma.is_inductive());
}

#[test]
fn test_inductive_lemma() {
    let id = LemmaId::new(0);
    let formula = nixie_core::TermId::new(42);
    let mut lemma = Lemma::new(id, formula, 1);

    lemma.set_level(INFTY_LEVEL);
    assert!(lemma.is_inductive());
}

#[test]
fn test_predicate_frames() {
    let pred = PredId::new(0);
    let mut frames = PredicateFrames::new(pred);

    let f1 = nixie_core::TermId::new(1);
    let f2 = nixie_core::TermId::new(2);

    let id1 = frames.add_lemma(f1, 1);
    let id2 = frames.add_lemma(f2, 2);

    assert_eq!(frames.num_active_lemmas(), 2);
    assert_eq!(frames.lemmas_at_level(1).count(), 1);
    assert_eq!(frames.lemmas_at_level(2).count(), 1);

    // Propagate lemma 1 to level 2
    assert!(frames.propagate(id1, 2));
    assert_eq!(frames.lemmas_at_level(2).count(), 2);
    assert_eq!(frames.lemmas_at_level(1).count(), 0);

    // Deactivate lemma 2
    frames.deactivate(id2);
    assert!(!frames.is_active(id2));
    assert_eq!(frames.num_active_lemmas(), 1);
}

#[test]
fn test_frame_manager() {
    let mut manager = FrameManager::new();
    let pred = PredId::new(0);

    let f1 = nixie_core::TermId::new(1);
    manager.add_lemma(pred, f1, 0);

    assert_eq!(manager.current_level(), 0);

    manager.next_level();
    assert_eq!(manager.current_level(), 1);

    let stats = manager.stats();
    assert_eq!(stats.total_lemmas, 1);
    assert_eq!(stats.num_predicates, 1);
}

#[test]
fn test_lemma_queue() {
    let mut queue = LemmaQueue::new();

    queue.push(3, LemmaId::new(0), PredId::new(0));
    queue.push(1, LemmaId::new(1), PredId::new(0));
    queue.push(2, LemmaId::new(2), PredId::new(0));

    // Should pop in order of level (lowest first)
    let (level, _, _) = queue.pop().expect("collection should not be empty");
    assert_eq!(level, 1);

    let (level, _, _) = queue.pop().expect("collection should not be empty");
    assert_eq!(level, 2);

    let (level, _, _) = queue.pop().expect("collection should not be empty");
    assert_eq!(level, 3);

    assert!(queue.is_empty());
}

#[test]
fn test_propagate_to_infinity() {
    let pred = PredId::new(0);
    let mut frames = PredicateFrames::new(pred);

    let f1 = nixie_core::TermId::new(1);
    let f2 = nixie_core::TermId::new(2);
    let f3 = nixie_core::TermId::new(3);

    frames.add_lemma(f1, 1);
    frames.add_lemma(f2, 2);
    frames.add_lemma(f3, 3);

    // Propagate all lemmas at level >= 2 to infinity
    frames.propagate_to_infinity(2);

    assert_eq!(frames.lemmas_at_level(1).count(), 1);
    assert_eq!(frames.inductive_lemmas().count(), 2);
}

/// Regression tests for the `sweep-backend-misc` triage sweep:
/// `FrameManager::propagate` used to bump every lemma's level
/// unconditionally (no inductiveness check at all), so it always
/// declared a fixpoint on its very first level regardless of whether
/// any lemma was actually inductive.
mod propagate_regression {
    use super::*;
    use crate::chc::PredicateApp;
    use crate::smt::canon_cur_vars;

    /// Build a tiny CHC system: `Init: x=0`, `Trans: x'=x+1`.
    fn build_system() -> (TermManager, ChcSystem, PredId) {
        let mut terms = TermManager::new();
        let mut system = ChcSystem::new();
        let pred = system.declare_predicate("FrPropInv", [terms.sorts.int_sort]);

        let x = terms.mk_var("fr_prop_x", terms.sorts.int_sort);
        let zero = terms.mk_int(0);
        let init_c = terms.mk_eq(x, zero);
        system.add_init_rule(
            [("fr_prop_x".to_string(), terms.sorts.int_sort)],
            init_c,
            pred,
            [x],
        );

        let x_next = terms.mk_var("fr_prop_x_next", terms.sorts.int_sort);
        let one = terms.mk_int(1);
        let x_plus_one = terms.mk_add([x, one]);
        let trans_c = terms.mk_eq(x_next, x_plus_one);
        system.add_transition_rule(
            [
                ("fr_prop_x".to_string(), terms.sorts.int_sort),
                ("fr_prop_x_next".to_string(), terms.sorts.int_sort),
            ],
            [PredicateApp::new(pred, [x])],
            trans_c,
            pred,
            [x_next],
        );

        (terms, system, pred)
    }

    #[test]
    fn genuinely_inductive_lemma_reaches_fixpoint() {
        let (mut terms, system, pred) = build_system();
        let mut manager = FrameManager::new();

        // `true` is trivially preserved by any transition.
        let true_term = terms.mk_true();
        let lemma_id = manager.add_lemma(pred, true_term, 1);
        manager.next_level();
        assert_eq!(manager.current_level(), 1);

        let fixpoint = manager
            .propagate(&mut terms, &system)
            .expect("SMT queries should not error");
        assert!(
            fixpoint,
            "a genuinely inductive lemma must yield a real fixpoint"
        );

        let lemma = manager
            .get(pred)
            .and_then(|pf| pf.get_lemma(lemma_id))
            .expect("lemma must still exist");
        assert!(
            lemma.is_inductive(),
            "the pushed lemma must be promoted to the infinity level"
        );
    }

    #[test]
    fn non_inductive_lemma_blocks_fixpoint() {
        let (mut terms, system, pred) = build_system();
        let mut manager = FrameManager::new();

        // Genuinely NOT inductive: `x = 0` does not survive
        // `x' = x + 1`.
        let cur_vars = canon_cur_vars(&mut terms, &system, pred);
        let zero = terms.mk_int(0);
        let bad_lemma = terms.mk_eq(cur_vars[0], zero);
        let bad_id = manager.add_lemma(pred, bad_lemma, 1);
        manager.next_level();

        let fixpoint = manager
            .propagate(&mut terms, &system)
            .expect("SMT queries should not error");
        assert!(
            !fixpoint,
            "a non-inductive lemma must NOT be reported as a fixpoint \
                 (the old bug declared a fixpoint unconditionally)"
        );

        let lemma = manager
            .get(pred)
            .and_then(|pf| pf.get_lemma(bad_id))
            .expect("lemma must still exist");
        assert_eq!(
            lemma.level(),
            1,
            "a lemma that failed its inductiveness check must not be \
                 pushed to a higher level"
        );
    }
}
