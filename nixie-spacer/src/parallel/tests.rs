//! `tests`: tests for `parallel`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;

#[test]
fn test_parallel_config() {
    let config = ParallelConfig::default();
    assert_eq!(config.num_workers, 0); // Auto-detect
    assert!(config.parallel_propagation);
}

#[test]
fn test_work_queue() {
    let config = ParallelConfig::default();
    let queue = WorkQueue::new(config);

    let item = WorkItem::PropagateLemma {
        pred: PredId::new(0),
        lemma_id: LemmaId(0),
        from_level: 1,
    };

    assert!(queue.enqueue(item).is_ok());
    assert_eq!(queue.size(), 1);
    assert!(!queue.is_empty());

    let dequeued = queue.dequeue().expect("test operation should succeed");
    assert!(dequeued.is_some());
    assert!(queue.is_empty());
}

#[test]
fn test_work_result() {
    let result = WorkResult::LemmaPropagated {
        lemma_id: LemmaId(0),
        new_level: 2,
    };

    match result {
        WorkResult::LemmaPropagated {
            lemma_id,
            new_level,
        } => {
            assert_eq!(lemma_id, LemmaId(0));
            assert_eq!(new_level, 2);
        }
        _ => panic!("unexpected result type"),
    }
}

#[test]
fn test_parallel_solver_creation() {
    let config = ParallelConfig::default();
    let solver = ParallelFrameSolver::new(config);
    assert_eq!(solver.active_workers(), 0);
}

/// Regression test for the `sweep-backend-misc` triage sweep:
/// `propagate_lemmas` used to report every lemma as
/// `LemmaPropagated` unconditionally, without any inductiveness
/// check. Set up a real CHC system with one genuinely inductive
/// lemma (`true`, trivially preserved by any transition) and one
/// genuinely non-inductive lemma (`x = 0`, violated after one step
/// of `x' = x + 1`), and verify each gets the correct, distinct
/// outcome.
#[test]
fn test_parallel_propagator() {
    use crate::chc::PredicateApp;
    use crate::smt::canon_cur_vars;
    use nixie_core::TermManager;

    let mut terms = TermManager::new();
    let mut system = ChcSystem::new();
    let pred = system.declare_predicate("ParPropInv", [terms.sorts.int_sort]);

    let x = terms.mk_var("par_prop_x", terms.sorts.int_sort);
    let zero = terms.mk_int(0);
    let init_c = terms.mk_eq(x, zero);
    system.add_init_rule(
        [("par_prop_x".to_string(), terms.sorts.int_sort)],
        init_c,
        pred,
        [x],
    );

    let x_next = terms.mk_var("par_prop_x_next", terms.sorts.int_sort);
    let one = terms.mk_int(1);
    let x_plus_one = terms.mk_add([x, one]);
    let trans_c = terms.mk_eq(x_next, x_plus_one);
    system.add_transition_rule(
        [
            ("par_prop_x".to_string(), terms.sorts.int_sort),
            ("par_prop_x_next".to_string(), terms.sorts.int_sort),
        ],
        [PredicateApp::new(pred, [x])],
        trans_c,
        pred,
        [x_next],
    );

    let mut frames = FrameManager::new();

    // Genuinely inductive: `true` is trivially preserved by any
    // transition.
    let true_term = terms.mk_true();
    let inductive_id = frames.add_lemma(pred, true_term, 1);

    // Genuinely NOT inductive: `x = 0` does not survive `x' = x + 1`.
    let cur_vars = canon_cur_vars(&mut terms, &system, pred);
    let zero_again = terms.mk_int(0);
    let noninductive_lemma = terms.mk_eq(cur_vars[0], zero_again);
    let noninductive_id = frames.add_lemma(pred, noninductive_lemma, 1);

    let config = ParallelConfig {
        num_workers: 2,
        parallel_propagation: true,
        parallel_blocking: true,
        max_queue_size: 100,
    };
    let propagator = ParallelPropagator::new(config);

    let lemmas = vec![(pred, inductive_id, 1), (pred, noninductive_id, 1)];
    let results = propagator
        .propagate_lemmas(&mut terms, &system, &frames, lemmas)
        .expect("propagate_lemmas should not error");

    assert_eq!(results.len(), 2);
    assert!(
        matches!(
            results[0],
            WorkResult::LemmaPropagated { lemma_id, new_level }
                if lemma_id == inductive_id && new_level == 2
        ),
        "the `true` lemma must be reported inductive and propagated: {:?}",
        results[0]
    );
    assert!(
        matches!(
            results[1],
            WorkResult::NotInductive { lemma_id } if lemma_id == noninductive_id
        ),
        "the `x = 0` lemma must be reported NOT inductive, not \
             fabricated as propagated: {:?}",
        results[1]
    );
}
