//! `tests`: tests for `heuristics`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;

/// Run `f` on a dedicated 128 KiB stack: overflow aborts the process, so
/// returning at all is part of the assertion.
///
/// This stack and every depth below were scaled down together by a factor
/// of 8 (from 1 MiB / 100 000).  The pin is the ~10 bytes of stack per
/// nesting level, not the absolute depth, and the smaller pair keeps the
/// interned terms out of swap.  Never raise one without the other.
fn run_on_small_stack<T: Send + 'static>(f: impl FnOnce() -> T + Send + 'static) -> T {
    std::thread::Builder::new()
        .stack_size(1 << 17)
        .spawn(f)
        .expect("spawning the constrained-stack test thread should succeed")
        .join()
        .expect("the constrained-stack thread must not panic")
}

/// The three converted walks must survive a 12 500-deep term on a 128 KiB
/// stack (the retired recursions overflowed) and produce pinned values.
#[test]
fn heuristic_walks_survive_deep_terms_on_a_tiny_stack() {
    const DEPTH: usize = 12_500;
    run_on_small_stack(|| {
        let mut m = TermManager::new();
        let int_sort = m.sorts.int_sort;
        let x = m.mk_var("x", int_sort);
        let mut chain = x;
        for _ in 0..DEPTH {
            chain = m.mk_apply("f", [chain], int_sort);
        }

        let heuristic = InstantiationHeuristic::new(MBQIHeuristics::new());
        // Every f-application plus the variable leaf counts one.
        assert_eq!(heuristic.body_complexity(chain, &m), DEPTH + 1);

        let vars = heuristic.collect_vars_in_pattern(&[chain], &m);
        assert_eq!(vars.len(), 1, "x is reachable through the Apply chain");

        let scorer = MultiTriggerScorer::new(ScorerPolicy::Ranked, 4);
        let vars = scorer.collect_vars(chain, &m);
        assert_eq!(vars.len(), 1);
        assert!(!scorer.is_ground(chain, &m));
    });
}

/// Pin `body_complexity` on a small mixed term: `Eq` descends both
/// sides, `Apply` descends args, everything else is a leaf.
#[test]
fn body_complexity_pins_semantics() {
    let mut m = TermManager::new();
    let int_sort = m.sorts.int_sort;
    let x = m.mk_var("x", int_sort);
    let y = m.mk_var("y", int_sort);
    let f_x = m.mk_apply("f", [x], int_sort);
    let eq = m.mk_eq(f_x, y);

    let heuristic = InstantiationHeuristic::new(MBQIHeuristics::new());
    // eq + f(x) + x + y = 4 nodes.
    assert_eq!(heuristic.body_complexity(eq, &m), 4);

    // Shared subterms are counted once (visited set semantics).
    let shared = m.mk_eq(f_x, f_x);
    let expected = if shared == m.mk_true() {
        // mk_eq may fold t = t to true; then the pin is trivial.
        1
    } else {
        3
    };
    assert_eq!(heuristic.body_complexity(shared, &m), expected);
}

#[test]
fn test_mbqi_heuristics_creation() {
    let heuristics = MBQIHeuristics::new();
    assert!(heuristics.enable_conflict_analysis);
}

#[test]
fn test_conservative_heuristics() {
    let heuristics = MBQIHeuristics::conservative();
    assert_eq!(
        heuristics.quantifier_selection,
        SelectionStrategy::MostConstrained
    );
}

#[test]
fn test_aggressive_heuristics() {
    let heuristics = MBQIHeuristics::aggressive();
    assert_eq!(
        heuristics.quantifier_selection,
        SelectionStrategy::BreadthFirst
    );
}

#[test]
fn test_instantiation_heuristic_creation() {
    let config = MBQIHeuristics::new();
    let heuristic = InstantiationHeuristic::new(config);
    assert_eq!(heuristic.quantifier_scores.len(), 0);
}

#[test]
fn test_success_rate_tracker() {
    let mut sr = SuccessRate::new();
    assert_eq!(sr.rate(), 0.5);

    sr.record(true);
    assert_eq!(sr.rate(), 1.0);

    sr.record(false);
    assert_eq!(sr.rate(), 0.5);
}

#[test]
fn test_quantifier_queue_creation() {
    let config = MBQIHeuristics::new();
    let heuristic = InstantiationHeuristic::new(config);
    let queue = QuantifierQueue::new(heuristic);
    assert!(queue.is_empty());
}

#[test]
fn test_selection_strategy_equality() {
    assert_eq!(SelectionStrategy::Sequential, SelectionStrategy::Sequential);
    assert_ne!(SelectionStrategy::Sequential, SelectionStrategy::Random);
}

#[test]
fn test_trigger_selection_equality() {
    assert_eq!(TriggerSelection::All, TriggerSelection::All);
    assert_ne!(TriggerSelection::All, TriggerSelection::MinVars);
}

#[test]
fn test_resource_allocation_equality() {
    assert_eq!(ResourceAllocation::Balanced, ResourceAllocation::Balanced);
    assert_ne!(ResourceAllocation::Balanced, ResourceAllocation::Aggressive);
}
