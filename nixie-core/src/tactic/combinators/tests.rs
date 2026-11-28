//! `tests`: tests for `combinators`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;
use core::sync::atomic::{AtomicUsize, Ordering};

/// Splits any goal into two (identical) subgoals, once.
#[derive(Debug, Default)]
struct SplitInTwo;

impl Tactic for SplitInTwo {
    fn name(&self) -> &str {
        "split-in-two"
    }
    fn apply(&self, goal: &Goal) -> Result<TacticResult> {
        Ok(TacticResult::SubGoals(vec![goal.clone(), goal.clone()]))
    }
}

/// Reports the *first* goal it ever sees as `Solved(Sat)`; every
/// subsequent goal (even if structurally identical) is left pending
/// (`NotApplicable`), simulating "this specific subgoal instance is
/// done, but sibling subgoals from the same split are not".
#[derive(Debug, Default)]
struct ResolveFirstOnly {
    calls: AtomicUsize,
}

impl Tactic for ResolveFirstOnly {
    fn name(&self) -> &str {
        "resolve-first-only"
    }
    fn apply(&self, _goal: &Goal) -> Result<TacticResult> {
        if self.calls.fetch_add(1, Ordering::SeqCst) == 0 {
            Ok(TacticResult::Solved(SolveResult::Sat))
        } else {
            Ok(TacticResult::NotApplicable)
        }
    }
}

#[test]
fn then_tactic_does_not_report_whole_set_solved_from_one_subgoal() {
    // Regression test: `ThenTactic` used to `return` as soon as *any*
    // subgoal came back `Solved(..)`, discarding every other pending
    // subgoal from an earlier split and reporting the whole (still
    // partially unresolved) goal set as solved.
    let goal = Goal::new(vec![]);
    let then = ThenTactic::new(vec![
        Box::new(SplitInTwo),
        Box::new(ResolveFirstOnly::default()),
    ]);

    let result = then.apply(&goal).expect("tactic should not error");
    match result {
        TacticResult::SubGoals(remaining) => {
            assert_eq!(
                remaining.len(),
                1,
                "exactly one of the two split subgoals was resolved; \
                     the other must still be reported as outstanding"
            );
        }
        other => panic!(
            "expected one remaining subgoal to be reported, got {other:?} \
                 (a lone Solved(Sat) would silently ignore the still-pending \
                 sibling subgoal)"
        ),
    }
}

#[test]
fn then_tactic_reports_sat_once_every_subgoal_is_resolved() {
    #[derive(Debug, Default)]
    struct ResolveEverything;
    impl Tactic for ResolveEverything {
        fn name(&self) -> &str {
            "resolve-everything"
        }
        fn apply(&self, _goal: &Goal) -> Result<TacticResult> {
            Ok(TacticResult::Solved(SolveResult::Sat))
        }
    }

    let goal = Goal::new(vec![]);
    let then = ThenTactic::new(vec![Box::new(SplitInTwo), Box::new(ResolveEverything)]);

    let result = then.apply(&goal).expect("tactic should not error");
    assert!(matches!(result, TacticResult::Solved(SolveResult::Sat)));
}

#[test]
fn then_tactic_short_circuits_on_unsat_subgoal() {
    #[derive(Debug, Default)]
    struct FirstIsUnsat {
        calls: AtomicUsize,
    }
    impl Tactic for FirstIsUnsat {
        fn name(&self) -> &str {
            "first-is-unsat"
        }
        fn apply(&self, _goal: &Goal) -> Result<TacticResult> {
            if self.calls.fetch_add(1, Ordering::SeqCst) == 0 {
                Ok(TacticResult::Solved(SolveResult::Unsat))
            } else {
                Ok(TacticResult::Solved(SolveResult::Sat))
            }
        }
    }

    let goal = Goal::new(vec![]);
    let then = ThenTactic::new(vec![
        Box::new(SplitInTwo),
        Box::new(FirstIsUnsat::default()),
    ]);

    let result = then.apply(&goal).expect("tactic should not error");
    assert!(matches!(result, TacticResult::Solved(SolveResult::Unsat)));
}

// Regression tests for: "TimeoutTactic leaks its worker thread on
// timeout" – the worker must be reclaimed (cooperatively, promptly, or
// eventually via the background reaper), never dropped-and-forgotten.

#[test]
fn timeout_tactic_reclaims_a_cooperative_worker_on_timeout() {
    use nixie_time::Duration;

    /// Loops checking `cancellation_requested()`, incrementing
    /// `iterations` each pass, until cancelled or a large iteration
    /// cap (a safety net against a misbehaving test never observing
    /// cancellation).
    #[derive(Debug)]
    struct CooperativeLoop {
        iterations: std::sync::Arc<AtomicUsize>,
    }

    impl Tactic for CooperativeLoop {
        fn name(&self) -> &str {
            "cooperative-loop"
        }
        fn apply(&self, _goal: &Goal) -> Result<TacticResult> {
            for _ in 0..10_000 {
                if cancellation_requested() {
                    return Ok(TacticResult::Failed("cancelled".to_string()));
                }
                self.iterations.fetch_add(1, Ordering::SeqCst);
                std::thread::sleep(Duration::from_millis(2));
            }
            Ok(TacticResult::NotApplicable)
        }
    }

    let iterations = std::sync::Arc::new(AtomicUsize::new(0));
    let tactic = CooperativeLoop {
        iterations: std::sync::Arc::clone(&iterations),
    };
    let timeout = TimeoutTactic::new(std::sync::Arc::new(tactic), 100);

    let result = timeout
        .apply(&Goal::new(vec![]))
        .expect("apply should not error");
    assert!(matches!(result, TacticResult::Failed(_)));

    let count_at_return = iterations.load(Ordering::SeqCst);
    // Give the (already-cancelled) worker a further beat to confirm it
    // actually stopped looping rather than continuing in the
    // background after `apply` returned.
    std::thread::sleep(Duration::from_millis(200));
    let count_after_pause = iterations.load(Ordering::SeqCst);

    assert_eq!(
        count_at_return, count_after_pause,
        "the worker must have stopped incrementing once cancelled, not \
             kept running detached in the background"
    );
}

#[test]
fn timeout_tactic_returns_promptly_for_a_non_cooperative_worker() {
    use nixie_time::{Duration, Instant};

    /// Never checks `cancellation_requested()`; simulates a tactic
    /// that cannot be cooperatively cancelled.
    #[derive(Debug, Default)]
    struct SlowNonCooperative;

    impl Tactic for SlowNonCooperative {
        fn name(&self) -> &str {
            "slow-non-cooperative"
        }
        fn apply(&self, _goal: &Goal) -> Result<TacticResult> {
            std::thread::sleep(Duration::from_secs(5));
            Ok(TacticResult::NotApplicable)
        }
    }

    let timeout = TimeoutTactic::from_box(Box::new(SlowNonCooperative), 20);
    let start = Instant::now();
    let result = timeout
        .apply(&Goal::new(vec![]))
        .expect("apply should not error");
    let elapsed = start.elapsed();

    assert!(matches!(result, TacticResult::Failed(_)));
    // Must return well before the 5s worker naturally finishes: bound
    // generously at 2s to absorb scheduling jitter while still proving
    // `apply` did not block on the non-cooperative worker.
    assert!(
        elapsed < Duration::from_secs(2),
        "TimeoutTactic::apply must return promptly instead of blocking \
             on a non-cooperative worker, elapsed = {elapsed:?}"
    );
}
