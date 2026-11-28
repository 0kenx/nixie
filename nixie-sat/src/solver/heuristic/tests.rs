//! `tests`: tests for `heuristic`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;

/// A minimal heuristic that does NOT override `on_conflict_var`.
/// This verifies the default no-op implementation compiles and runs cleanly.
struct MinimalHeuristic;

impl BranchingHeuristic for MinimalHeuristic {
    fn select(&mut self, candidates: &[Var], _scores: &[f64]) -> Option<Var> {
        candidates.first().copied()
    }
    // on_conflict_var intentionally omitted – exercises the default impl
    // on_conflict_var_with_lbd intentionally omitted – exercises the default delegation impl
}

/// A heuristic that records what values `on_conflict_var` was called with.
struct RecordingHeuristic {
    recorded_levels: Vec<u32>,
}

impl BranchingHeuristic for RecordingHeuristic {
    fn select(&mut self, candidates: &[Var], _scores: &[f64]) -> Option<Var> {
        candidates.first().copied()
    }

    fn on_conflict_var(&mut self, _var: Var, level: u32) {
        self.recorded_levels.push(level);
    }
}

#[test]
fn test_default_on_conflict_var_is_noop() {
    let mut h = MinimalHeuristic;
    // Calling the default on_conflict_var must compile and be a no-op.
    h.on_conflict_var(Var::new(0), 1);
    h.on_conflict_var(Var::new(7), 0);
    // select still works correctly
    let candidates = [Var::new(3), Var::new(5)];
    let chosen = h.select(&candidates, &[0.0, 0.0]);
    assert_eq!(chosen, Some(Var::new(3)));
}

#[test]
fn test_default_on_conflict_var_with_lbd_delegates_to_on_conflict_var() {
    // When only on_conflict_var is overridden, on_conflict_var_with_lbd should
    // delegate to on_conflict_var, passing lbd as the level argument.
    let mut h = RecordingHeuristic {
        recorded_levels: Vec::new(),
    };
    // Call on_conflict_var_with_lbd – must delegate to on_conflict_var(var, lbd).
    h.on_conflict_var_with_lbd(Var::new(1), 3);
    h.on_conflict_var_with_lbd(Var::new(2), 5);
    assert_eq!(
        h.recorded_levels,
        vec![3, 5],
        "default on_conflict_var_with_lbd must forward lbd to on_conflict_var"
    );
}
