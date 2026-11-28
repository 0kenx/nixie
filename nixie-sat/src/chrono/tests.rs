//! `tests`: tests for `chrono`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;
use crate::literal::Var;
use crate::trail::Trail;

/// Build a trail with `x9` as a level-0 fact and `x1..=x5` decided at
/// levels 1..=5, matching the shape used by the backtrack-level tests.
fn chain_trail() -> Trail {
    let mut trail = Trail::new(10);
    trail.assign_decision(Lit::pos(Var::new(9)));
    for v in 1..=5u32 {
        trail.new_decision_level();
        trail.assign_decision(Lit::pos(Var::new(v)));
    }
    trail
}

#[test]
fn test_chrono_disabled() {
    let chrono = ChronoBacktrack::new(false, 100);
    let trail = chain_trail();
    let learnt = vec![Lit::neg(Var::new(5)), Lit::neg(Var::new(1))];

    let level = chrono.compute_backtrack_level(&trail, &learnt, 5, 1);
    assert_eq!(level, 1); // Should use assertion level when disabled
}

// The threshold selects between backjumping and chronological backtracking
// the way Z3's `use_backjumping` does: short hops are backjumped, long ones
// are backtracked chronologically.  A previous revision had this inverted
// (chronological only for *short* hops), which made chronological
// backtracking fire on essentially every conflict – the opposite of the
// heuristic's intent, and the amplifier that turned the level bugs it was
// paired with into false `unsat` answers.
#[test]
fn test_chrono_threshold_selects_backjump_for_short_hops() {
    let trail = chain_trail();
    let learnt = vec![Lit::neg(Var::new(5)), Lit::neg(Var::new(1))];

    // Jump distance is 5 - 1 = 4.
    let short = ChronoBacktrack::new(true, 10);
    assert_eq!(
        short.compute_backtrack_level(&trail, &learnt, 5, 1),
        1,
        "a 4-level hop is below the threshold and must be backjumped"
    );

    let long = ChronoBacktrack::new(true, 2);
    assert_eq!(
        long.compute_backtrack_level(&trail, &learnt, 5, 1),
        4,
        "a 4-level hop exceeds the threshold and must backtrack chronologically"
    );
}

// A unit learned clause is a consequence of the formula alone: it belongs at
// level 0 regardless of how deep the search was when it was derived, and no
// threshold setting may override that.
#[test]
fn test_chrono_never_lifts_a_unit_clause_off_the_root_level() {
    let trail = chain_trail();
    let learnt = vec![Lit::neg(Var::new(5))];

    for threshold in [0, 1, 100] {
        let chrono = ChronoBacktrack::new(true, threshold);
        assert_eq!(
            chrono.compute_backtrack_level(&trail, &learnt, 5, 0),
            0,
            "unit learned clauses must always be installed at the root level"
        );
    }
}

// The asserting literal lives at `conflict_level`, so the rollback must go
// strictly below it – otherwise the literal is still assigned when the
// learned clause implies it and it ends up duplicated on the trail.

// Chronological backtracking keeps the decisions between the assertion
// level and the conflict level instead of throwing them away: with x9 a
// level-0 fact, x1..x4 decided at levels 1..4 and x5 (the UIP) at level 5,
// the clause `¬x5 ∨ ¬x9 ∨ ¬x1` is asserting from level 1 upwards, and a
// chronological rollback stops at level 4 – retaining the levels 2..4 that a
// plain backjump to the assertion level 1 would have discarded.

// Companion test isolating just the level-0-vs-unassigned confusion:
// a clause containing only a level-0 literal (always false) and the
// current-level UIP literal must be recognized as asserting even at
// level 0 itself.
#[test]
fn test_asserting_check_treats_level_zero_as_assigned_not_unassigned() {
    let chrono = ChronoBacktrack::new(true, 100);
    let mut trail = Trail::new(10);

    // Level 0 fact: x0 = true, so ¬x0 is false.
    trail.assign_decision(Lit::pos(Var::new(0)));

    trail.new_decision_level();
    trail.assign_decision(Lit::pos(Var::new(1)));

    let learnt = vec![Lit::neg(Var::new(1)), Lit::neg(Var::new(0))];

    assert!(
        chrono.is_clause_asserting_at_level(&trail, &learnt, 0),
        "with x0 correctly read as false (not unassigned) at level 0, \
             ¬x1 is the sole unassigned literal, so the clause is asserting"
    );
}
