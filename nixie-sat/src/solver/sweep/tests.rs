//! `tests`: tests for `sweep`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;

/// Occurrence counting sanity: both polarity keys must see the
/// binary clauses of a two-var equivalence.
#[test]
fn sweep_occurrences_counts_both_polarities() {
    let mut s = Solver::new();
    for _ in 0..4 {
        let _ = s.new_var();
    }
    s.add_clause_dimacs(&[-1, 2]);
    s.add_clause_dimacs(&[1, -2]);
    let sweeper = Sweeper::new(&s, SWEEP_MIN_EFFORT);
    let occ = s.sweep_occurrences(&sweeper, 0, 1024);
    assert_eq!(occ, Some(2));
}

/// The per-solve tick cap must be re-armed after the per-variable
/// `kitten.clear()` (kissat `clear_sweeper` → `set_kitten_ticks_limit`).
/// Without it, `clear` left the sub-solver unlimited and any solve
/// from the second swept variable on could blow the round budget.
#[test]
fn sweep_ticks_limit_rearmed_after_clear() {
    let mut s = Solver::new();
    for _ in 0..4 {
        let _ = s.new_var();
    }
    s.add_clause_dimacs(&[-1, 2]);
    s.add_clause_dimacs(&[1, -2]);
    let mut sweeper = Sweeper::new(&s, SWEEP_MIN_EFFORT);
    assert_eq!(sweeper.kitten.ticks_limit(), sweeper.limit.ticks);
    s.sweep_one_variable(&mut sweeper, 0);
    // Budget re-armed to the full remaining round budget – never
    // left at the "unlimited" reset value.
    assert_ne!(sweeper.kitten.ticks_limit(), u64::MAX);
    assert!(
        sweeper.kitten.stats.ticks <= sweeper.limit.ticks,
        "one variable's solves stay inside the round budget"
    );
    assert_eq!(
        sweeper.kitten.ticks_limit(),
        sweeper.limit.ticks,
        "re-arm restores the absolute round limit (current + remaining)"
    );
}

/// A raised interrupt flag prevents the round from starting and
/// reaches the loops mid-round (kissat `TERMINATED(sweep_terminated_*)`).
#[test]
fn sweep_respects_interrupt() {
    use core::sync::atomic::AtomicBool;
    let mut s = Solver::new();
    for _ in 0..4 {
        let _ = s.new_var();
    }
    s.add_clause_dimacs(&[-1, 2]);
    s.add_clause_dimacs(&[1, -2]);
    s.add_clause_dimacs(&[-2, 3]);
    s.add_clause_dimacs(&[2, -3]);
    let flag = Arc::new(AtomicBool::new(false));
    s.set_interrupt(flag.clone());
    flag.store(true, Ordering::Relaxed);
    assert_eq!(s.sweep_round(0), SweepOutcome::Ok);
    assert_eq!(
        s.stats.sweep_rounds, 0,
        "interrupted before the round starts"
    );
    // Not interrupted: the round runs (and counts) again after the
    // delay-latch reset – sweep_rounds advances.
    flag.store(false, Ordering::Relaxed);
    s.simp.sweep_delay_count = 0;
    s.simp.sweep_presearch_done = true;
    assert_eq!(s.sweep_round(0), SweepOutcome::Ok);
    assert!(s.stats.sweep_rounds >= 1);
}
