//! `redundant_tests`: a cumulative resource whose declared peak load fits
//! its capacity runs no timetable sweep (issue #106).  Kept in a file of its
//! own so the production module holds no test code (issue #64).
#![allow(
    clippy::unwrap_used,
    reason = "test code: a failed expectation is the failure being reported"
)]
use super::*;
use crate::user_propagator::UserPropagatorManager;

fn install(cp: CpModel) -> UserPropagatorManager {
    let (_, watches, callback) = cp.into_propagator();
    let mut manager = UserPropagatorManager::new();
    manager.register_propagator(callback);
    for watch in watches {
        manager.watch_term(watch);
    }
    manager
}

/// `tasks` optional tasks of the given durations and demands over `width`
/// start values, all under one presence each (or `shared`: one for all).
fn model(
    durations: &[usize],
    demands: &[usize],
    width: usize,
    capacity: i64,
    shared: bool,
) -> (CpModel, Vec<TermId>, TermManager) {
    let mut tm = TermManager::new();
    let mut cp = CpModel::new(&tm);
    let shared_atom = tm.mk_var("shared", tm.sorts.bool_sort);
    let mut presences = Vec::new();
    let tasks = durations
        .iter()
        .zip(demands)
        .enumerate()
        .map(|(i, (&duration, &demand))| {
            let presence = if shared {
                shared_atom
            } else {
                tm.mk_var(&format!("p{i}"), tm.sorts.bool_sort)
            };
            presences.push(presence);
            let entries: Vec<_> = (0..width)
                .map(|j| {
                    let atom = tm.mk_var(&format!("s{i}_{j}"), tm.sorts.bool_sort);
                    (BigInt::from(j), atom)
                })
                .collect();
            OptionalTask {
                presence,
                start: cp.variable(entries, &mut tm).unwrap(),
                duration: duration.into(),
                demand: demand.into(),
            }
        })
        .collect();
    cp.cumulative_optional(tasks, capacity.into(), &mut tm)
        .unwrap();
    (cp, presences, tm)
}

fn peak(durations: &[usize], demands: &[usize]) -> i64 {
    durations
        .iter()
        .zip(demands)
        .filter(|(d, _)| **d > 0)
        .map(|(_, &demand)| demand as i64)
        .sum()
}

/// One callback over `model` with its presences fixed to `truth` (or left
/// unknown): the manager's result and its consequences' transcript.
fn run(cp: CpModel, presences: &[TermId], tm: &TermManager, truth: Option<bool>) -> String {
    let mut manager = install(cp);
    manager.push();
    if let Some(truth) = truth {
        for &presence in presences {
            manager.notify_fixed(presence, tm.mk_bool(truth));
        }
    }
    let mut transcript = format!("{:?}", manager.final_check());
    for consequence in manager.get_consequences() {
        transcript.push_str(&format!("\n{consequence:?}"));
    }
    transcript
}

/// The scheduling shape of the profile that motivated the issue: every
/// demand one, the capacity the task count.  In both presence states the
/// callback runs no timetable sweep, where the same model with one less
/// capacity runs one per check and per candidate – the sweep could only
/// ever have answered "feasible".  The transcript is the same either way:
/// nothing to exclude.
#[test]
fn a_resource_whose_peak_fits_its_capacity_runs_no_timetable_sweep() {
    let durations = vec![1; 16];
    let demands = vec![1; 16];
    let width = 32;
    let bound = peak(&durations, &demands);
    assert_eq!(bound, 16);
    for truth in [None, Some(true), Some(false)] {
        // At the bound: redundant.
        let (cp, presences, tm) = model(&durations, &demands, width, bound, false);
        reset_timetable_sweeps();
        let at_bound = run(cp, &presences, &tm, truth);
        assert_eq!(timetable_sweeps(), 0, "truth = {truth:?}");
        assert!(at_bound.starts_with("Unknown"), "{at_bound}");
        assert_eq!(at_bound, "Unknown", "nothing to exclude at the bound");

        // One below the bound: the sweep runs.
        let (cp, presences, tm) = model(&durations, &demands, width, bound - 1, false);
        reset_timetable_sweeps();
        let below = run(cp, &presences, &tm, truth);
        assert!(
            timetable_sweeps() > 0,
            "one below the bound the resource binds: truth = {truth:?}"
        );
        assert!(below.starts_with("Unknown"), "{below}");
        // Wide start domains make every mandatory part empty, so the
        // binding resource still excludes nothing here.
        assert_eq!(below, "Unknown", "{below}");
    }
}

/// The bound counts every positive-duration task once per declaration –
/// a repeated start is two tasks – and no task of zero duration or zero
/// demand; a shared presence does not lower it (all present is the worst
/// case); a negative capacity is never redundant.
#[test]
fn the_bound_counts_positive_duration_demands_with_multiplicity() {
    for (durations, demands, capacity, redundant) in [
        (vec![0, 1, 1], vec![5, 1, 1], 2, true),
        (vec![1, 1, 1], vec![5, 0, 1], 6, true),
        (vec![1, 1], vec![1, 1], 2, true),
        (vec![1, 1], vec![1, 1], 1, false),
        // Every task on one start variable: two tasks' demands.
        (vec![1, 1], vec![1, 1], 2, true),
        (vec![1, 1], vec![1, 1], 1, false),
    ] {
        for shared in [false, true] {
            let (cp, presences, tm) = model(&durations, &demands, 4, capacity, shared);
            reset_timetable_sweeps();
            let transcript = run(cp, &presences, &tm, Some(true));
            assert_eq!(
                timetable_sweeps() == 0,
                redundant,
                "durations {durations:?} demands {demands:?} capacity {capacity} shared {shared}: {transcript}"
            );
            assert!(
                transcript.starts_with("Unknown") || transcript.starts_with("Unsat"),
                "{transcript}"
            );
        }
    }
    // A negative capacity is infeasible, never redundant.
    let (cp, presences, tm) = model(&[1], &[1], 2, -1, false);
    reset_timetable_sweeps();
    let transcript = run(cp, &presences, &tm, Some(true));
    assert!(transcript.starts_with("Unsat"), "{transcript}");
    assert!(
        timetable_sweeps() > 0,
        "the negative capacity is refuted by the sweep"
    );
    // An invalid declaration is rejected before anything is installed.
    let mut tm = TermManager::new();
    let mut cp = CpModel::new(&tm);
    let atom = tm.mk_var("x", tm.sorts.bool_sort);
    let var = cp.variable(vec![(0.into(), atom)], &mut tm).unwrap();
    let before = cp.statement();
    assert!(
        cp.cumulative(
            vec![Task {
                start: var,
                duration: (-1).into(),
                demand: 1.into()
            }],
            1.into()
        )
        .is_err()
    );
    assert_eq!(cp.statement(), before);
}

/// A redundant resource changes nothing the callback says: the same model
/// with and without it gives one transcript, and the one with it runs no
/// sweep.  Unrelated start variables (the profile's sparse family) are
/// handled as before on both sides.
#[test]
fn a_redundant_resource_changes_nothing_the_callback_says() {
    let build = |with_resource: bool| {
        let mut tm = TermManager::new();
        let mut cp = CpModel::new(&tm);
        let mut presences = Vec::new();
        let mut tasks = Vec::new();
        for i in 0..8 {
            let presence = tm.mk_var(&format!("p{i}"), tm.sorts.bool_sort);
            presences.push(presence);
            let entries: Vec<_> = (0..8)
                .map(|j| {
                    let atom = tm.mk_var(&format!("s{i}_{j}"), tm.sorts.bool_sort);
                    (BigInt::from(j), atom)
                })
                .collect();
            tasks.push(OptionalTask {
                presence,
                start: cp.variable(entries, &mut tm).unwrap(),
                duration: 1.into(),
                demand: 1.into(),
            });
        }
        if with_resource {
            cp.cumulative_optional(tasks, 8.into(), &mut tm).unwrap();
        }
        for i in 0..32 {
            let entries: Vec<_> = (0..8)
                .map(|j| {
                    let atom = tm.mk_var(&format!("u{i}_{j}"), tm.sorts.bool_sort);
                    (BigInt::from(j), atom)
                })
                .collect();
            cp.variable(entries, &mut tm).unwrap();
        }
        (cp, presences, tm)
    };
    let (bare, presences, tm) = build(false);
    let bare = run(bare, &presences, &tm, Some(true));
    let (with, presences, tm) = build(true);
    reset_timetable_sweeps();
    let with = run(with, &presences, &tm, Some(true));
    assert_eq!(timetable_sweeps(), 0);
    assert_eq!(with, bare);
}
