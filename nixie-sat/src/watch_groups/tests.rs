//! `tests`: tests for `watch_groups`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;
use crate::{ClauseId, ConfigPreset, SolverResult, memory::ClauseRef};

fn watches(blockers: &[u32]) -> Vec<Watcher> {
    blockers
        .iter()
        .enumerate()
        .map(|(i, &b)| Watcher::new(ClauseId::new(i as u32), ClauseRef::NULL, Lit::from_code(b)))
        .collect()
}

fn begin(c: &mut Collector, w: &[Watcher], t: &Trail) -> Sample {
    let Some(s) = c.begin(Lit::from_code(0), w, t, 10) else {
        panic!("test visit must be sampled");
    };
    s
}

#[test]
fn counts_shared_true_groups_and_adjacent_runs() {
    let mut c = Collector::new(NonZeroU64::MIN);
    let w = watches(&[2, 2, 2, 2, 4, 4, 6]);
    let mut t = Trail::new(4);
    t.assign_decision(Lit::from_code(2));
    t.assign_decision(Lit::from_code(4));
    let mut s = begin(&mut c, &w, &t);
    for (i, &w) in w.iter().enumerate() {
        s.observe(w, i < 6);
    }
    c.finish(s, &w, false);
    assert_eq!(c.counts.visited, 7);
    assert_eq!(c.counts.entry_true, 6);
    assert_eq!(c.counts.entry_true_groups, 2);
    assert_eq!(c.counts.large_group_entries, 4);
    assert_eq!(c.counts.adjacent_hits, 4);
    assert_eq!(c.counts.group_counts, [0, 1, 0, 1, 0, 0, 0]);
    assert_eq!(c.counts.by_conflicts[1], [7, 6, 4, 4]);
    let mut out = Vec::new();
    assert!(c.write_report(&mut out).is_ok());
    let Ok(report) = serde_json::from_slice::<serde_json::Value>(&out) else {
        panic!("invalid JSON report");
    };
    assert_eq!(report["duplicate_entry_true"], 4);
}

#[test]
fn conflict_tail_is_not_counted_as_a_visit_or_group_member() {
    let mut c = Collector::new(NonZeroU64::MIN);
    let w = watches(&[2, 2, 4, 2, 2, 2]);
    let mut t = Trail::new(3);
    t.assign_decision(Lit::from_code(2));
    let mut s = begin(&mut c, &w, &t);
    for (&w, hit) in w.iter().zip([true, true, false]) {
        s.observe(w, hit);
    }
    c.finish(s, &w, true);
    assert_eq!(c.counts.visited, 3);
    assert_eq!(c.counts.entry_true, 2);
    assert_eq!(c.counts.entry_true_groups, 1);
    assert_eq!(c.counts.large_group_entries, 0);
    assert_eq!(c.counts.removed, 0);
    assert_eq!(c.counts.conflict_samples, 1);
}

#[test]
fn becoming_true_during_a_visit_is_reported_separately() {
    let mut c = Collector::new(NonZeroU64::MIN);
    let w = watches(&[2, 2, 2, 2]);
    let mut t = Trail::new(2);
    let mut s = begin(&mut c, &w, &t);
    s.observe(w[0], false);
    t.assign_decision(Lit::from_code(2));
    for &w in &w[1..] {
        s.observe(w, t.lit_val_hot(w.blocker) > 0);
    }
    c.finish(s, &w, false);
    assert_eq!(c.counts.entry_true, 0);
    assert_eq!(c.counts.hits, 3);
    assert_eq!(c.counts.actual_true_groups, 1);
    assert_eq!(c.counts.adjacent_hits, 2);
}

#[test]
fn tracks_churn_and_exact_sampled_membership() {
    let mut c = Collector::new(NonZeroU64::MIN);
    let w = watches(&[2, 4, 2]);
    let t = Trail::new(5);
    let mut s = begin(&mut c, &w, &t);
    for &w in &w {
        s.observe(w, false);
    }
    let mut after = vec![w[0], w[2]];
    after[0].blocker = Lit::from_code(6);
    c.finish(s, &after, false);
    assert_eq!(c.counts.removed, 1);
    assert_eq!(c.counts.blocker_updates, 1);
    after[1].blocker = Lit::from_code(4);
    after.push(Watcher::new(
        ClauseId::new(3),
        ClauseRef::NULL,
        Lit::from_code(8),
    ));
    let mut s = begin(&mut c, &after, &t);
    for &w in &after {
        s.observe(w, false);
    }
    c.finish(s, &after, false);
    assert_eq!(c.counts.history_pairs, 1);
    assert_eq!(c.counts.history_old_entries, 2);
    assert_eq!(c.counts.history_new_entries, 3);
    assert_eq!(c.counts.history_unchanged, 1);
    assert_eq!(c.counts.history_gap_sum, 1);
    assert_eq!(
        intersection_count(&[(1, 2), (1, 2), (3, 4)], &[(1, 2), (3, 5)]),
        1
    );
}

#[test]
fn sampling_and_memory_omissions_are_explicit() {
    let Some(stride) = NonZeroU64::new(2) else {
        panic!("positive stride");
    };
    let mut c = Collector::new(stride);
    let t = Trail::new(2);
    assert!(c.begin(Lit::from_code(0), &[], &t, 0).is_none());
    let w = watches(&[2, 2]);
    c.history_limit = 1;
    let mut s = begin(&mut c, &w, &t);
    for &w in &w {
        s.observe(w, false);
    }
    c.finish(s, &w, false);
    assert_eq!(c.counts.history_skipped, 1);
    assert!(c.begin(Lit::from_code(0), &w, &t, 0).is_none());
    let oversized = vec![w[0]; MAX_SNAPSHOT_ENTRIES + 1];
    assert!(c.begin(Lit::from_code(0), &oversized, &t, 0).is_none());
    assert_eq!(c.counts.lists_seen, 3);
    assert_eq!(c.counts.skipped_lists, 1);
    assert_eq!(c.counts.skipped_entries, oversized.len() as u64);
    assert_eq!(c.counts.samples, 1);
}

fn seed_history(solver: &mut Solver) {
    let Some(c) = solver.probes.watch_group_stats.as_mut() else {
        panic!("collector disabled");
    };
    let w = watches(&[2]);
    let mut s = begin(c, &w, &Trail::new(2));
    s.observe(w[0], false);
    c.finish(s, &w, false);
    assert_eq!(c.history.len(), 1);
}

#[test]
fn scope_and_solve_boundaries_invalidate_history() {
    let mut solver = Solver::new();
    solver.enable_watch_group_stats(NonZeroU64::MIN);
    seed_history(&mut solver);
    solver.push();
    assert_eq!(
        solver
            .probes
            .watch_group_stats
            .as_ref()
            .map(|c| c.history.len()),
        Some(0)
    );
    seed_history(&mut solver);
    solver.pop();
    assert_eq!(
        solver
            .probes
            .watch_group_stats
            .as_ref()
            .map(|c| c.history.len()),
        Some(0)
    );
    seed_history(&mut solver);
    assert_eq!(solver.solve(), SolverResult::Sat);
    assert_eq!(
        solver
            .probes
            .watch_group_stats
            .as_ref()
            .map(|c| c.history.len()),
        Some(0)
    );
    solver.enable_watch_group_stats(NonZeroU64::MIN);
    assert_eq!(
        solver
            .probes
            .watch_group_stats
            .as_ref()
            .map(|c| c.counts.samples),
        Some(0)
    );
}

#[test]
fn observation_preserves_search_on_sat_and_unsat_pigeonholes() {
    for holes in [3, 4] {
        let mut plain = Solver::with_config(ConfigPreset::CaDiCaL.config());
        let mut observed = Solver::with_config(ConfigPreset::CaDiCaL.config());
        observed.enable_watch_group_stats(NonZeroU64::MIN);
        for solver in [&mut plain, &mut observed] {
            let vars: Vec<_> = (0..4 * holes).map(|_| solver.new_var()).collect();
            for pigeon in 0..4 {
                solver.add_clause((0..holes).map(|h| Lit::pos(vars[pigeon * holes + h])));
            }
            for h in 0..holes {
                for a in 0..4 {
                    for b in a + 1..4 {
                        solver.add_clause([
                            Lit::neg(vars[a * holes + h]),
                            Lit::neg(vars[b * holes + h]),
                        ]);
                    }
                }
            }
        }
        let expected = if holes == 3 {
            SolverResult::Unsat
        } else {
            SolverResult::Sat
        };
        assert_eq!(plain.solve(), expected);
        assert_eq!(observed.solve(), expected);
        assert_eq!(plain.model(), observed.model());
        assert_eq!(
            format!("{:?}", plain.stats()),
            format!("{:?}", observed.stats())
        );
        assert!(
            observed
                .probes
                .watch_group_stats
                .as_ref()
                .is_some_and(|c| c.counts.visited > 0)
        );
    }
}
