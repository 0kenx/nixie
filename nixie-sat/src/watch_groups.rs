//! Sampled, read-only opportunity measurement for shared blocking literals.
//! This module is absent unless `bcp-groups` is enabled. No observation is a
//! propagation certificate or a solver policy input.

use crate::{Solver, literal::Lit, trail::Trail, watched::Watcher};
use rustc_hash::FxHashMap;
use std::io::{self, Write};
use std::num::NonZeroU64;

const MAX_SNAPSHOT_ENTRIES: usize = 262_144;
const MAX_HISTORY_ENTRIES: usize = 1_000_000;
const MAX_HISTORY_LISTS: usize = 65_536;

#[derive(Debug)]
struct Entry {
    clause: u32,
    blocker: u32,
    true_at_entry: bool,
}

#[derive(Debug)]
pub(crate) struct Sample {
    trigger: u32,
    ordinal: u64,
    conflict_bin: usize,
    entries: Vec<Entry>,
    hits: Vec<bool>,
}

impl Sample {
    pub(crate) fn observe(&mut self, watcher: Watcher, hit: bool) {
        let entry = &self.entries[self.hits.len()];
        assert_eq!(
            (entry.clause, entry.blocker),
            (watcher.clause.0, watcher.blocker.code())
        );
        assert!(
            !entry.true_at_entry || hit,
            "true blocker changed during forward propagation"
        );
        self.hits.push(hit);
    }
}

#[derive(Debug)]
struct Previous {
    ordinal: u64,
    members: Vec<(u32, u32)>,
}

#[derive(Debug, Default)]
struct Counts {
    lists_seen: u64,
    offered_entries: u64,
    samples: u64,
    skipped_lists: u64,
    skipped_entries: u64,
    visited: u64,
    hits: u64,
    entry_true: u64,
    entry_true_groups: u64,
    actual_true_groups: u64,
    large_group_entries: u64,
    adjacent_hits: u64,
    removed: u64,
    blocker_updates: u64,
    conflict_samples: u64,
    history_pairs: u64,
    history_old_entries: u64,
    history_new_entries: u64,
    history_unchanged: u64,
    history_gap_sum: u64,
    history_gap_max: u64,
    history_skipped: u64,
    history_resets: u64,
    // Group-size bins: 1, 2, 3, 4..7, 8..15, 16..31, 32+.
    group_counts: [u64; 7],
    group_entries: [u64; 7],
    // Conflict bins: 0, 1..1023, 1024..16383, 16384+.
    // Columns: visited, entry-true hits, duplicate checks, large-group entries.
    by_conflicts: [[u64; 4]; 4],
}

#[derive(Debug)]
pub(crate) struct Collector {
    stride: NonZeroU64,
    counts: Counts,
    history: FxHashMap<u32, Previous>,
    history_entries: usize,
    history_limit: usize,
}

impl Collector {
    fn new(stride: NonZeroU64) -> Self {
        Self {
            stride,
            counts: Counts::default(),
            history: FxHashMap::default(),
            history_entries: 0,
            history_limit: MAX_HISTORY_ENTRIES,
        }
    }

    pub(crate) fn clear_history(&mut self) {
        self.history.clear();
        self.history_entries = 0;
        self.counts.history_resets += 1;
    }

    pub(crate) fn begin(
        &mut self,
        trigger: Lit,
        watches: &[Watcher],
        trail: &Trail,
        conflicts: u64,
    ) -> Option<Sample> {
        if watches.is_empty() {
            return None;
        }
        let ordinal = self.counts.lists_seen;
        self.counts.lists_seen += 1;
        self.counts.offered_entries += watches.len() as u64;
        if !ordinal.is_multiple_of(self.stride.get()) {
            return None;
        }
        if watches.len() > MAX_SNAPSHOT_ENTRIES {
            self.counts.skipped_lists += 1;
            self.counts.skipped_entries += watches.len() as u64;
            return None;
        }
        let conflict_bin = match conflicts {
            0 => 0,
            1..=1023 => 1,
            1024..=16383 => 2,
            _ => 3,
        };
        Some(Sample {
            trigger: trigger.code(),
            ordinal,
            conflict_bin,
            entries: watches
                .iter()
                .map(|w| Entry {
                    clause: w.clause.0,
                    blocker: w.blocker.code(),
                    true_at_entry: trail.lit_val_hot(w.blocker) > 0,
                })
                .collect(),
            hits: Vec::with_capacity(watches.len()),
        })
    }

    pub(crate) fn finish(&mut self, sample: Sample, after: &[Watcher], conflict: bool) {
        assert!(conflict || sample.hits.len() == sample.entries.len());
        let mut at_entry = FxHashMap::<u32, u64>::default();
        let mut actual = FxHashMap::<u32, u64>::default();
        let mut previous_hit = None;
        let c = &mut self.counts;
        c.samples += 1;
        c.conflict_samples += u64::from(conflict);
        c.visited += sample.hits.len() as u64;
        let mut entry_hits = 0;
        for (entry, &hit) in sample.entries.iter().zip(&sample.hits) {
            if entry.true_at_entry {
                *at_entry.entry(entry.blocker).or_default() += 1;
                entry_hits += 1;
            }
            if hit {
                c.hits += 1;
                *actual.entry(entry.blocker).or_default() += 1;
                c.adjacent_hits += u64::from(previous_hit == Some(entry.blocker));
                previous_hit = Some(entry.blocker);
            } else {
                previous_hit = None;
            }
        }
        c.entry_true += entry_hits;
        c.entry_true_groups += at_entry.len() as u64;
        c.actual_true_groups += actual.len() as u64;
        let mut large_entries = 0;
        for &size in at_entry.values() {
            let bin = match size {
                0 => unreachable!(),
                1 => 0,
                2 => 1,
                3 => 2,
                4..=7 => 3,
                8..=15 => 4,
                16..=31 => 5,
                _ => 6,
            };
            c.group_counts[bin] += 1;
            c.group_entries[bin] += size;
            if size >= 4 {
                large_entries += size;
            }
        }
        c.large_group_entries += large_entries;
        let row = &mut c.by_conflicts[sample.conflict_bin];
        for (field, delta) in row.iter_mut().zip([
            sample.hits.len() as u64,
            entry_hits,
            entry_hits - at_entry.len() as u64,
            large_entries,
        ]) {
            *field += delta;
        }

        // Compaction preserves clause order. Include the untouched conflict
        // tail for membership comparisons, but never count it as visited.
        let mut survivors = after.iter().peekable();
        for entry in &sample.entries {
            if let Some(w) = survivors.peek()
                && w.clause.0 == entry.clause
            {
                c.blocker_updates += u64::from(w.blocker.code() != entry.blocker);
                survivors.next();
            } else {
                c.removed += 1;
            }
        }
        assert!(
            survivors.next().is_none(),
            "watch order changed outside compaction"
        );

        let mut before: Vec<_> = sample
            .entries
            .iter()
            .map(|e| (e.clause, e.blocker))
            .collect();
        before.sort_unstable();
        if let Some(previous) = self.history.remove(&sample.trigger) {
            self.history_entries -= previous.members.len();
            let gap = sample.ordinal - previous.ordinal;
            c.history_pairs += 1;
            c.history_gap_sum += gap;
            c.history_gap_max = c.history_gap_max.max(gap);
            c.history_old_entries += previous.members.len() as u64;
            c.history_new_entries += before.len() as u64;
            c.history_unchanged += intersection_count(&previous.members, &before);
        }
        if self.history_entries + after.len() <= self.history_limit
            && self.history.len() < MAX_HISTORY_LISTS
        {
            let mut members: Vec<_> = after
                .iter()
                .map(|w| (w.clause.0, w.blocker.code()))
                .collect();
            members.sort_unstable();
            self.history_entries += members.len();
            self.history.insert(
                sample.trigger,
                Previous {
                    ordinal: sample.ordinal,
                    members,
                },
            );
        } else {
            c.history_skipped += 1;
        }
    }

    fn write_report(&self, mut out: impl Write) -> io::Result<()> {
        let c = &self.counts;
        write!(
            out,
            "{{\"schema\":\"nixie-watch-groups/1\",\"stride\":{}",
            self.stride
        )?;
        write!(
            out,
            ",\"snapshot_entry_limit\":{MAX_SNAPSHOT_ENTRIES},\"history_entry_limit\":{},\"history_list_limit\":{MAX_HISTORY_LISTS}",
            self.history_limit
        )?;
        macro_rules! fields {
            ($($field:ident),* $(,)?) => { $(write!(out, ",\"{}\":{}", stringify!($field), c.$field)?;)* };
        }
        fields!(
            lists_seen,
            offered_entries,
            samples,
            skipped_lists,
            skipped_entries,
            visited,
            hits,
            entry_true,
            entry_true_groups,
            actual_true_groups,
            large_group_entries,
            adjacent_hits,
            removed,
            blocker_updates,
            conflict_samples,
            history_pairs,
            history_old_entries,
            history_new_entries,
            history_unchanged,
            history_gap_sum,
            history_gap_max,
            history_skipped,
            history_resets
        );
        write!(
            out,
            ",\"duplicate_entry_true\":{},\"duplicate_actual_true\":{}",
            c.entry_true - c.entry_true_groups,
            c.hits - c.actual_true_groups
        )?;
        // Debug formatting of fixed arrays of integers is also valid JSON.
        writeln!(
            out,
            ",\"group_counts\":{:?},\"group_entries\":{:?},\"by_conflicts\":{:?}}}",
            c.group_counts, c.group_entries, c.by_conflicts
        )
    }
}

fn intersection_count(a: &[(u32, u32)], b: &[(u32, u32)]) -> u64 {
    let (mut i, mut j, mut count) = (0, 0, 0);
    while i < a.len() && j < b.len() {
        match a[i].cmp(&b[j]) {
            core::cmp::Ordering::Less => i += 1,
            core::cmp::Ordering::Greater => j += 1,
            core::cmp::Ordering::Equal => {
                count += 1;
                i += 1;
                j += 1;
            }
        }
    }
    count
}

impl Solver {
    /// Enable sampled shared-blocker observations for this solver, resetting
    /// earlier observations. Available only with the `bcp-groups` feature.
    /// Observed timings include instrumentation overhead and are not solver
    /// throughput measurements. Sampling uses nonempty watch-list ordinals.
    pub fn enable_watch_group_stats(&mut self, stride: NonZeroU64) {
        self.probes.watch_group_stats = Some(Box::new(Collector::new(stride)));
    }

    /// Write one JSON report. Counters describe sampled visits, and persistence
    /// compares successive sampled visits of a trigger. Oversize samples and
    /// history capacity omissions are explicitly counted. Collection must
    /// first be enabled with [`Self::enable_watch_group_stats`].
    pub fn write_watch_group_report(&self, out: impl Write) -> io::Result<()> {
        match &self.probes.watch_group_stats {
            Some(stats) => stats.write_report(out),
            None => Err(io::Error::new(
                io::ErrorKind::InvalidInput,
                "watch group observations are disabled",
            )),
        }
    }

    pub(crate) fn clear_watch_group_history(&mut self) {
        if let Some(stats) = &mut self.probes.watch_group_stats {
            stats.clear_history();
        }
    }
}

#[cfg(test)]
mod tests;
