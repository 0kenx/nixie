//! Sample clause identities, then count all their BCP and first-UIP events.
//! Diagnostics only: no counter or storage from here influences the solver.

use crate::{ClauseDatabase, ClauseId, Solver};
use rustc_hash::FxHashMap;
use std::{
    io::{self, Write},
    num::NonZeroU64,
    sync::{
        Arc,
        atomic::{AtomicBool, Ordering},
    },
};

const EPOCH: u64 = 4096;
const MAX_ROWS: usize = 250_000;
pub(crate) const HIT: usize = 1;
pub(crate) const PAYLOAD: usize = 2;
pub(crate) const SCAN: usize = 3;
pub(crate) const UNIT: usize = 4;
pub(crate) const CONFLICT: usize = 5;
pub(crate) const ANALYZE: usize = 6;
type Counts = [[u64; 7]; 2];

#[derive(Clone, Copy)]
enum Target {
    Learned(usize),
    Original,
    Deleted,
    Omitted,
}

#[derive(Clone, Copy)]
pub(crate) struct Event {
    target: Target,
    channel: usize,
}

#[derive(Debug)]
struct Row {
    id: ClauseId,
    epoch: u64,
    length: usize,
    glue: u32,
    tier: u8,
    counts: Counts,
}

#[derive(Debug)]
pub(crate) struct Collector {
    stride: NonZeroU64,
    start_conflict: u64,
    active: Arc<AtomicBool>,
    rows: Vec<Row>,
    last: FxHashMap<ClauseId, usize>,
    original: Counts,
    deleted: Counts,
    omitted: Counts,
    overflow: bool,
    limit: usize,
}

/// Owns only a shared diagnostic flag, so nested public solve entry points
/// do not reset the outer call's preprocessing observations. No solver borrow
/// is held and every early return releases the flag.
pub(crate) struct Session(Arc<AtomicBool>);

impl Drop for Session {
    fn drop(&mut self) {
        self.0.store(false, Ordering::Relaxed);
    }
}

fn selected(id: ClauseId, stride: NonZeroU64) -> bool {
    // Fixed SplitMix64 finalizer, independent of the solver RNG. Hashing the
    // identity rather than visit ordinal avoids traffic-dependent sampling.
    let mut x = u64::from(id.0).wrapping_add(0x9e37_79b9_7f4a_7c15);
    x = (x ^ (x >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
    x = (x ^ (x >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
    (x ^ (x >> 31)).is_multiple_of(stride.get())
}

impl Collector {
    fn new(stride: NonZeroU64, start_conflict: u64) -> Self {
        Self {
            stride,
            start_conflict,
            active: Arc::new(AtomicBool::new(false)),
            rows: Vec::new(),
            last: FxHashMap::default(),
            original: [[0; 7]; 2],
            deleted: [[0; 7]; 2],
            omitted: [[0; 7]; 2],
            overflow: false,
            limit: MAX_ROWS,
        }
    }

    pub(crate) fn clear(&mut self, conflicts: u64) {
        self.start_conflict = conflicts;
        self.rows.clear();
        self.last.clear();
        self.original = [[0; 7]; 2];
        self.deleted = [[0; 7]; 2];
        self.omitted = [[0; 7]; 2];
        self.overflow = false;
    }

    fn event(
        &mut self,
        db: &ClauseDatabase,
        id: ClauseId,
        channel: usize,
        conflicts: u64,
    ) -> Event {
        let target = match db.get(id) {
            Some(c) if !c.deleted && c.learned => {
                let epoch = match conflicts.checked_sub(self.start_conflict) {
                    Some(n) => n / EPOCH,
                    None => {
                        self.overflow = true;
                        return Event {
                            target: Target::Omitted,
                            channel,
                        };
                    }
                };
                if let Some(&at) = self.last.get(&id)
                    && self.rows[at].epoch == epoch
                {
                    Target::Learned(at)
                } else if self.rows.len() == self.limit {
                    Target::Omitted
                } else {
                    let at = self.rows.len();
                    self.rows.push(Row {
                        id,
                        epoch,
                        length: c.lits.len(),
                        glue: c.lbd,
                        tier: c.tier as u8,
                        counts: [[0; 7]; 2],
                    });
                    self.last.insert(id, at);
                    Target::Learned(at)
                }
            }
            Some(c) if !c.deleted => Target::Original,
            Some(_) | None => Target::Deleted,
        };
        Event { target, channel }
    }

    fn count(&mut self, event: Event, metric: usize) {
        let counts = match event.target {
            Target::Learned(at) => &mut self.rows[at].counts,
            Target::Original => &mut self.original,
            Target::Deleted => &mut self.deleted,
            Target::Omitted => &mut self.omitted,
        };
        let value = &mut counts[event.channel][metric];
        match value.checked_add(1) {
            Some(next) => *value = next,
            None => self.overflow = true,
        }
    }

    fn write(&self, db: &ClauseDatabase, conflicts: u64, mut out: impl Write) -> io::Result<()> {
        let elapsed = conflicts
            .checked_sub(self.start_conflict)
            .ok_or_else(|| io::Error::other("clause traffic conflict counter moved backwards"))?;
        write!(
            out,
            "{{\"schema\":\"nixie-clause-traffic/1\",\"stride\":{},\"epoch_conflicts\":{EPOCH},\"elapsed_conflicts\":{elapsed},\"overflow\":{},\"original\":{:?},\"deleted\":{:?},\"omitted\":{:?},\"rows\":[",
            self.stride, self.overflow, self.original, self.deleted, self.omitted
        )?;
        for (i, row) in self.rows.iter().enumerate() {
            if i != 0 {
                write!(out, ",")?;
            }
            // Final status is not a lifetime or a missing-future-use claim.
            let status = match db.get(row.id) {
                Some(c) if !c.deleted && c.learned => "learned",
                Some(c) if !c.deleted => "original",
                Some(_) | None => "deleted",
            };
            write!(
                out,
                "{{\"id\":{},\"epoch\":{},\"length\":{},\"glue\":{},\"tier\":{},\"final_status\":\"{status}\",\"counts\":{:?}}}",
                row.id.0, row.epoch, row.length, row.glue, row.tier, row.counts
            )?;
        }
        writeln!(out, "]}}")
    }
}

/// Explicit activation for the instrumented library parity run. Absent from
/// ordinary builds and never a search-policy input.
pub(crate) fn parity_collector() -> Option<Box<Collector>> {
    crate::env::get("NIXIE_CLAUSE_TRAFFIC_PARITY")
        .is_ok_and(|value| value == "1")
        .then(|| Box::new(Collector::new(NonZeroU64::MIN, 0)))
}

pub(crate) fn visit(
    stats: &mut Option<Box<Collector>>,
    db: &ClauseDatabase,
    id: ClauseId,
    channel: usize,
    conflicts: u64,
) -> Option<Event> {
    let stats = stats.as_mut()?;
    if !selected(id, stats.stride) {
        return None;
    }
    let event = stats.event(db, id, channel, conflicts);
    stats.count(event, 0);
    Some(event)
}

pub(crate) fn record(stats: &mut Option<Box<Collector>>, event: Option<Event>, metric: usize) {
    if let (Some(stats), Some(event)) = (stats, event) {
        stats.count(event, metric);
    }
}

pub(crate) fn analyze(
    stats: &mut Option<Box<Collector>>,
    db: &ClauseDatabase,
    id: ClauseId,
    conflicts: u64,
) {
    let Some(stats) = stats else {
        return;
    };
    if !selected(id, stats.stride) {
        return;
    }
    let channel = usize::from(db.get(id).is_some_and(|c| c.lits.len() > 2));
    let event = stats.event(db, id, channel, conflicts);
    stats.count(event, ANALYZE);
}

impl Solver {
    /// Enable a bounded, read-only per-clause cost/use census. The fixed hash
    /// selects roughly one in `stride` clause IDs, independently of their work.
    /// Requires the `clause-traffic` feature. Each outer solve starts a new
    /// session; push/pop/reset also clear it. Ordinary builds have no observer.
    pub fn enable_clause_traffic(&mut self, stride: NonZeroU64) {
        self.probes.clause_traffic = Some(Box::new(Collector::new(stride, self.stats.conflicts)));
    }

    /// Write the current session's JSON census, including omissions/overflow.
    /// Rows count BCP events and main first-UIP expansions, not all possible
    /// semantic uses of a clause. Instrumented timings are not throughput data.
    ///
    /// # Errors
    /// Returns an error if disabled, the conflict clock moved backwards, or
    /// the output writer fails. Counter overflow is explicit in the report.
    pub fn write_clause_traffic(&self, writer: impl Write) -> io::Result<()> {
        let Some(stats) = &self.probes.clause_traffic else {
            return Err(io::Error::other("clause traffic census is disabled"));
        };
        stats.write(&self.clauses, self.stats.conflicts, writer)
    }

    pub(crate) fn begin_clause_traffic_session(&mut self) -> Option<Session> {
        let stats = self.probes.clause_traffic.as_mut()?;
        if stats.active.load(Ordering::Relaxed) {
            return None;
        }
        stats.clear(self.stats.conflicts);
        stats.active.store(true, Ordering::Relaxed);
        Some(Session(Arc::clone(&stats.active)))
    }

    pub(crate) fn clear_clause_traffic(&mut self) {
        if let Some(stats) = &mut self.probes.clause_traffic {
            stats.clear(self.stats.conflicts);
        }
    }
}

#[cfg(test)]
mod tests;
