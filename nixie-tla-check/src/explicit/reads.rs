//! The checks of the search, kept by what each evaluation read
//! ([`nixie_tla::reads`]), where that pays.
//!
//! A lookup reads the state as the evaluation would have, and an evaluation
//! that is kept is recorded first. For a check that is dear and whose answers
//! repeat, that is most of its evaluations saved; for one that reads the
//! whole of every state it is work for nothing. Which it is depends on the
//! model, and is measured while the search runs ([`Gauge`]).

use super::holds;
use super::steps::Steps;
use nixie_tla::reads::{Checks, Hashes};
use nixie_tla::{Env, Evaluator, KeraRef, Name};
use std::sync::Arc;

/// What the threads of a search keep by what was read: the checks that held,
/// and the steps of the actions.
pub(super) struct Kept {
    pub(super) checks: Checks,
    pub(super) steps: Arc<Steps>,
}

impl Kept {
    /// Of `checks` checks, in a search that may hold `max_memory` bytes: an
    /// eighth of them, as the states are what a search cannot do without.
    pub(super) fn new(checks: usize, max_memory: Option<u64>) -> Self {
        let checks = Checks::new(
            checks,
            max_memory.map_or(MAX_BYTES, |m| usize::try_from(m / 8).unwrap_or(MAX_BYTES)),
        );
        let steps = Arc::new(Steps::new(Arc::clone(checks.values())));
        Self { checks, steps }
    }

    /// The bytes held.
    pub(super) fn memory(&self) -> usize {
        self.checks.memory()
    }
}

/// The most bytes kept in a search whose memory is not bounded. What is kept
/// grows with the states – some 2 KB each on the largest model of the corpus
/// – and saves as much of the last as of the first, so the bound is only for
/// a search that would hold little else.
const MAX_BYTES: usize = 1 << 30;

/// The checks asked before the first judgement of whether keeping them pays.
const FIRST_TRIAL: u32 = 256;

/// The longest trial: the evaluations recorded in vain are at most one in
/// [`REST`] in the long run.
const LONGEST_TRIAL: u32 = 1 << 13;

/// How many trials' worth of checks a check that did not pay is left alone.
const REST: u32 = 8;

/// The cost of a test of a lookup, of recording a term's evaluation and of
/// keeping a read, in quarters of the evaluation of a term. Measured: on the
/// model of the corpus that gains least, a dearer read rests checks that
/// would have paid.
const TEST: u64 = 2;
const RECORD: u64 = 1;
const KEEP: u64 = 4;

/// The cost of finding the place an action's steps are kept at, likewise.
const LOOKUP: u64 = 8;

/// Whether one check, on one thread, is worth keeping: judged on a trial of
/// it, and tried again after a rest where it was not. A search's first
/// states repeat little of one another, so no judgement is the last.
#[derive(Debug, Clone)]
pub(super) struct Gauge {
    /// The checks left of the trial, or of the rest.
    left: u32,
    trial: u32,
    resting: bool,
    hits: u64,
    /// Of the trial: the terms evaluated where nothing was kept, what the
    /// lookups and the recording cost.
    work: u64,
    cost: u64,
    /// The terms the evaluations not made would have evaluated, where that is
    /// known.
    saved: Option<u64>,
}

impl Default for Gauge {
    fn default() -> Self {
        Self {
            left: FIRST_TRIAL,
            trial: FIRST_TRIAL,
            resting: false,
            hits: 0,
            work: 0,
            cost: 0,
            saved: None,
        }
    }
}

impl Gauge {
    /// One more check is asked: whether to look it up, and keep it.
    pub(super) fn on(&mut self) -> bool {
        if self.left == 0 {
            if self.resting {
                self.resting = false;
                self.left = self.trial;
            } else {
                let misses = u64::from(self.trial).saturating_sub(self.hits);
                // What the evaluations not made would have cost, were they
                // as the ones that were.
                let saved = match self.saved {
                    Some(saved) => 4 * saved,
                    None => self.hits * (4 * self.work / misses.max(1)),
                };
                let all = self.saved.is_none() && misses == 0;
                if !all && saved <= self.cost {
                    self.resting = true;
                    self.left = self.trial * REST;
                    self.trial = (self.trial * 2).min(LONGEST_TRIAL);
                } else {
                    self.left = self.trial;
                }
            }
            self.hits = 0;
            self.work = 0;
            self.cost = 0;
            self.saved = None;
        }
        self.left -= 1;
        !self.resting
    }

    /// A lookup of `tests` reads found nothing, or what an evaluation of
    /// `saved` terms came to.
    pub(super) fn looked_up(&mut self, tests: usize, saved: Option<u64>) {
        self.cost += LOOKUP + TEST * tests as u64;
        let of = self.saved.get_or_insert(0);
        if let Some(saved) = saved {
            self.hits += 1;
            *of += saved;
        }
    }

    /// An evaluation of `work` terms was recorded, and `reads` reads kept.
    pub(super) fn recorded(&mut self, work: u64, reads: usize) {
        self.work += work;
        self.cost += RECORD * work + KEEP * reads as u64;
    }
}

/// What one thread knows of the checks: whether each is worth keeping, and
/// the hashes of the values of the state asked – of a state for the checks of
/// states, and of the one steps are taken from for those of steps.
pub(super) struct Judged {
    gauges: Vec<Gauge>,
    pub(super) state: Hashes,
    pub(super) steps: Hashes,
}

impl Judged {
    pub(super) fn new(checks: usize) -> Self {
        Self {
            gauges: vec![Gauge::default(); checks],
            state: Hashes::default(),
            steps: Hashes::default(),
        }
    }
}

/// Whether check `i` – `t`, called `what` in a message – holds in `env`, or
/// of the step from it to `next`: evaluated, or known from an evaluation that
/// read the same.
pub(super) fn holds_kept(
    ev: &mut Evaluator,
    (checks, judged, i): (&Checks, &mut Judged, usize),
    t: &KeraRef,
    env: &mut Env,
    mut next: Option<&mut Env>,
    vars: &Arc<nixie_tla::Set<Name>>,
    what: &str,
) -> Result<bool, String> {
    let gauge = &mut judged.gauges[i];
    let hashes = if next.is_some() {
        &mut judged.steps
    } else {
        &mut judged.state
    };
    if !gauge.on() {
        return holds(ev, t, env, next, vars, what);
    }
    let (kept, tests) = checks.holds(i, env, next.as_deref(), hashes);
    gauge.cost += TEST * tests as u64;
    if kept {
        gauge.hits += 1;
        // `NIXIE_TLA_DEBUG_READS=1`: evaluated all the same, and a refusal
        // where it does not hold.
        if debug() && !holds(ev, t, env, next, vars, what)? {
            return Err(format!(
                "internal: {what} was kept for a state it does not hold in"
            ));
        }
        return Ok(true);
    }
    let before = ev.work();
    ev.record();
    let truth = holds(ev, t, env, next.as_deref_mut(), vars, what);
    let reads = ev.recorded();
    let work = ev.work() - before;
    gauge.work += work;
    gauge.cost += RECORD * work;
    let truth = truth?;
    // One that fails ends the search.
    if truth && let Some(reads) = reads {
        gauge.cost += KEEP * reads.len() as u64;
        checks.keep(i, &reads, env, next.as_deref(), hashes);
    }
    Ok(truth)
}

pub(super) fn debug() -> bool {
    static ON: std::sync::OnceLock<bool> = std::sync::OnceLock::new();
    *ON.get_or_init(|| std::env::var_os("NIXIE_TLA_DEBUG_READS").is_some())
}
