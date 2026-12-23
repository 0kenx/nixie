//! The checks of the search, kept by what each evaluation read
//! ([`nixie_tla::reads`]), where that pays.
//!
//! A lookup reads the state as the evaluation would have, and an evaluation
//! that is kept is recorded first. For a check that is dear and whose answers
//! repeat, that is most of its evaluations saved; for one that reads the
//! whole of every state it is work for nothing. Which it is depends on the
//! model, and is measured while the search runs ([`Gauge`]).

use super::holds;
use nixie_tla::reads::Checks;
use nixie_tla::{Env, Evaluator, KeraRef, Name};
use std::sync::Arc;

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
        }
    }
}

impl Gauge {
    /// One more check is asked: whether to look it up, and keep it.
    fn on(&mut self) -> bool {
        if self.left == 0 {
            if self.resting {
                self.resting = false;
                self.left = self.trial;
            } else {
                let misses = u64::from(self.trial).saturating_sub(self.hits);
                // What the evaluations not made would have cost, were they
                // as the ones that were.
                let saved = self.hits * (4 * self.work / misses.max(1));
                if self.hits < u64::from(self.trial) && saved <= self.cost {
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
        }
        self.left -= 1;
        !self.resting
    }
}

/// Whether check `i` – `t`, called `what` in a message – holds in `env`, or
/// of the step from it to `next`: evaluated, or known from an evaluation that
/// read the same.
pub(super) fn holds_kept(
    ev: &mut Evaluator,
    (checks, gauges, i): (&Checks, &mut [Gauge], usize),
    t: &KeraRef,
    env: &mut Env,
    mut next: Option<&mut Env>,
    vars: &Arc<nixie_tla::Set<Name>>,
    what: &str,
) -> Result<bool, String> {
    let gauge = &mut gauges[i];
    if !gauge.on() {
        return holds(ev, t, env, next, vars, what);
    }
    let (kept, tests) = checks.holds(i, env, next.as_deref());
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
        checks.keep(i, &reads, env, next.as_deref());
    }
    Ok(truth)
}

fn debug() -> bool {
    static ON: std::sync::OnceLock<bool> = std::sync::OnceLock::new();
    *ON.get_or_init(|| std::env::var_os("NIXIE_TLA_DEBUG_READS").is_some())
}
