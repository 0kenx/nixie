//! The ledger of committed arithmetic witnesses, and withdrawing from it.
//!
//! ## What goes wrong without one
//!
//! The search hands each arithmetic variable a rational witness taken from
//! whatever region its currently-assigned constraints still allow
//! (`NlsatSolver::pick_arith_value`). When the constraints on that variable
//! mention no other variable, the pick is as good as any other point in the
//! region and never needs revisiting. Coupling breaks that: after `x` is
//! handed a witness, the region left for `y` in `x·y = 12` depends entirely on
//! *which* witness `x` got, and the region a first-choice `x = 0` leaves for
//! `y` is empty even though the equation has infinitely many solutions.
//!
//! An empty region is therefore two very different things wearing the same
//! face. It is a proof of unsatisfiability when nothing about it was chosen,
//! and it is merely a bad guess when something was. Reading the second as the
//! first is how `x·y = 12` came back `unsat`, and the decision level is no
//! help in telling them apart – level 0 says only that no *Boolean* branch is
//! outstanding, which has no bearing on how many arithmetic witnesses were
//! free picks.
//!
//! ## What this module provides instead
//!
//! [`WitnessLedger`] remembers, for every witness the search commits to, where
//! that witness came from and which values that source has already produced.
//! When the search reaches a dead end it cannot certify as a theory lemma, it
//! *withdraws*: the ledger hands back a [`Withdrawal`] naming the variables
//! whose witnesses are being taken away and, when one of them still has an
//! untried point in its recorded region, the replacement to install.
//!
//! Two properties make this safe to do at any point in the search:
//!
//! * Nothing is learned. A withdrawal changes only which rational number an
//!   arithmetic variable holds; no clause is added, no Boolean assignment is
//!   touched, and conflict analysis never sees it. It cannot interact with
//!   CDCL at all, correctly or otherwise.
//! * Running out is not a proof. A region whose untried points this module's
//!   own bounded enumeration has exhausted is not a region without points, so
//!   an exhausted ledger yields `Unknown` and never `Unsat`.
//!
//! A variable whose region was a single real point is recorded as
//! [`CommittedWitness::Pinned`] rather than as a source to draw from – there
//! is nothing to draw. That distinction is also what
//! `NlsatSolver::certify_forced_chain_conflict` reads: a dead end reached
//! through nothing but pinned variables really is a theory conflict, because
//! no other assignment was ever available to reach it differently.

use nixie_math::polynomial::Var;

use super::NlsatSolver;

// Fork note: this ledger has upstream's shape; the fork's resampler
// drives only part of the surface so far (the algebraic record path).
/// One arithmetic variable's entry in the ledger.
enum CommittedWitness {
    /// The variable's value is an exact real-algebraic point (see
    /// `solver/witness_algebraic.rs`), which this ledger cannot offer a
    /// replacement for.
    ///
    /// It is deliberately **not** [`CommittedWitness::Pinned`]: the point was a
    /// choice among the cells of a decomposition, so it must never license
    /// `NlsatSolver::certify_forced_chain_conflict`, which reads an all-pinned
    /// ledger as "no arithmetic choice was ever made". It is not
    /// [`CommittedWitness::Chosen`] either: the alternatives to `√2` are the
    /// *other roots*, not the rationals crowded around it, every one of which
    /// already violates the equality that produced it. Offering those would
    /// spend the retry allowance on known-failing points. A withdrawal
    /// therefore drops this entry and keeps walking to an earlier genuine
    /// choice; retrying alternative algebraic roots is a later phase.
    Algebraic,
}
impl CommittedWitness {}

/// Chronological record of the arithmetic witnesses the search has committed
/// to, most recent last.
#[derive(Default)]
pub(crate) struct WitnessLedger {
    /// One entry per committed witness.
    entries: Vec<CommittedWitness>,
}

impl WitnessLedger {
    /// Record that `subject` has been given an exact algebraic point.
    ///
    /// See [`CommittedWitness::Algebraic`] for why this is neither a pin nor a
    /// replaceable choice.
    pub(super) fn record_algebraic(&mut self, _subject: Var) {
        self.entries.push(CommittedWitness::Algebraic);
    }
}
impl NlsatSolver {}

#[cfg(test)]
mod tests {}
