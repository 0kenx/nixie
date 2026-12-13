//! The components of [`super::Simplex`] that have one owner (ADR 0029 rule
//! 3): fields only one of the tableau's files touches live in a struct of
//! their own, and the flat tableau holds the struct.

use super::{S6ScanKind, VarId};
#[cfg(not(feature = "std"))]
use crate::prelude::Vec;

/// Deduplicated queue of arithmetic variable indices whose bounds changed
/// since the bound-propagation pass last drained it (issue #149).
///
/// Inactive (`track == false`) on logics that do not run the atom-forcing
/// bound-propagation channel, so an unarmed `note_bound_change` pays one
/// `bool` test and zero allocations.
#[derive(Debug, Default)]
pub(crate) struct BoundDirtyQueue {
    track: bool,
    vars: Vec<VarId>,
    marked: Vec<bool>,
}

impl BoundDirtyQueue {
    /// Enable or disable tracking; clears any stale entries either way.
    #[inline]
    pub(crate) fn set_tracking(&mut self, on: bool) {
        self.track = on;
        self.clear();
    }

    /// Clear queued entries while preserving the `track` flag (used on
    /// `Simplex::reset` / `ArithSolver::reset` during theory resync).
    #[inline]
    pub(crate) fn clear(&mut self) {
        for &v in &self.vars {
            let idx = v as usize;
            if idx < self.marked.len() {
                self.marked[idx] = false;
            }
        }
        self.vars.clear();
    }

    /// Record a bound change on variable `idx` if tracking is enabled.
    #[inline]
    pub(crate) fn mark(&mut self, idx: usize) {
        if !self.track {
            return;
        }
        if idx >= self.marked.len() {
            self.marked.resize(idx + 1, false);
        }
        if !self.marked[idx] {
            self.marked[idx] = true;
            self.vars.push(idx as VarId);
        }
    }

    /// Drain every marked variable, clearing its mark and invoking `f`.
    pub(crate) fn drain_each(&mut self, mut f: impl FnMut(VarId)) {
        for v in self.vars.drain(..) {
            let idx = v as usize;
            if idx < self.marked.len() {
                self.marked[idx] = false;
            }
            f(v);
        }
    }
}

/// The slice-6 candidate bookkeeping of `propagate_bounds_in`.
#[derive(Debug, Default)]
pub(super) struct S6Candidates {
    /// Rows a `bound_ver` bump marked (indexed by basic variable).
    pub(super) mark: Vec<bool>,
    /// The "every row is a candidate" flag (`reset`).
    pub(super) all: bool,
    /// The global derivation inputs as last seen by a pass – a change in
    /// either makes the next pass visit all.
    pub(super) last_globals: Option<(u64, u64, usize)>,
    /// Whether any row has been marked since the previous pass consumed
    /// the marks.  The candidate scan walks the whole `tableau` to FIND the
    /// marked rows; with the global inputs unchanged and this clear there
    /// is none to find, and the walk is skipped (see `propagate_bounds_in`).
    /// Raised by `s6_mark_rows_of` when it marks a row – a bound change on
    /// a variable no row reads raises nothing, and the next pass skips.
    pub(super) any_marked: bool,
    /// This tableau's candidate-scan census (see [`S6ScanKind`]; the same
    /// counts as the process-wide `S6_SCAN_TRACE`, per instance).
    pub(super) census: [u64; S6ScanKind::KindCount as usize],
}
