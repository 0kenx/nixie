//! The components of [`super::Simplex`] that have one owner (ADR 0029 rule
//! 3): fields only one of the tableau's files touches live in a struct of
//! their own, and the flat tableau holds the struct.

use super::S6ScanKind;
#[cfg(not(feature = "std"))]
use crate::prelude::Vec;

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
