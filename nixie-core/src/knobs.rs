//! Knob tables for the term language, and the table macro's rules
//! (`nixie_base::knobs`, re-exported so the crates above this one name one
//! module; ADR 0028).
//!
//! The term manager reads one variable to change what it builds: the
//! bit-vector shift wiring, a row of [`CoreKnobs`] carried by the
//! [`crate::ast::TermManager`] itself (`TermManager::with_knobs`), since the
//! manager is the user's and is built before any solver sees it. The
//! orchestrator's configuration carries the table too
//! (`nixie_solver::SolverConfig::core_knobs`) so the SMT-LIB front end fills
//! both from one `from_env`.

use nixie_base::knob_table;
pub use nixie_base::knobs::*;

knob_table! {
    /// The term language's experiment switches: one row per variable, the
    /// typed default, and the rule an unset variable leaves it at.
    pub struct CoreKnobs {
        /// Constant-distance shifts rewire to concat/extract at term
        /// construction: on (the 509-file matched-null A/B measured 287 vs
        /// 286 with zero verdict flips, and the serial gains are
        /// deterministic – `mcm/54` 6.1×, bitrev 1.5–2× at every width);
        /// `NIXIE_BV_SHIFT_WIRING=0` or empty disables.
        pub bv_shift_wiring: bool = "NIXIE_BV_SHIFT_WIRING", true, on_unless_zero_or_empty;
    }
}
