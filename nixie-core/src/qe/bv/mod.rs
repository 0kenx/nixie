//! BitVector Quantifier Elimination.
//!
//! This module provides quantifier elimination for bitvector formulas.
pub mod plugin;
pub mod simplification;
pub use plugin::{BvConstraint, BvQeConfig, BvQePlugin, BvQeStats};
pub use simplification::{BvSimplificationConfig, BvSimplificationStats, BvSimplifier, BvTerm};
