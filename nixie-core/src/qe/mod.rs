//! Quantifier Elimination Enhancements
//!
//! Provides advanced quantifier elimination techniques:
//! - Term Graph: For analyzing term structure in QE
//! - QE Lite: Fast approximate quantifier elimination
//! - MBI: Model-Based Interpolation
//!
//! # Example
//!
//! ```ignore
//! use nixie_core::qe::{QeLite, Mbi};
//!
//! // Try fast QE first
//! let lite = QeLite::new();
//! if let Some(result) = lite.eliminate(formula, vars) {
//!     return result;
//! }
//!
//! // Fall back to full QE
//! ```

mod mbi;
mod qe_lite;

pub use mbi::{MbiConfig, MbiInterpolant, MbiSolver, MbiStats};
pub use qe_lite::{QeLiteConfig, QeLiteResult, QeLiteSolver, QeLiteStats};

// Phase 2 enhancements
pub mod array;
pub mod bv;
pub mod datatype;
pub mod string;
