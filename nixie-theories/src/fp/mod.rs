//! Floating-Point Theory Solver (QF_FP)
//!
//! Implements IEEE 754 floating-point arithmetic for SMT solving.
//! This module provides support for:
//!
//! - Standard floating-point formats (16, 32, 64, 128-bit)
//! - IEEE 754 operations (add, sub, mul, div, fma, sqrt, rem)
//! - Rounding modes (RNE, RNA, RTP, RTN, RTZ)
//! - Special values (NaN, +Inf, -Inf, +0, -0)
//! - Comparisons and predicates
//! - Complete IEEE 754-2019 implementation
//! - Interval arithmetic for range analysis
//!
//! ## Implementation Strategy
//!
//! The solver uses bit-blasting to encode floating-point operations
//! into SAT constraints. This is the most common approach for
//! floating-point SMT solving (used by MathSAT, CVC5, etc.).

/// Constant folding at the term level: the pure half of the solver's
/// `fp_fold` pass (values, operator shapes, rational conversions).
pub mod fold;
pub mod ground_check;
pub(crate) mod ieee754_full;
pub(crate) mod model_finder;
mod solver;

pub use ieee754_full::{FpClass, Ieee754Engine, UnpackedFloat, convert_format};
pub use solver::{FpExactValue, FpFormat, FpRoundingMode, FpSolver, FpValue};
