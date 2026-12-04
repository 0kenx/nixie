//! Arithmetic Tactics.
//!
//! This module provides tactics for simplifying and normalizing arithmetic
//! constraints before they reach the theory solver.

pub(crate) mod arith_bounds;
pub mod card2bv;
pub mod factor;
pub use card2bv::{
    BvTerm, BvVar, Card2BvConfig, Card2BvStats, Card2BvTactic, CardinalityConstraint,
    EncodingMetadata, EncodingResult, EncodingStrategy,
};
pub use factor::{FactorTactic, FactorTacticConfig, FactorTacticStats, Monomial, Polynomial};
