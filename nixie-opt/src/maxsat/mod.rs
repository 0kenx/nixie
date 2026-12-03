//! MaxSAT solver algorithms.
//!
//! This module implements core-guided MaxSAT algorithms:
//! - Fu-Malik (basic core-guided)
//! - OLL (Opportunistic Literal Learning)
//! - MSU3 (iterative relaxation)
//! - WMax (weighted MaxSAT)
//!
//! Reference: Z3's `opt/maxcore.cpp`, `opt/wmax.cpp`

mod algorithms;
mod core;
mod types;

pub(crate) use core::solver_without;
pub use core::{Core, SoftClause, SoftId, Weight};
pub use types::{
    MaxSatAlgorithm, MaxSatConfig, MaxSatConfigBuilder, MaxSatError, MaxSatResult, MaxSatSolver,
    MaxSatStats,
};

#[cfg(test)]
mod tests;
