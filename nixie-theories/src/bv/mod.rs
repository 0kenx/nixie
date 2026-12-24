//! BitVector theory solver
//!
//! Implements bit-blasting for fixed-width bit vectors through a hash-consed
//! boolean IR (`bool_ir`, AIG-style complement edges).
//!
//! # Modules
//!
//! - **propagator**: Word-level interval propagation
//! - **solver**: Main bitvector solver with bit-blasting
//! - **word_level**: Word-level reasoning without bit-blasting

mod bool_ir;
pub mod ground_check;
mod propagator;
mod solver;
mod word_level;
pub use word_level::{
    OverflowInfo, SignInfo, SimplifiedTerm, WidthInfo, WordLevelReasoner, WordLevelStats,
};

pub use propagator::{Constraint, Interval, WordLevelPropagator};
pub use solver::{AbstractionKind, BvAbstraction, BvSolver, EmbeddedStats};
