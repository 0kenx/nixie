//! BitVector Tactics.
//!
//! This module provides tactics for simplifying and normalizing bitvector
//! constraints before they reach the SAT solver.
pub mod bv_rewriter;
pub(crate) mod bvarray2uf;
pub mod dt2bv;
pub use bv_rewriter::{BvRewriterConfig, BvRewriterStats, BvRewriterTactic};
pub use bvarray2uf::{BvArray2UfConfig, BvArray2UfStats, BvArray2UfTactic};
