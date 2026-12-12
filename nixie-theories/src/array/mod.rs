//! Array theory solver
//!
//! Implements the theory of arrays with read (select) and write (store) operations.
//! This module provides a comprehensive array theory implementation including:
//!
//! ## Core Theory
//! - Basic array axioms:
//!   - Read-over-write same: select(store(a, i, v), i) = v
//!   - Read-over-write different: i ≠ j → select(store(a, i, v), j) = select(a, j)
//!   - Extensionality: (∀i. select(a, i) = select(b, i)) → a = b
//!
//! ## Advanced Features
//! - Multi-dimensional array support with N-dimensional indexing
//! - Quantifier elimination for array formulas
//! - Decidable array property fragments (Bradley-Manna-Sipma)
//! - Cardinality constraints and finite model reasoning
//! - Array abstraction and refinement (CEGAR)
//! - Interpolation for array formulas
//!
//! ## Modules
//! - `solver`: Core array solver with basic axioms
//! - `multi_dimensional`: Multi-dimensional array support
//! - `quantifier_elim`: Array quantifier elimination
//! - `property_fragments`: Decidable array fragments
//! - `cardinality`: Cardinality constraints and reasoning
//! - `abstraction`: Array abstraction and refinement
//! - `interpolation`: Interpolation for arrays

#![allow(
    missing_docs,
    reason = "docs lag for this module's items (part of the 202-item backlog counted in issue #58); the module docs state the contract"
)]

pub mod axioms;
mod cardinality;
pub mod ground_check;
mod interpolation;
mod property_fragments;
mod quantifier_elim;
mod solver;

// Re-export main solver
pub(crate) use ground_check::provably_distinct_indices;
pub use solver::ArraySolver;

// Re-export quantifier elimination
pub use quantifier_elim::{
    ArrayQuantifierEliminator, ArrayQuantifierPattern, InstantiationHeuristic, QuantifiedVar,
    QuantifierEliminationContext, QuantifierType,
};

// Re-export property fragments
pub use property_fragments::{ArithOp, ArrayTerm, IndexTerm, ValueTerm};

// Re-export cardinality
pub use cardinality::BoundType;

// Re-export interpolation
pub use interpolation::{Interpolant, TreeNode, VerificationResult};
