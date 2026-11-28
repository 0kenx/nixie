// NLSAT status (0.3.0): pub(crate), DEFERRED – retained-unwired. Overlaps the
// dedicated nixie-proof crate and would emit proofs for reasoning paths that are
// not yet certified. Integrate certified UNSAT with nixie-proof rather than
// maintaining a parallel in-crate proof subsystem.
//! Proof generation for NLSAT solver.
//!
//! This module provides proof generation capabilities for the NLSAT solver,
//! enabling formal verification and debugging of unsatisfiability results.
//!
//! ## Key Components
//!
//! - **Proof Steps**: Individual inference rules (resolution, theory lemmas, etc.)
//! - **Proof Builder**: Constructs proofs during solving
//! - **Proof Checker**: Validates proof correctness
//! - **Proof Format**: Export to standard formats (LFSC, Alethe, etc.)
//!
//! ## Reference
//!
//! - Z3's proof generation in `nlsat/`
//! - SMT-LIB proof format
//! - Alethe proof format for SMT

#[cfg(test)]
mod tests {}
