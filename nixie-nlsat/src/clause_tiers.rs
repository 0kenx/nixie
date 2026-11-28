// NLSAT status (0.3.0): pub(crate), DEFERRED – retained-unwired. Overlaps the
// existing Glucose-style `reduce_learned` (protects LBD<=2 glue, sorts by LBD
// then activity) already used by the solver; a full 3-tier engine is duplicative
// churn for uncertain gain. Fold its policy into reduce_learned if ever needed.
//! Clause Tier System
//!
//! This module implements a multi-tier clause management system inspired by
//! modern SAT solvers. Clauses are categorized into tiers based on their quality:
//!
//! - **Core**: Essential clauses (input clauses, very low LBD)
//! - **Tier1**: High-quality learned clauses (low LBD, high usage)
//! - **Tier2**: Medium-quality learned clauses
//! - **Local**: Low-quality clauses (recent but not proven useful)
//!

//! Reference: CaDiCaL and Glucose tier-based clause management
#[cfg(test)]
mod tests {}
