//! Equality with Uninterpreted Functions (EUF) theory solver
//!
//! Uses Union-Find with path compression for congruence closure.

mod ematching;
mod incremental;
mod proof;
mod solver;
mod union_find;

pub use ematching::{EMatchEngine, Pattern, QuantifiedFormula, Substitution, Trigger, VarId};
pub use incremental::{
    AnalysisData, ConstValue, EClass, EClassId, EGraph, EGraphConfig, EGraphStats, ENode,
};
pub use proof::{Conflict, ProofStep};
pub use solver::{ClassMembers, EufSolver, FuncAppEntry, FunctionProperties};
pub use union_find::UnionFind;
