//! Abstract Syntax Tree for Nixie
//!
//! Terms are arena-allocated and referenced via `TermId` indices.
//! This provides cache-friendly access and cheap copies.

pub mod congruence;
pub mod context;
pub mod egraph;
pub mod eval_ops;
pub mod interpolation;
mod manager;
pub mod model;
pub mod normal_forms;
pub mod pattern;
pub mod pool;
pub mod pp;
pub mod proof;
pub mod sequence;
mod term;
pub mod traversal;
pub mod utils;
pub mod validation;

pub use congruence::{CongruenceClosure, Explanation};
pub use context::{Context, NamedAssertion};
pub use egraph::{EClass, EClassId, EGraph, EGraphStats, ENode, ENodeKind};
pub use interpolation::{InterpolationContext, InterpolationStats};
pub use manager::SubstSession;
pub use manager::bv_fold;
pub use manager::bv_fold::bv_wrap_unsigned;
pub use manager::ff_fold::FfBuildError;
pub use manager::str_fold;
pub use manager::{SubstitutionBuilder, TermManager};
pub use model::{FunctionInterpretation, Model, ModelValue};
pub use normal_forms::{is_nnf, skolemize, skolemize_with_counter, to_nnf};
pub use pattern::{Pattern, Substitution, match_pattern};
pub use pool::MemoryStats;
pub use proof::{Proof, ProofId, ProofNode, ProofRule, ProofStatistics};
pub use term::{MatchCase, RoundingMode, Term, TermId, TermKind};
pub use traversal::{
    TermVisitor, TraversalError, VisitorAction, collect_free_vars, collect_subterms, compute_depth,
    contains_term, count_nodes, get_children, map_terms, traverse,
};
pub use validation::{CachedEvaluator, eval_term, validate_assertion, validate_model};
