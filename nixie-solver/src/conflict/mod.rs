//! Conflict Analysis and Minimization.
//!
//! This module provides advanced conflict analysis techniques for CDCL(T)
//! solving, including conflict minimization, explanation generation, and
//! relevancy tracking.

pub mod clause_learning;
pub(crate) mod implication_graph;
pub mod minimizer;
pub mod relevancy;

pub use clause_learning::{
    ClauseId, ClauseLearner, ClauseLearningConfig, ClauseLearningStats, ClauseMinimizer,
    ImplicationGraph as ClauseImplicationGraph, ImplicationNode as ClauseImplicationNode,
    LearnedClause, LearnedDatabase,
};
pub use implication_graph::{
    ImplicationGraph, ImplicationGraphConfig, ImplicationGraphStats, ImplicationNode, Level, Var,
};
pub use minimizer::{ConflictMinimizer, MinimizerConfig, MinimizerStats};
pub use relevancy::{ImplicationEdge, RelevancyConfig, RelevancyStats, RelevancyTracker};
