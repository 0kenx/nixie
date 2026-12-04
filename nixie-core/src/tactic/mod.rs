//! Tactic framework for Nixie
//!
//! Tactics are transformers that take a Goal and produce sub-Goals.
//! They form the basis of the strategy layer in the solver.

// Existing submodules

pub(crate) mod lia2card;
pub mod mbp;
pub mod nla2bv;
pub mod probe;
pub mod quantifier;

// Phase 2 enhancements
pub mod arith;
pub mod array;
pub mod bv;

// Refactored modules
mod ackermann;
mod aggressive_simplify;
mod bitblast;
mod combinators;
mod core;
mod ctx_simplify;
mod eliminate;
mod pb2bv;
mod propagate;
pub mod registry;
mod simplify;
mod solve_eqs;
mod split;

// Re-export core types
pub use core::{
    ChainConverter, Goal, IdentityConverter, ModelConverter, Precision, SolveResult, Tactic,
    TacticModel, TacticResult,
};

// Re-export registry
pub use registry::{ManagedTactic, TacticRegistry, default_registry};

// Re-export tactics
pub use ackermann::{AckermannizeTactic, StatelessAckermannizeTactic};
pub use aggressive_simplify::{AggressiveSimplifyTactic, StatelessAggressiveSimplifyTactic};
pub use bitblast::{BitBlastTactic, StatelessBitBlastTactic};
pub use combinators::{OrElseTactic, RepeatTactic, ThenTactic, cancellation_requested};
#[cfg(feature = "std")]
pub use combinators::{ParallelTactic, TimeoutTactic};
pub use ctx_simplify::{CtxSolverSimplifyTactic, StatelessCtxSolverSimplifyTactic};
pub use eliminate::{EliminateUnconstrainedTactic, StatelessEliminateUnconstrainedTactic};
pub use pb2bv::{Pb2BvTactic, StatelessPb2BvTactic};
pub use propagate::{PropagateValuesTactic, StatelessPropagateValuesTactic};
pub use simplify::{SimplifyTactic, StatelessSimplifyTactic};
#[cfg(feature = "scripting")]
pub use solve_eqs::ScriptableTactic;
pub use solve_eqs::{
    CondTactic, FailIfTactic, FourierMotzkinTactic, NnfTactic, SolveEqsTactic, StatelessCnfTactic,
    StatelessFourierMotzkinTactic, StatelessNnfTactic, StatelessSolveEqsTactic, TseitinCnfTactic,
    WhenTactic,
};
pub use split::{SplitTactic, StatelessSplitTactic};

// Re-export probe types
pub use probe::{
    AddProbe, AndProbe, ConstProbe, DepthProbe, HasArrayProbe, HasBitVectorProbe,
    HasFloatingPointProbe, HasQuantifierProbe, IsLinearProbe, LtProbe, NegProbe, NodeCountProbe,
    NotProbe, NumConnectivesProbe, NumVarsProbe, OrProbe, Probe, SizeProbe,
};

// Re-export quantifier tactics
pub use quantifier::{
    Binding, GroundTermCollector, Pattern, PatternMatcher, QuantifierInstantiationTactic,
    SkolemizationTactic, UniversalEliminationTactic, contains_quantifier, goal_has_quantifiers,
};

// Re-export DER (Destructive Equality Resolution) types
pub use quantifier::{DerConfig, DerTactic, StatelessDerTactic};

// Re-export MBP types
pub use mbp::{MbpConfig, MbpEngine, MbpResult, MbpTactic, Model as MbpModel, ProjectorKind};

// Re-export NLA2BV types
pub use nla2bv::{Nla2BvConfig, Nla2BvTactic, StatelessNla2BvTactic};

// Re-export LIA2Card types
pub use lia2card::{
    CardinalityConstraint, CardinalityEncoding, Lia2CardConfig, Lia2CardTactic,
    StatelessLia2CardTactic,
};

#[cfg(test)]
mod tests;
