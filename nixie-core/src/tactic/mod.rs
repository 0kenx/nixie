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

pub use core::{Goal, ModelConverter, Precision, SolveResult, Tactic, TacticModel, TacticResult};

// Re-export registry
pub use registry::{ManagedTactic, TacticRegistry, default_registry};

pub use ackermann::AckermannizeTactic;
#[cfg(test)]
pub(crate) use ackermann::StatelessAckermannizeTactic;
#[cfg(test)]
pub(crate) use bitblast::{BitBlastTactic, StatelessBitBlastTactic};
pub use combinators::{OrElseTactic, RepeatTactic, ThenTactic, cancellation_requested};
#[cfg(feature = "std")]
pub use combinators::{ParallelTactic, TimeoutTactic};
pub use ctx_simplify::CtxSolverSimplifyTactic;
#[cfg(test)]
pub(crate) use ctx_simplify::StatelessCtxSolverSimplifyTactic;
pub use eliminate::EliminateUnconstrainedTactic;
#[cfg(test)]
pub(crate) use eliminate::StatelessEliminateUnconstrainedTactic;
pub use pb2bv::Pb2BvTactic;
#[cfg(test)]
pub(crate) use pb2bv::StatelessPb2BvTactic;
pub use probe::{
    DepthProbe, HasArrayProbe, HasBitVectorProbe, HasQuantifierProbe, IsLinearProbe, LtProbe,
    NodeCountProbe, OrProbe, Probe, SizeProbe,
};
pub use propagate::PropagateValuesTactic;
pub use simplify::{SimplifyTactic, StatelessSimplifyTactic};
#[cfg(test)]
pub(crate) use solve_eqs::ScriptableTactic;
pub use solve_eqs::{FourierMotzkinTactic, SolveEqsTactic};
#[cfg(test)]
pub(crate) use solve_eqs::{StatelessFourierMotzkinTactic, StatelessSolveEqsTactic};
pub use split::SplitTactic;
#[cfg(test)]
pub(crate) use split::StatelessSplitTactic;

pub use quantifier::{
    Binding, GroundTermCollector, Pattern, PatternMatcher, QuantifierInstantiationTactic,
    SkolemizationTactic, contains_quantifier, goal_has_quantifiers,
};

// Re-export DER (Destructive Equality Resolution) types
pub use quantifier::{DerConfig, DerTactic, StatelessDerTactic};

pub use mbp::{MbpConfig, MbpEngine, MbpResult, Model as MbpModel, ProjectorKind};

pub use lia2card::{CardinalityEncoding, Lia2CardConfig, Lia2CardTactic};

#[cfg(test)]
mod tests;
