//! Lowering diagnostics.

use nixie_tla_syntax::Span;
use thiserror::Error;

/// Why an expression could not be lowered to the kernel.
#[derive(Debug, Clone, PartialEq, Eq, Error)]
pub enum LowerErrorKind {
    /// A recursive walker was refused a level of the thread's stack
    /// budget (`nixie_base::stack`): the input nests too deeply for the
    /// stack this run has.
    #[error(
        "the stack budget was exhausted here: the input nests too deeply for this thread's stack"
    )]
    StackBudgetExhausted,
    /// A construct that is real TLA+ but has no kernel form.
    ///
    /// Never silently dropped: `spec/system/tla.md` §3.1 requires a construct
    /// the lowering cannot reduce to be an error naming it, never a default,
    /// and a model checker that quietly
    /// ignores a conjunct is exactly how a wrong `sat` ships.
    #[error("{construct} has no kernel form: {note}")]
    Unsupported {
        /// The construct that was found.
        construct: String,
        /// Why, and what to do instead.
        note: String,
    },

    /// An operator was applied to the wrong number of arguments.
    #[error("`{name}` takes {expected} argument(s) but was given {found}")]
    Arity {
        /// The operator.
        name: String,
        /// How many it was defined with.
        expected: usize,
        /// How many it was applied to.
        found: usize,
    },

    /// Inlining did not terminate within the configured budget.
    ///
    /// Almost always a recursive operator: TLA+ allows `RECURSIVE`, and
    /// unfolding it has no fixed point. Returned rather than looping.
    #[error("inlining exceeded the depth limit of {limit}, expanding `{name}`")]
    InlineLimit {
        /// The operator being expanded when the limit was hit.
        name: String,
        /// The configured limit.
        limit: usize,
    },

    /// Lowering did more work than the configured budget allows.
    ///
    /// Deliberately *not* called a depth limit: the budget counts steps of the
    /// lowering walk, which grows with nesting, breadth and inlining alike.
    /// Naming it after depth alone sent one investigation looking for deep
    /// expressions in a file whose largest term had 128 nodes.
    #[error("lowering exceeded its budget of {limit} steps")]
    BudgetExhausted {
        /// The configured budget.
        limit: usize,
    },
}

/// A located lowering error.
#[derive(Debug, Clone, PartialEq, Eq, Error)]
#[error("{span}: {kind}")]
pub struct LowerError {
    /// What went wrong.
    pub kind: LowerErrorKind,
    /// Where it went wrong.
    pub span: Span,
}

impl LowerError {
    /// A recursive walker was refused a level of the thread's stack budget
    /// (`nixie_base::stack`): the operation stops here, at no position.
    #[must_use]
    pub fn stack_budget_exhausted() -> Self {
        Self::new(LowerErrorKind::StackBudgetExhausted, Span::default())
    }
    /// Construct a located error.
    #[must_use]
    pub fn new(kind: LowerErrorKind, span: Span) -> Self {
        Self { kind, span }
    }

    /// An `Unsupported` error.
    #[must_use]
    pub fn unsupported(construct: &str, note: &str, span: Span) -> Self {
        Self::new(
            LowerErrorKind::Unsupported {
                construct: construct.to_string(),
                note: note.to_string(),
            },
            span,
        )
    }
}

/// Result alias for lowering.
pub type Result<T> = core::result::Result<T, LowerError>;
