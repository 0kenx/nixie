//! Syntax diagnostics.
//!
//! Every error carries a [`Span`]. Nothing in this crate reports a failure
//! without saying where it happened: this is the user-facing surface of the
//! whole TLA+ pipeline, and a parser that cannot point at the offending token
//! is not usable as a SANY replacement.

use crate::span::Span;
use thiserror::Error;

/// What went wrong.
#[derive(Debug, Clone, PartialEq, Eq, Error)]
pub enum ErrorKind {
    /// A recursive walker was refused a level of the thread's stack
    /// budget (`nixie_base::stack`): the input nests too deeply for the
    /// stack this run has.
    #[error(
        "the stack budget was exhausted here: the input nests too deeply for this thread's stack"
    )]
    StackBudgetExhausted,
    /// A character that cannot begin any TLA+ lexeme.
    #[error("unexpected character {0:?}")]
    UnexpectedChar(char),

    /// A `"` string literal ran to end of file or end of line.
    #[error("unterminated string literal")]
    UnterminatedString,

    /// A `(*` block comment ran to end of file.
    #[error("unterminated block comment")]
    UnterminatedComment,

    /// A `\` escape inside a string that TLA+ does not define.
    #[error("unknown string escape `\\{0}`")]
    InvalidEscape(char),

    /// A based numeral prefix with no digits after it, e.g. a bare `\h`.
    #[error("numeral prefix `{0}` with no digits")]
    EmptyNumeral(String),

    /// A `\`-word that is not in the (closed) TLA+ operator table.
    #[error("`{0}` is not a TLA+ operator")]
    UnknownOperator(String),

    /// The parser wanted something else here.
    #[error("expected {expected}, found {found}")]
    Unexpected {
        /// What the grammar allowed at this point.
        expected: String,
        /// What was actually there.
        found: String,
    },

    /// Two adjacent operators whose precedence intervals overlap.
    ///
    /// This is the diagnostic that motivates the Pratt parser: an LR encoding
    /// of TLA+ precedence cannot distinguish this case from a generic parse
    /// failure. See `agent/memory/guides/tla-frontend-design.md` §1.0.
    #[error(
        "`{left}` ({left_lo}-{left_hi}) and `{right}` ({right_lo}-{right_hi}) have overlapping precedence; parenthesise to disambiguate"
    )]
    PrecedenceConflict {
        /// Canonical spelling of the operator already applied.
        left: String,
        /// Low end of the left operator's interval.
        left_lo: u8,
        /// High end of the left operator's interval.
        left_hi: u8,
        /// Canonical spelling of the operator that cannot follow it.
        right: String,
        /// Low end of the right operator's interval.
        right_lo: u8,
        /// High end of the right operator's interval.
        right_hi: u8,
    },

    /// A junction-list item that does not line up with the list it belongs to.
    #[error(
        "junction list item starts at column {found}, but the list is aligned at column {expected}"
    )]
    JunctionMisaligned {
        /// Column the enclosing list is aligned at.
        expected: u32,
        /// Column this item was written at.
        found: u32,
    },

    /// Nesting deeper than the configured limit.
    ///
    /// Returned rather than overflowing the stack. `spec/system/tla.md` §2.3
    /// holds the front end to the iterative-walk rule of
    /// `spec/system/term-language.md` §3.4 over user-controlled input; a hand-written
    /// recursive-descent parser is recursion over user-controlled input, so
    /// the depth is bounded explicitly and the limit is a diagnostic.
    #[error("expression nests deeper than the limit of {limit}")]
    RecursionLimit {
        /// The configured maximum depth.
        limit: usize,
    },

    /// A construct that is real TLA+ but outside the milestone-1 fragment.
    ///
    /// Never silently ignored. `spec/system/smtlib.md` §1.2 and
    /// `spec/system/tla.md` §3.1: unhandled input raises an error, it does not
    /// get a default.
    #[error("{construct} is not supported: {note}")]
    Unsupported {
        /// The construct that was found.
        construct: String,
        /// Why it is not supported, and what to do instead.
        note: String,
    },
}

/// A syntax error, located in the source.
#[derive(Debug, Clone, PartialEq, Eq, Error)]
#[error("{span}: {kind}")]
pub struct SyntaxError {
    /// What went wrong.
    pub kind: ErrorKind,
    /// Where it went wrong.
    pub span: Span,
}

impl SyntaxError {
    /// A recursive walker was refused a level of the thread's stack budget
    /// (`nixie_base::stack`): the operation stops here, at no position.
    #[must_use]
    pub fn stack_budget_exhausted() -> Self {
        Self::new(ErrorKind::StackBudgetExhausted, Span::default())
    }
    /// Construct a located error.
    #[must_use]
    pub fn new(kind: ErrorKind, span: Span) -> Self {
        Self { kind, span }
    }
}

/// Result alias for this crate.
pub type Result<T> = core::result::Result<T, SyntaxError>;

/// The stack budget, settled at a public entry point of this crate.
///
/// A recursive walker that was refused a level of the thread's stack budget
/// (`nixie_base::stack`) returned a stand-in; a module parsed, translated or
/// read over stand-ins is not this crate's answer, so a `Ok` is turned into
/// the budget's error.  A mark left on the thread before the call belongs to
/// whoever left it and is cleared first: this call's result speaks of this
/// call only.
pub(crate) fn settle<T>(result: Result<T>) -> Result<T> {
    if nixie_base::stack::StackBudget::take_exhausted() && result.is_ok() {
        return Err(SyntaxError::stack_budget_exhausted());
    }
    result
}
