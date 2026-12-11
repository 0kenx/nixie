//! Normal form conversions for boolean formulas
//!
//! This module provides utilities for converting boolean formulas to
//! NNF (Negation Normal Form) and to an equisatisfiable CNF, and Skolemization
//! for quantifier elimination.
//!
//! Split into submodules so each stays well under the workspace's line-count
//! ceiling (mirrors the precedent set by `ast/manager/query.rs` ->
//! `query/{size_depth,simplify,substitute,tests}.rs`):
//!
//! * `cnf_tseitin` (private) -- `to_cnf_tseitin`, the equisatisfiable,
//!   linear-size definitional conversion.
//! * `nnf` (private) -- `simplify_boolean`, [`to_nnf`], `is_nnf`.
//! * `skolem` (private) -- [`skolemize`], [`skolemize_with_counter`],
//!   `eliminate_universal_quantifiers`.
//!
//! The *equivalent* (naive distribution) `to_cnf` / `to_dnf` pair that used
//! to live here was removed in #129's sweep: no caller in the workspace,
//! and its output could be exponential in the input's size by contract (a
//! formula equivalent to a nested `Iff`/`Xor` chain genuinely is), whereas
//! every caller wants the equisatisfiable form. `nixie-proof`'s own
//! clause-level Tseitin transformer (`cnf.rs`) went with it, for the same
//! reason.
//!
//! # Iterative conversion
//!
//! Every pass here used to recurse natively once per level of input-term
//! nesting, with no depth guard at all: a pathologically deep (but validly
//! constructed, e.g. built directly via `mk_*`/`intern` rather than parsed)
//! term could overflow the call stack and abort the process. The public
//! entry points (`to_cnf_tseitin`, `to_nnf`, `skolemize`), plus
//! `simplify_boolean`, `is_nnf` and `eliminate_universal_quantifiers`, are
//! converted to use an explicit heap stack instead, mirroring the pattern
//! established by `ast::manager::query`'s `substitute`/`simplify`/
//! `term_size`/`term_depth` conversions: a `Vec`-backed work list replaces
//! the native call stack and can grow arbitrarily (bounded by memory, not the
//! fixed native stack).
//!
//! # Capture avoidance
//!
//! Skolemization and universal-quantifier elimination both call
//! `TermManager::substitute` to ground out bound variables. That routine is
//! itself capture-avoiding and (as of this same conversion session) uses an
//! explicit heap stack rather than native recursion -- see
//! `ast::manager::query::substitute`'s module doc comment. Neither function
//! here needed any change to *how* it uses `substitute`; they already
//! delegate the substitution itself rather than reimplementing it, so they
//! inherit both properties for free.

mod cnf_tseitin;
mod nnf;
mod skolem;

#[cfg(test)]
mod tests;

pub(crate) use cnf_tseitin::to_cnf_tseitin;
#[cfg(test)]
pub(crate) use nnf::simplify_boolean;
pub use nnf::{is_nnf, to_nnf};
#[cfg(test)]
pub(crate) use skolem::eliminate_universal_quantifiers;
pub use skolem::{skolemize, skolemize_with_counter};
