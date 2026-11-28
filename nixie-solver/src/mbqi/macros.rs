//! Macro Support for MBQI
//!
//! This module provides utility macros and helper functions for MBQI implementation.
//! It includes macros for common patterns, debugging, and code generation.

// Used inside the `macro_rules!` bodies below, which rustc's unused-import
// analysis does not see (issue #58).
#[allow(unused_imports, reason = "used inside the macro bodies below")]
use crate::prelude::*;

/// Macro for creating a quantified formula with default parameters
#[macro_export]
macro_rules! quantifier {
    ($term:expr, $vars:expr, $body:expr, universal) => {
        $crate::mbqi::QuantifiedFormula::new($term, $vars, $body, true)
    };
    ($term:expr, $vars:expr, $body:expr, existential) => {
        $crate::mbqi::QuantifiedFormula::new($term, $vars, $body, false)
    };
}

/// Macro for creating an instantiation
#[macro_export]
macro_rules! instantiation {
    ($quantifier:expr, $subst:expr, $result:expr, $gen:expr) => {
        $crate::mbqi::Instantiation::new($quantifier, $subst, $result, $gen)
    };
}

/// Macro for debugging MBQI state
#[macro_export]
macro_rules! mbqi_debug {
    ($($arg:tt)*) => {
        #[cfg(all(feature = "std", feature = "mbqi-debug"))]
        {
            tracing::debug!("[MBQI DEBUG] {}", format!($($arg)*));
        }
    };
}

/// Macro for MBQI tracing
#[macro_export]
macro_rules! mbqi_trace {
    ($($arg:tt)*) => {
        #[cfg(all(feature = "std", feature = "mbqi-trace"))]
        {
            tracing::debug!("[MBQI TRACE] {}", format!($($arg)*));
        }
    };
}

/// Macro for timing MBQI operations
#[macro_export]
macro_rules! mbqi_time {
    ($name:expr, $block:block) => {{
        #[cfg(feature = "std")]
        let start = nixie_time::Instant::now();
        let result = $block;
        #[cfg(feature = "std")]
        {
            let elapsed = start.elapsed();
            mbqi_debug!("{} took {:?}", $name, elapsed);
        }
        result
    }};
}

/// Macro for creating a model completion error
#[macro_export]
macro_rules! completion_error {
    ($msg:expr) => {
        $crate::mbqi::model_completion::CompletionError::CompletionFailed($msg.to_string())
    };
}

/// Macro for creating a finder error
#[macro_export]
macro_rules! finder_error {
    (unsat) => {
        $crate::mbqi::finite_model::FinderError::UnsatAtBound
    };
    (max_bound) => {
        $crate::mbqi::finite_model::FinderError::ExceededMaxBound
    };
    (resource) => {
        $crate::mbqi::finite_model::FinderError::ResourceLimit
    };
}

/// Utility term queries for MBQI, all delegating to [`TermManager`].
///
/// [`TermManager`]: nixie_core::ast::TermManager
///
/// # Why every function here is a one-line adapter
///
/// This module used to carry five independently written, natively
/// recursive term walks (`is_ground`, `free_vars`, `substitute`,
/// `term_depth`, `term_size`), each reimplementing something
/// [`TermManager`] already does. All five shared the same two defects:
///
/// * **A whitelist plus a silent catch-all.** Each matched only
///   `Var`/`And`/`Or`/`Not`/`Neg`/`Apply` and then fell through
///   `_ => <default>` for everything else -- so *every* arithmetic,
///   bit-vector, string, array, floating-point, `Ite`, `Eq`, `Distinct`
///   and datatype operator was treated as a childless leaf.
///   `is_ground((+ x 1))` answered `true`, `free_vars((bvadd x #x01))`
///   answered `{}`, `substitute` returned the term *unchanged*, and
///   `term_depth`/`term_size` answered `1`. None of those signalled
///   anything to the caller.
/// * **No binder awareness at all.** There was no `Forall`/`Exists`/
///   `Let`/`Match` arm anywhere, so a bound variable was reported free
///   (or, via the catch-all, a quantifier body was never entered at all),
///   and `substitute` was not capture-avoiding.
///
/// Additionally all five recursed natively with no guard whatsoever, so a
/// deeply nested (but perfectly valid) term aborted the process with a
/// stack overflow.
///
/// The silent under-substitution is the worst of these: the identical
/// "return the term unchanged when we give up" behaviour in
/// [`TermManager::substitute`]'s retired depth cap was confirmed to be a
/// genuine soundness exposure, not merely degraded output -- quantifier
/// elimination, Spacer/PDR inductive-invariant checking, BMC unrolling
/// and `nixie-theories`' proof-instantiation checker all treat the
/// substituted term as authoritative.
///
/// Rather than patch five whitelists (and have them drift again the next
/// time a `TermKind` variant is added), every function below now
/// delegates to the corresponding [`TermManager`] query, each of which is
/// exhaustive over `TermKind` (no catch-all arm, so a new variant is a
/// compile error), binder-aware, and driven by an explicit heap stack
/// rather than native recursion. This mirrors what
/// [`crate::z3_compat::ext3`]'s `Z3Context::substitute` and
/// `nixie_core::ast::traversal::collect_free_vars` did with their own
/// duplicate walks.
///
/// [`TermManager::substitute`]: nixie_core::ast::TermManager::substitute
pub mod utils {
    use crate::prelude::*;
    use nixie_core::ast::{TermId, TermKind, TermManager};
    use nixie_core::interner::Spur;

    /// The interned name of `term` if it is a `Var`, else `None`.
    ///
    /// [`TermManager`]'s free-variable queries return the `TermId` of each
    /// free occurrence, whereas this module's public API is keyed by
    /// variable *name*; this is the bridge between the two.
    fn var_name(term: TermId, manager: &TermManager) -> Option<Spur> {
        match manager.get(term).map(|t| &t.kind) {
            Some(TermKind::Var(name)) => Some(*name),
            _ => None,
        }
    }

    /// Check whether a term is ground, i.e. has no free variables.
    ///
    /// "Ground" here means exactly "the free-variable set is empty" under
    /// standard first-order scoping: a `Var` occurrence is *not* counted
    /// when it lies inside a `Forall`/`Exists`/`Let` binding of the same
    /// name and sort, or inside a `Match` case that pattern-binds it. So
    /// `(forall ((x Int)) (> x 0))` is ground, while
    /// `(forall ((x Int)) (P x z))` is not (`z` is free) and `(+ x 1)` is
    /// not.
    ///
    /// Expressed directly as `free_vars(..).is_empty()` (via
    /// [`TermManager::free_vars_including_patterns`]) rather than as its
    /// own structural walk -- see this module's doc comment.
    ///
    /// [`TermManager::free_vars_including_patterns`]: nixie_core::ast::TermManager::free_vars_including_patterns
    pub fn is_ground(term: TermId, manager: &TermManager) -> bool {
        manager.free_vars_including_patterns(term).is_empty()
    }

    /// Collect the names of all free variables in a term.
    ///
    /// Delegates to [`TermManager::free_vars_including_patterns`] -- the
    /// **pattern-aware** variant, which also walks `Forall`/`Exists`
    /// trigger patterns (inside the owning quantifier's own scope, so a
    /// trigger's references to the bound variables stay bound). Every
    /// consumer of this module reasons about groundedness and about
    /// variable *names*, never about `get_children`-shaped term structure,
    /// and for such a guard over-reporting a free variable is safe while
    /// under-reporting is not: a variable occurring only in a trigger is
    /// still a live occurrence. MBQI's own grounding guard
    /// (`mbqi::sat_certify`, `mbqi::integration`) uses the same variant.
    ///
    /// Note that the result is a set of *names*: two distinct free
    /// variables sharing a name at different sorts collapse into one
    /// entry, which is inherent to the `FxHashSet<Spur>` return type this
    /// function has always had.
    ///
    /// [`TermManager::free_vars_including_patterns`]: nixie_core::ast::TermManager::free_vars_including_patterns
    pub fn free_vars(term: TermId, manager: &TermManager) -> FxHashSet<Spur> {
        manager
            .free_vars_including_patterns(term)
            .into_iter()
            .filter_map(|var| var_name(var, manager))
            .collect()
    }

    /// Substitute free variables in a term by name.
    ///
    /// Each free occurrence of a variable whose name is a key of `subst`
    /// is replaced by the mapped term. Delegates to
    /// [`TermManager::substitute`], which is keyed by `TermId`, so the
    /// name-keyed map is first resolved against the term's actual free
    /// variable occurrences (a name that only ever occurs *bound* is
    /// therefore correctly left alone, as is a name that does not occur at
    /// all).
    ///
    /// Inherited from the core routine, and absent from the local walk
    /// this replaced: it descends into `Forall`/`Exists`/`Let`/`Match`
    /// bodies, bindings, cases and trigger patterns; it is
    /// capture-avoiding (a bound variable whose name would capture a free
    /// variable of a replacement term is alpha-renamed first, which in
    /// Nixie is what makes substitution under a binder correct at all,
    /// since bound occurrences are ordinary hash-consed
    /// `TermKind::Var(name)` terms); it handles every `TermKind` variant
    /// explicitly; and it uses an explicit heap stack.
    ///
    /// [`TermManager::substitute`]: nixie_core::ast::TermManager::substitute
    pub fn substitute(
        term: TermId,
        subst: &FxHashMap<Spur, TermId>,
        manager: &mut TermManager,
    ) -> TermId {
        if subst.is_empty() {
            return term;
        }
        let by_id: FxHashMap<TermId, TermId> = manager
            .free_vars_including_patterns(term)
            .into_iter()
            .filter_map(|var| {
                let name = var_name(var, manager)?;
                subst.get(&name).map(|&replacement| (var, replacement))
            })
            .collect();
        if by_id.is_empty() {
            return term;
        }
        manager.substitute(term, &by_id)
    }

    /// Calculate the depth of a term.
    ///
    /// Delegates to [`TermManager::term_depth`]: leaves (`Var`, boolean
    /// and numeric literals, string literals, and a term absent from the
    /// manager) have depth `0`, and every other node is one more than the
    /// maximum depth of its children. Note this is one *less* than the
    /// local walk this replaced reported for the terms it handled at all,
    /// which counted nodes rather than nesting levels; the
    /// [`TermManager`] convention is the one every other depth consumer in
    /// the workspace uses.
    ///
    /// [`TermManager::term_depth`]: nixie_core::ast::TermManager::term_depth
    pub fn term_depth(term: TermId, manager: &TermManager) -> usize {
        manager.term_depth(term)
    }

    /// Calculate the size of a term (number of nodes).
    ///
    /// Delegates to [`TermManager::term_size`], which counts the size of
    /// the term as a *tree*: a subterm reached through two different
    /// parents (structural sharing under hash-consing) is counted once per
    /// path. The local walk this replaced counted each distinct `TermId`
    /// once instead, so a term with shared subterms now reports a larger
    /// size. This is the convention every other size consumer in the
    /// workspace uses, and it is the one that matches "number of nodes" as
    /// a measure of formula size.
    ///
    /// [`TermManager::term_size`]: nixie_core::ast::TermManager::term_size
    pub fn term_size(term: TermId, manager: &TermManager) -> usize {
        manager.term_size(term)
    }
}

#[cfg(test)]
mod tests;
