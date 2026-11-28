//! Formula simplification and preprocessing
//!
//! This module provides simplification passes that run before the main solver
//! to reduce problem size and improve solving performance.

// Allow these clippy lints for simplification code patterns
#![allow(
    clippy::map_entry,
    reason = "contains_key + insert pattern used for clarity"
)]
#![allow(
    clippy::only_used_in_recursion,
    reason = "recursive simplification intentional"
)]
#![allow(clippy::for_kv_map, reason = "iterating map keys with values pattern")]

use crate::prelude::*;
use nixie_core::ast::{TermId, TermKind, TermManager};

/// Simplification statistics
#[derive(Debug, Clone, Default)]
pub struct SimplifyStats {
    /// Number of constant propagations performed
    pub const_propagations: usize,
    /// Number of terms eliminated
    pub terms_eliminated: usize,
    /// Number of trivial equations detected
    pub trivial_equalities: usize,
    /// Number of contradictions found
    pub contradictions_found: usize,
    /// Number of nested operations flattened
    pub operations_flattened: usize,
    /// Number of duplicate literals eliminated
    pub duplicates_eliminated: usize,
    /// Number of tautologies detected
    pub tautologies_detected: usize,
}

/// Context-aware formula simplifier
///
/// Performs simplification passes including:
/// - Constant propagation
/// - Boolean simplification
/// - Trivial equality elimination
/// - Contradiction detection
#[derive(Debug)]
pub struct Simplifier {
    /// Cache of simplified terms
    cache: FxHashMap<TermId, TermId>,
    /// Statistics
    stats: SimplifyStats,
}

impl Simplifier {
    /// Create a new simplifier
    #[must_use]
    pub fn new() -> Self {
        Self {
            cache: FxHashMap::default(),
            stats: SimplifyStats::default(),
        }
    }

    /// Simplify a term
    ///
    /// Returns a simplified version of the term, or the original if no simplification applies
    ///
    /// # Traversal
    ///
    /// The walk is an explicit heap stack, not recursion: nesting depth is
    /// caller-controlled (an assertion is whatever the SMT-LIB input built),
    /// and the return type is a bare `TermId` with no error channel, so a
    /// depth cap could only ever return a *differently simplified* term --
    /// silently wrong output rather than a reported failure.
    ///
    /// A node is only handed to [`Self::simplify_impl`] once every term that
    /// rule application will look up is already in `self.cache`, so
    /// `simplify_impl` performs one node's worth of rewriting and never
    /// descends. See [`Self::push_missing_dependencies`] for what "every term
    /// it will look up" means -- notably it includes the arguments of a
    /// conjunct that itself simplified to a conjunction, which the flattening
    /// rules simplify in turn.
    ///
    /// One deliberate difference from the previous recursive version: a
    /// subterm that a short-circuiting rule would have skipped (the `y` in
    /// `(and false y)`) is now simplified anyway, so the diagnostic counters
    /// in [`SimplifyStats`] can be higher than before. The *terms* produced
    /// are unchanged -- caching a correct simplification of an unused subterm
    /// cannot change any other node's result.
    pub fn simplify(&mut self, term: TermId, manager: &mut TermManager) -> TermId {
        // Check cache first
        if let Some(&simplified) = self.cache.get(&term) {
            return simplified;
        }

        let mut stack: Vec<TermId> = vec![term];
        while let Some(&top) = stack.last() {
            if self.cache.contains_key(&top) {
                stack.pop();
                continue;
            }

            if self.push_missing_dependencies(&mut stack, top, manager) > 0 {
                // Revisit `top` once its dependencies are cached.
                continue;
            }

            let result = self.simplify_impl(top, manager);
            self.cache.insert(top, result);
            stack.pop();
        }

        self.cache.get(&term).copied().unwrap_or(term)
    }

    /// Push every term [`Self::simplify_impl`] will need for `term` that is
    /// not simplified yet, returning how many were pushed.
    ///
    /// Two rounds are possible. The first pushes the direct children the rule
    /// set looks at. Once those are cached, a conjunction (disjunction) whose
    /// argument simplified to a conjunction (disjunction) additionally needs
    /// that nested argument list, because the flattening rule simplifies those
    /// nested arguments too; they are pushed on the second visit. Both rounds
    /// only ever push terms that are proper subterms of an already-simplified
    /// term, so the walk cannot cycle.
    fn push_missing_dependencies(
        &self,
        stack: &mut Vec<TermId>,
        term: TermId,
        manager: &TermManager,
    ) -> usize {
        let Some(t) = manager.get(term) else {
            return 0;
        };

        /// Push `child` unless it is already simplified; count the push.
        fn push_if_missing(
            cache: &FxHashMap<TermId, TermId>,
            stack: &mut Vec<TermId>,
            child: TermId,
            pushed: &mut usize,
        ) {
            if !cache.contains_key(&child) {
                stack.push(child);
                *pushed += 1;
            }
        }

        let cache = &self.cache;
        let mut pushed = 0;

        match &t.kind {
            TermKind::Not(arg) => push_if_missing(cache, stack, *arg, &mut pushed),
            TermKind::Implies(lhs, rhs) | TermKind::Eq(lhs, rhs) => {
                push_if_missing(cache, stack, *rhs, &mut pushed);
                push_if_missing(cache, stack, *lhs, &mut pushed);
            }
            TermKind::Ite(cond, then_br, else_br) => {
                push_if_missing(cache, stack, *else_br, &mut pushed);
                push_if_missing(cache, stack, *then_br, &mut pushed);
                push_if_missing(cache, stack, *cond, &mut pushed);
            }
            TermKind::And(args) | TermKind::Or(args) => {
                for &arg in args.iter().rev() {
                    push_if_missing(cache, stack, arg, &mut pushed);
                }
                if pushed > 0 {
                    // The nested arguments below depend on these results.
                    return pushed;
                }

                let flattens_and = matches!(t.kind, TermKind::And(_));
                for &arg in args.iter().rev() {
                    let Some(&simplified) = cache.get(&arg) else {
                        continue;
                    };
                    let Some(simplified_term) = manager.get(simplified) else {
                        continue;
                    };
                    let nested = match (&simplified_term.kind, flattens_and) {
                        (TermKind::And(nested), true) | (TermKind::Or(nested), false) => nested,
                        _ => continue,
                    };
                    for &nested_arg in nested.iter().rev() {
                        push_if_missing(cache, stack, nested_arg, &mut pushed);
                    }
                }
            }
            // Every other kind is returned unchanged by `simplify_impl`.
            _ => {}
        }

        pushed
    }

    /// Apply the rewrite rules for a single node.
    ///
    /// Every `self.simplify(..)` call below is a cache hit by construction:
    /// [`Self::simplify`] only calls this once the node's dependencies are
    /// simplified. (If one were somehow missing, the call would start its own
    /// -- still iterative -- solve rather than misbehave.)
    fn simplify_impl(&mut self, term: TermId, manager: &mut TermManager) -> TermId {
        let Some(t) = manager.get(term).cloned() else {
            return term;
        };

        match &t.kind {
            // Boolean simplifications
            TermKind::True | TermKind::False => term,

            TermKind::Not(arg) => {
                let arg_simplified = self.simplify(*arg, manager);

                // not(true) => false
                if let Some(arg_term) = manager.get(arg_simplified) {
                    if matches!(arg_term.kind, TermKind::True) {
                        self.stats.const_propagations += 1;
                        return manager.mk_false();
                    }
                    // not(false) => true
                    if matches!(arg_term.kind, TermKind::False) {
                        self.stats.const_propagations += 1;
                        return manager.mk_true();
                    }
                    // not(not(x)) => x
                    if let TermKind::Not(inner) = arg_term.kind {
                        self.stats.terms_eliminated += 1;
                        return inner;
                    }
                }

                if arg_simplified == *arg {
                    term
                } else {
                    manager.mk_not(arg_simplified)
                }
            }

            TermKind::And(args) => {
                let mut simplified_args = Vec::new();
                let mut seen = FxHashMap::default();

                for &arg in args.iter() {
                    let simplified = self.simplify(arg, manager);

                    // and(..., false, ...) => false
                    if let Some(arg_term) = manager.get(simplified) {
                        if matches!(arg_term.kind, TermKind::False) {
                            self.stats.const_propagations += 1;
                            return manager.mk_false();
                        }
                        // Skip true literals
                        if matches!(arg_term.kind, TermKind::True) {
                            self.stats.terms_eliminated += 1;
                            continue;
                        }

                        // Flatten nested ANDs: and(and(a, b), c) => and(a, b, c)
                        if let TermKind::And(nested_args) = &arg_term.kind {
                            self.stats.operations_flattened += 1;
                            let nested_args_cloned = nested_args.clone();
                            for &nested_arg in &nested_args_cloned {
                                let nested_simplified = self.simplify(nested_arg, manager);
                                if !seen.contains_key(&nested_simplified) {
                                    seen.insert(nested_simplified, ());
                                    simplified_args.push(nested_simplified);
                                } else {
                                    self.stats.duplicates_eliminated += 1;
                                }
                            }
                            continue;
                        }
                    }

                    // Check for contradictions: and(x, not(x)) => false.
                    // Membership is checked through `seen`, which mirrors
                    // `simplified_args` exactly (both are updated together
                    // below and in the nested-flatten branch) – a linear
                    // `Vec::contains` here made wide `and` nodes quadratic
                    // (a single 250 kB `tacas07/BBB-32` assert spent >25 s
                    // in these scans before the check went to the hash set).
                    if let Some(arg_term) = manager.get(simplified)
                        && let TermKind::Not(inner) = arg_term.kind
                        && seen.contains_key(&inner)
                    {
                        self.stats.contradictions_found += 1;
                        return manager.mk_false();
                    }
                    // Check if we already have not(arg) in the list.
                    let neg = manager.mk_not(simplified);
                    if seen.contains_key(&neg) {
                        self.stats.contradictions_found += 1;
                        return manager.mk_false();
                    }

                    // Eliminate duplicates
                    if !seen.contains_key(&simplified) {
                        seen.insert(simplified, ());
                        simplified_args.push(simplified);
                    } else {
                        self.stats.duplicates_eliminated += 1;
                    }
                }

                match simplified_args.len() {
                    0 => {
                        self.stats.const_propagations += 1;
                        manager.mk_true()
                    }
                    1 => {
                        self.stats.terms_eliminated += 1;
                        simplified_args[0]
                    }
                    _ => manager.mk_and(simplified_args),
                }
            }

            TermKind::Or(args) => {
                let mut simplified_args = Vec::new();
                let mut seen = FxHashMap::default();

                for &arg in args.iter() {
                    let simplified = self.simplify(arg, manager);

                    // or(..., true, ...) => true
                    if let Some(arg_term) = manager.get(simplified) {
                        if matches!(arg_term.kind, TermKind::True) {
                            self.stats.const_propagations += 1;
                            return manager.mk_true();
                        }
                        // Skip false literals
                        if matches!(arg_term.kind, TermKind::False) {
                            self.stats.terms_eliminated += 1;
                            continue;
                        }

                        // Flatten nested ORs: or(or(a, b), c) => or(a, b, c)
                        if let TermKind::Or(nested_args) = &arg_term.kind {
                            self.stats.operations_flattened += 1;
                            let nested_args_cloned = nested_args.clone();
                            for &nested_arg in &nested_args_cloned {
                                let nested_simplified = self.simplify(nested_arg, manager);
                                if !seen.contains_key(&nested_simplified) {
                                    seen.insert(nested_simplified, ());
                                    simplified_args.push(nested_simplified);
                                } else {
                                    self.stats.duplicates_eliminated += 1;
                                }
                            }
                            continue;
                        }
                    }

                    // Check for tautologies: or(x, not(x)) => true
                    // (`seen` mirrors `simplified_args`; see the And arm's
                    // note on why membership must not scan the Vec).
                    if let Some(arg_term) = manager.get(simplified)
                        && let TermKind::Not(inner) = arg_term.kind
                        && seen.contains_key(&inner)
                    {
                        self.stats.tautologies_detected += 1;
                        return manager.mk_true();
                    }
                    // Check if we already have not(arg) in the list.
                    let neg = manager.mk_not(simplified);
                    if seen.contains_key(&neg) {
                        self.stats.tautologies_detected += 1;
                        return manager.mk_true();
                    }

                    // Eliminate duplicates
                    if !seen.contains_key(&simplified) {
                        seen.insert(simplified, ());
                        simplified_args.push(simplified);
                    } else {
                        self.stats.duplicates_eliminated += 1;
                    }
                }

                match simplified_args.len() {
                    0 => {
                        self.stats.const_propagations += 1;
                        manager.mk_false()
                    }
                    1 => {
                        self.stats.terms_eliminated += 1;
                        simplified_args[0]
                    }
                    _ => manager.mk_or(simplified_args),
                }
            }

            TermKind::Implies(lhs, rhs) => {
                let lhs_simplified = self.simplify(*lhs, manager);
                let rhs_simplified = self.simplify(*rhs, manager);

                // false => x  =  true
                if let Some(lhs_term) = manager.get(lhs_simplified)
                    && matches!(lhs_term.kind, TermKind::False)
                {
                    self.stats.const_propagations += 1;
                    return manager.mk_true();
                }

                // true => x  =  x
                if let Some(lhs_term) = manager.get(lhs_simplified)
                    && matches!(lhs_term.kind, TermKind::True)
                {
                    self.stats.terms_eliminated += 1;
                    return rhs_simplified;
                }

                // x => true  =  true
                if let Some(rhs_term) = manager.get(rhs_simplified)
                    && matches!(rhs_term.kind, TermKind::True)
                {
                    self.stats.const_propagations += 1;
                    return manager.mk_true();
                }

                // x => false  =  not(x)
                if let Some(rhs_term) = manager.get(rhs_simplified)
                    && matches!(rhs_term.kind, TermKind::False)
                {
                    self.stats.terms_eliminated += 1;
                    return manager.mk_not(lhs_simplified);
                }

                if lhs_simplified == *lhs && rhs_simplified == *rhs {
                    term
                } else {
                    manager.mk_implies(lhs_simplified, rhs_simplified)
                }
            }

            TermKind::Ite(cond, then_br, else_br) => {
                let cond_simplified = self.simplify(*cond, manager);
                let then_simplified = self.simplify(*then_br, manager);
                let else_simplified = self.simplify(*else_br, manager);

                // ite(true, x, y) => x
                if let Some(cond_term) = manager.get(cond_simplified)
                    && matches!(cond_term.kind, TermKind::True)
                {
                    self.stats.const_propagations += 1;
                    return then_simplified;
                }

                // ite(false, x, y) => y
                if let Some(cond_term) = manager.get(cond_simplified)
                    && matches!(cond_term.kind, TermKind::False)
                {
                    self.stats.const_propagations += 1;
                    return else_simplified;
                }

                // ite(c, x, x) => x
                if then_simplified == else_simplified {
                    self.stats.terms_eliminated += 1;
                    return then_simplified;
                }

                if cond_simplified == *cond
                    && then_simplified == *then_br
                    && else_simplified == *else_br
                {
                    term
                } else {
                    manager.mk_ite(cond_simplified, then_simplified, else_simplified)
                }
            }

            TermKind::Eq(lhs, rhs) => {
                let lhs_simplified = self.simplify(*lhs, manager);
                let rhs_simplified = self.simplify(*rhs, manager);

                // x = x  =>  true
                if lhs_simplified == rhs_simplified {
                    self.stats.trivial_equalities += 1;
                    return manager.mk_true();
                }

                // Check for constant simplifications
                if let (Some(lhs_term), Some(rhs_term)) =
                    (manager.get(lhs_simplified), manager.get(rhs_simplified))
                {
                    // Handle datatype constructor equalities:
                    // C1(args) = C2(args') => false (different constructors)
                    // C(args) = C(args') => args = args' (same constructor)
                    if let (
                        TermKind::DtConstructor {
                            constructor: lhs_con,
                            args: lhs_args,
                        },
                        TermKind::DtConstructor {
                            constructor: rhs_con,
                            args: rhs_args,
                        },
                    ) = (&lhs_term.kind, &rhs_term.kind)
                    {
                        if lhs_con != rhs_con {
                            // Different constructors cannot be equal
                            self.stats.contradictions_found += 1;
                            return manager.mk_false();
                        } else if lhs_args.is_empty() && rhs_args.is_empty() {
                            // Same nullary constructor
                            self.stats.trivial_equalities += 1;
                            return manager.mk_true();
                        } else if lhs_args.len() == rhs_args.len() {
                            // Same constructor: decompose to field equalities
                            self.stats.terms_eliminated += 1;
                            let lhs_args = lhs_args.clone();
                            let rhs_args = rhs_args.clone();
                            let equalities: Vec<_> = lhs_args
                                .iter()
                                .zip(rhs_args.iter())
                                .map(|(&a, &b)| manager.mk_eq(a, b))
                                .collect();
                            return manager.mk_and(equalities);
                        }
                    }

                    // Handle boolean equalities with constants:
                    // x = true  => x
                    // x = false => NOT x
                    // true = x  => x
                    // false = x => NOT x
                    if lhs_term.sort == manager.sorts.bool_sort {
                        match (&lhs_term.kind, &rhs_term.kind) {
                            // Contradictory constants
                            (TermKind::True, TermKind::False)
                            | (TermKind::False, TermKind::True) => {
                                self.stats.contradictions_found += 1;
                                return manager.mk_false();
                            }
                            // Same constants
                            (TermKind::True, TermKind::True)
                            | (TermKind::False, TermKind::False) => {
                                self.stats.trivial_equalities += 1;
                                return manager.mk_true();
                            }
                            // x = true => x
                            (_, TermKind::True) => {
                                self.stats.terms_eliminated += 1;
                                return lhs_simplified;
                            }
                            // x = false => NOT x
                            (_, TermKind::False) => {
                                self.stats.terms_eliminated += 1;
                                return manager.mk_not(lhs_simplified);
                            }
                            // true = x => x
                            (TermKind::True, _) => {
                                self.stats.terms_eliminated += 1;
                                return rhs_simplified;
                            }
                            // false = x => NOT x
                            (TermKind::False, _) => {
                                self.stats.terms_eliminated += 1;
                                return manager.mk_not(rhs_simplified);
                            }
                            _ => {}
                        }
                    }
                }

                if lhs_simplified == *lhs && rhs_simplified == *rhs {
                    term
                } else {
                    manager.mk_eq(lhs_simplified, rhs_simplified)
                }
            }

            // For other term kinds, just return the original
            _ => term,
        }
    }
}

impl Default for Simplifier {
    fn default() -> Self {
        Self::new()
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_simplify_not() {
        let mut manager = TermManager::new();
        let mut simplifier = Simplifier::new();

        // not(true) => false
        let t = manager.mk_true();
        let not_t = manager.mk_not(t);
        let result = simplifier.simplify(not_t, &mut manager);
        assert!(matches!(
            manager.get(result).expect("key should exist in map").kind,
            TermKind::False
        ));

        // not(false) => true
        let f = manager.mk_false();
        let not_f = manager.mk_not(f);
        let result = simplifier.simplify(not_f, &mut manager);
        assert!(matches!(
            manager.get(result).expect("key should exist in map").kind,
            TermKind::True
        ));
    }

    #[test]
    fn test_simplify_and() {
        let mut manager = TermManager::new();
        let mut simplifier = Simplifier::new();

        let x = manager.mk_var("x", manager.sorts.bool_sort);
        let t = manager.mk_true();
        let f = manager.mk_false();

        // and(x, true) => x
        let and_x_true = manager.mk_and([x, t]);
        let result = simplifier.simplify(and_x_true, &mut manager);
        assert_eq!(result, x);

        // and(x, false) => false
        let and_x_false = manager.mk_and([x, f]);
        let result = simplifier.simplify(and_x_false, &mut manager);
        assert!(matches!(
            manager.get(result).expect("key should exist in map").kind,
            TermKind::False
        ));
    }

    #[test]
    fn test_simplify_or() {
        let mut manager = TermManager::new();
        let mut simplifier = Simplifier::new();

        let x = manager.mk_var("x", manager.sorts.bool_sort);
        let t = manager.mk_true();
        let f = manager.mk_false();

        // or(x, false) => x
        let or_x_false = manager.mk_or([x, f]);
        let result = simplifier.simplify(or_x_false, &mut manager);
        assert_eq!(result, x);

        // or(x, true) => true
        let or_x_true = manager.mk_or([x, t]);
        let result = simplifier.simplify(or_x_true, &mut manager);
        assert!(matches!(
            manager.get(result).expect("key should exist in map").kind,
            TermKind::True
        ));
    }

    #[test]
    fn test_simplify_implies() {
        let mut manager = TermManager::new();
        let mut simplifier = Simplifier::new();

        let x = manager.mk_var("x", manager.sorts.bool_sort);
        let t = manager.mk_true();
        let f = manager.mk_false();

        // false => x  =  true
        let imp = manager.mk_implies(f, x);
        let result = simplifier.simplify(imp, &mut manager);
        assert!(matches!(
            manager.get(result).expect("key should exist in map").kind,
            TermKind::True
        ));

        // true => x  =  x
        let imp = manager.mk_implies(t, x);
        let result = simplifier.simplify(imp, &mut manager);
        assert_eq!(result, x);
    }

    #[test]
    fn test_simplify_ite() {
        let mut manager = TermManager::new();
        let mut simplifier = Simplifier::new();

        let x = manager.mk_var("x", manager.sorts.bool_sort);
        let y = manager.mk_var("y", manager.sorts.bool_sort);
        let t = manager.mk_true();
        let f = manager.mk_false();

        // ite(true, x, y) => x
        let ite = manager.mk_ite(t, x, y);
        let result = simplifier.simplify(ite, &mut manager);
        assert_eq!(result, x);

        // ite(false, x, y) => y
        let ite = manager.mk_ite(f, x, y);
        let result = simplifier.simplify(ite, &mut manager);
        assert_eq!(result, y);

        // ite(cond, x, x) => x
        let ite = manager.mk_ite(x, y, y);
        let result = simplifier.simplify(ite, &mut manager);
        assert_eq!(result, y);
    }

    #[test]
    fn test_simplify_eq() {
        let mut manager = TermManager::new();
        let mut simplifier = Simplifier::new();

        let x = manager.mk_var("x", manager.sorts.bool_sort);
        let t = manager.mk_true();
        let f = manager.mk_false();

        // x = x  =>  true
        let eq = manager.mk_eq(x, x);
        let result = simplifier.simplify(eq, &mut manager);
        assert!(matches!(
            manager.get(result).expect("key should exist in map").kind,
            TermKind::True
        ));

        // true = false  =>  false
        let eq = manager.mk_eq(t, f);
        let result = simplifier.simplify(eq, &mut manager);
        assert!(matches!(
            manager.get(result).expect("key should exist in map").kind,
            TermKind::False
        ));
    }

    /// Semantic pin: a `not(not(x))` chain of even length simplifies back to
    /// the variable, of odd length to its negation.
    #[test]
    fn simplify_double_negation_pins() {
        let mut manager = TermManager::new();
        let mut simplifier = Simplifier::new();

        let p = manager.mk_var("p", manager.sorts.bool_sort);
        let not_p = manager.mk_not(p);

        let mut even = p;
        for _ in 0..8 {
            even = manager.mk_not(even);
        }
        assert_eq!(simplifier.simplify(even, &mut manager), p);

        let mut odd = p;
        for _ in 0..9 {
            odd = manager.mk_not(odd);
        }
        assert_eq!(simplifier.simplify(odd, &mut manager), not_p);
    }

    /// Semantic pin: contradiction detection still short-circuits a large
    /// conjunction, and flattening still merges nested conjunctions.
    #[test]
    fn simplify_conjunction_pins() {
        let mut manager = TermManager::new();
        let mut simplifier = Simplifier::new();

        let p = manager.mk_var("p", manager.sorts.bool_sort);
        let q = manager.mk_var("q", manager.sorts.bool_sort);
        let not_p = manager.mk_not(p);

        let contradiction = manager.mk_and([p, q, not_p]);
        let simplified = simplifier.simplify(contradiction, &mut manager);
        assert!(matches!(
            manager
                .get(simplified)
                .expect("simplified term exists")
                .kind,
            TermKind::False
        ));

        let inner = manager.mk_and([p, q]);
        let outer = manager.mk_and([inner, q]);
        let flattened = simplifier.simplify(outer, &mut manager);
        let expected = manager.mk_and([p, q]);
        assert_eq!(flattened, expected);
    }
}
