//! Theory-aware operations for Spacer.
//!
//! This module provides theory-specific enhancements for PDR/IC3,
//! including theory-aware generalization, interpolation, and model projection.
//!
//! Reference: Z3's `muz/spacer/spacer_context.cpp` theory integration

use crate::chc::PredId;
use nixie_core::{SortId, TermId, TermManager};
use smallvec::SmallVec;

/// Outcome of one reduction step of [`TheoryIntegration::project_variables`].
enum ProjectStep {
    /// The subformula is fully projected.
    Done(TermId),
    /// The subformula is a conjunction; project these arguments first.
    Conjuncts(Vec<TermId>),
    /// The subformula is a disjunction; project these arguments first.
    Disjuncts(Vec<TermId>),
}

/// Theory integration for Spacer
pub struct TheoryIntegration;

impl TheoryIntegration {
    /// Create a new theory integration
    pub fn new() -> Self {
        Self
    }

    /// Check if a term involves linear arithmetic
    pub fn is_linear_arithmetic(term: TermId, manager: &TermManager) -> bool {
        if let Some(t) = manager.get(term) {
            matches!(
                t.sort,
                sort if sort == manager.sorts.int_sort || sort == manager.sorts.real_sort
            )
        } else {
            false
        }
    }

    /// Check if a cube *literal* is an arithmetic comparison (`<`, `<=`,
    /// `>`, `>=`, or `=`) over int/real-sorted operands.
    ///
    /// [`Self::is_linear_arithmetic`] checks a term's *own* sort, which
    /// is the right question for a bare operand (e.g. a variable) but the
    /// wrong one for a cube literal: a comparison like `x < 10` is itself
    /// `Bool`-sorted, so `is_linear_arithmetic(x_lt_10, ..)` is always
    /// `false` regardless of `x`'s sort. `theory_generalize` used exactly
    /// that (wrong) check to decide which literals to run its
    /// arithmetic-specific rewriting on, which meant that code path was
    /// unreachable for every realistic cube (cube literals are
    /// comparisons, not bare operands).
    fn is_arithmetic_literal(term: TermId, manager: &TermManager) -> bool {
        use nixie_core::TermKind;

        match manager.get(term).map(|t| &t.kind) {
            Some(
                TermKind::Lt(a, _) | TermKind::Le(a, _) | TermKind::Gt(a, _) | TermKind::Ge(a, _),
            ) => Self::is_linear_arithmetic(*a, manager),
            Some(TermKind::Eq(a, b)) => {
                Self::is_linear_arithmetic(*a, manager) || Self::is_linear_arithmetic(*b, manager)
            }
            _ => false,
        }
    }

    /// Check if a term involves arrays
    pub fn is_array_term(term: TermId, manager: &TermManager) -> bool {
        use nixie_core::{SortKind, TermKind};

        if let Some(t) = manager.get(term) {
            // Check if the term is an array operation (Select or Store)
            match &t.kind {
                TermKind::Select(_, _) | TermKind::Store(_, _, _) => return true,
                _ => {}
            }

            // Check if the term's sort is an array sort
            if let Some(sort) = manager.sorts.get(t.sort)
                && matches!(sort.kind, SortKind::Array { .. })
            {
                return true;
            }
        }

        false
    }

    /// Check if a term involves bitvectors
    pub fn is_bitvector_term(term: TermId, manager: &TermManager) -> bool {
        use nixie_core::{SortKind, TermKind};

        if let Some(t) = manager.get(term) {
            // Check if the term is a bitvector operation
            match &t.kind {
                TermKind::BitVecConst { .. }
                | TermKind::BvNot(_)
                | TermKind::BvAnd(_, _)
                | TermKind::BvOr(_, _)
                | TermKind::BvXor(_, _)
                | TermKind::BvAdd(_, _)
                | TermKind::BvSub(_, _)
                | TermKind::BvMul(_, _)
                | TermKind::BvUdiv(_, _)
                | TermKind::BvSdiv(_, _)
                | TermKind::BvUrem(_, _)
                | TermKind::BvSrem(_, _)
                | TermKind::BvShl(_, _)
                | TermKind::BvLshr(_, _)
                | TermKind::BvAshr(_, _)
                | TermKind::BvConcat(_, _)
                | TermKind::BvExtract { .. } => return true,
                _ => {}
            }

            // Check if the term's sort is a bitvector sort
            if let Some(sort) = manager.sorts.get(t.sort)
                && matches!(sort.kind, SortKind::BitVec(_))
            {
                return true;
            }
        }

        false
    }

    /// Project a formula over specific variables (theory-aware).
    ///
    /// For LIA this keeps conjuncts that mention only `vars_to_keep` (or are
    /// ground); arrays and bitvectors get their own theory-specific handling.
    ///
    /// This used to be mutually recursive with `project_not` (since inlined), and
    /// *both* directions consumed native stack while simultaneously
    /// allocating new terms at every level, so a deep formula exhausted the
    /// stack and the term manager together. The traversal is an explicit
    /// work stack now.
    ///
    /// The negation handling is unchanged in meaning: `project_not` never
    /// did anything but reduce `¬arg` to another `project_variables` call
    /// (`¬¬p → p`, De Morgan) or terminate on an atom, so it is expressed
    /// here as a rewrite loop over `current` rather than a second function.
    /// The array/bitvector checks are re-run after each such rewrite, which
    /// is exactly what re-entering `project_variables` used to do.
    pub fn project_variables(
        formula: TermId,
        vars_to_keep: &[TermId],
        manager: &mut TermManager,
    ) -> TermId {
        /// One step of the explicit projection stack.
        enum Work {
            /// Project this subformula.
            Eval(TermId),
            /// Combine the top `n` results into a conjunction, dropping any
            /// that mentions a variable outside `vars_to_keep`.
            Conjoin(usize),
            /// Combine the top `n` results into a disjunction.
            Disjoin(usize),
        }

        let mut work: Vec<Work> = vec![Work::Eval(formula)];
        let mut values: Vec<TermId> = Vec::new();

        while let Some(item) = work.pop() {
            match item {
                Work::Eval(start) => match Self::project_step(start, vars_to_keep, manager) {
                    ProjectStep::Done(result) => values.push(result),
                    ProjectStep::Conjuncts(args) => {
                        work.push(Work::Conjoin(args.len()));
                        for arg in args.into_iter().rev() {
                            work.push(Work::Eval(arg));
                        }
                    }
                    ProjectStep::Disjuncts(args) => {
                        work.push(Work::Disjoin(args.len()));
                        for arg in args.into_iter().rev() {
                            work.push(Work::Eval(arg));
                        }
                    }
                },
                Work::Conjoin(count) => {
                    let projected = values.split_off(values.len().saturating_sub(count));
                    let kept: Vec<TermId> = projected
                        .into_iter()
                        .filter(|&proj| {
                            Self::uses_only_vars(proj, vars_to_keep, manager)
                                || Self::is_ground_constraint(proj, manager)
                        })
                        .collect();
                    let combined = match kept.as_slice() {
                        [] => manager.mk_true(),
                        [only] => *only,
                        _ => manager.mk_and(kept),
                    };
                    values.push(combined);
                }
                Work::Disjoin(count) => {
                    let projected = values.split_off(values.len().saturating_sub(count));
                    let combined = manager.mk_or(projected);
                    values.push(combined);
                }
            }
        }

        // Exactly one value is produced for the root formula.
        values.pop().unwrap_or(formula)
    }

    /// Reduce `formula` until it is either fully projected or exposed as a
    /// conjunction/disjunction whose arguments must be projected first.
    ///
    /// The loop performs the negation pushing that
    /// `project_not` used to perform by re-entering `project_variables`:
    /// `¬¬p` becomes `p`, `¬(a ∧ b)` becomes `¬a ∨ ¬b`, `¬(a ∨ b)` becomes
    /// `¬a ∧ ¬b`, and a negated atom is projected like any other atom.
    ///
    /// Negation must *not* be handled by projecting `arg` and negating the
    /// result: `project_variables` guarantees `phi ⇒ psi(phi)`, and negating
    /// both sides yields an UNDER-approximation of `¬arg`, breaking the
    /// over-approximation contract a caller building a frame invariant
    /// relies on.
    fn project_step(
        formula: TermId,
        vars_to_keep: &[TermId],
        manager: &mut TermManager,
    ) -> ProjectStep {
        use nixie_core::TermKind;

        let mut current = formula;
        loop {
            let Some(kind) = manager.get(current).map(|t| t.kind.clone()) else {
                return ProjectStep::Done(current);
            };

            if Self::is_array_term(current, manager) {
                return ProjectStep::Done(Self::project_array_term(current, vars_to_keep, manager));
            }
            if Self::is_bitvector_term(current, manager) {
                return ProjectStep::Done(Self::project_bitvector_term(
                    current,
                    vars_to_keep,
                    manager,
                ));
            }

            match kind {
                TermKind::And(args) => return ProjectStep::Conjuncts(args.to_vec()),
                TermKind::Or(args) => return ProjectStep::Disjuncts(args.to_vec()),
                TermKind::Not(arg) => match manager.get(arg).map(|t| t.kind.clone()) {
                    // ¬¬p = p
                    Some(TermKind::Not(inner)) => current = inner,
                    // ¬(a ∧ b ∧ …) = ¬a ∨ ¬b ∨ …
                    Some(TermKind::And(args)) => {
                        let negated: Vec<TermId> =
                            args.iter().map(|&a| manager.mk_not(a)).collect();
                        current = manager.mk_or(negated);
                    }
                    // ¬(a ∨ b ∨ …) = ¬a ∧ ¬b ∧ …
                    Some(TermKind::Or(args)) => {
                        let negated: Vec<TermId> =
                            args.iter().map(|&a| manager.mk_not(a)).collect();
                        current = manager.mk_and(negated);
                    }
                    // Atomic (or unknown) formula under negation.
                    _ => {
                        let whole = manager.mk_not(arg);
                        return ProjectStep::Done(Self::project_atom(whole, vars_to_keep, manager));
                    }
                },
                _ => return ProjectStep::Done(Self::project_atom(current, vars_to_keep, manager)),
            }
        }
    }

    /// Keep an atomic formula verbatim if it only mentions `vars_to_keep`
    /// (or is ground), otherwise replace it by `true` – always a sound
    /// over-approximation of anything.
    fn project_atom(atom: TermId, vars_to_keep: &[TermId], manager: &mut TermManager) -> TermId {
        if Self::uses_only_vars(atom, vars_to_keep, manager)
            || Self::is_ground_constraint(atom, manager)
        {
            atom
        } else {
            manager.mk_true()
        }
    }

    /// Check that every variable occurring in `term` is one of `vars`.
    ///
    /// Walked iteratively with a visited set (see [`crate::walk`]). The old
    /// recursive form had three problems: unbounded stack depth on nested
    /// input, exponential re-expansion of a shared DAG, and a `_ => false`
    /// arm that reported *any* term built from an operator it did not
    /// enumerate (`Ite`, `Implies`, `Apply`, `Select`/`Store`, bitvector and
    /// string operations, …) as "uses other variables" even when it
    /// mentioned none at all. That last one is safe in direction – it only
    /// over-projects – but it silently disabled projection for whole
    /// theories. Descending uniformly answers the question exactly.
    ///
    /// A dangling id still answers `false`: nothing is known about it, and
    /// "may use other variables" is the conservative reading.
    fn uses_only_vars(term: TermId, vars: &[TermId], manager: &TermManager) -> bool {
        use nixie_core::TermKind;

        !crate::walk::any_node(manager, term, |id, kind| match kind {
            Some(TermKind::Var(_)) => !vars.contains(&id),
            Some(_) => false,
            None => true,
        })
    }

    /// Check if a term is a ground constraint (no variables).
    ///
    /// Iterative walk with a visited set. As with [`Self::uses_only_vars`],
    /// the old recursive version's `_ => false` arm declared any term
    /// containing an operator outside its enumeration "not ground" even when
    /// it was variable-free; descending uniformly answers exactly. A
    /// dangling id answers `false` (unknown, so not provably ground).
    fn is_ground_constraint(term: TermId, manager: &TermManager) -> bool {
        use nixie_core::TermKind;

        !crate::walk::any_node(manager, term, |_, kind| match kind {
            Some(TermKind::Var(_)) | None => true,
            Some(_) => false,
        })
    }

    /// Project an array term over specific variables
    fn project_array_term(
        term: TermId,
        vars_to_keep: &[TermId],
        manager: &mut TermManager,
    ) -> TermId {
        use nixie_core::TermKind;

        let Some(t) = manager.get(term) else {
            return term;
        };

        match &t.kind {
            TermKind::Select(array, index) => {
                // Keep select if array or index are in vars_to_keep
                if vars_to_keep.contains(array) || vars_to_keep.contains(index) {
                    term
                } else {
                    manager.mk_true() // Project out
                }
            }
            TermKind::Store(array, index, value) => {
                // Keep store if any component is in vars_to_keep
                if vars_to_keep.contains(array)
                    || vars_to_keep.contains(index)
                    || vars_to_keep.contains(value)
                {
                    term
                } else {
                    *array // Return base array, projecting out the store
                }
            }
            _ => {
                // For other array-typed terms, use default projection
                if Self::uses_only_vars(term, vars_to_keep, manager) {
                    term
                } else {
                    manager.mk_true()
                }
            }
        }
    }

    /// Project a bitvector term over specific variables
    fn project_bitvector_term(
        term: TermId,
        vars_to_keep: &[TermId],
        manager: &mut TermManager,
    ) -> TermId {
        use nixie_core::TermKind;

        let Some(t) = manager.get(term) else {
            return term;
        };

        match &t.kind {
            // For bitvector operations, recursively project operands
            TermKind::BvAnd(a, b)
            | TermKind::BvOr(a, b)
            | TermKind::BvXor(a, b)
            | TermKind::BvAdd(a, b)
            | TermKind::BvSub(a, b)
            | TermKind::BvMul(a, b) => {
                let a_keep = vars_to_keep.contains(a) || Self::uses_vars(*a, vars_to_keep, manager);
                let b_keep = vars_to_keep.contains(b) || Self::uses_vars(*b, vars_to_keep, manager);

                if a_keep && b_keep {
                    term // Keep entire operation
                } else if a_keep {
                    *a // Project to just first operand
                } else if b_keep {
                    *b // Project to just second operand
                } else {
                    manager.mk_true() // Project out entirely
                }
            }
            TermKind::BvNot(arg) => {
                if vars_to_keep.contains(arg) || Self::uses_vars(*arg, vars_to_keep, manager) {
                    term
                } else {
                    manager.mk_true()
                }
            }
            TermKind::BvExtract { arg, .. } => {
                if vars_to_keep.contains(arg) || Self::uses_vars(*arg, vars_to_keep, manager) {
                    term
                } else {
                    manager.mk_true()
                }
            }
            _ => {
                // For other bitvector terms, use default projection
                if Self::uses_only_vars(term, vars_to_keep, manager) {
                    term
                } else {
                    manager.mk_true()
                }
            }
        }
    }

    /// Check if a term uses any of the specified variables.
    ///
    /// Iterative walk with a visited set. The old recursive form ended in
    /// `_ => false`, so an occurrence under any unenumerated operator was
    /// reported as absent; descending uniformly via
    /// [`nixie_core::ast::traversal::get_children`] answers exactly. A
    /// dangling id answers `false`, matching the old behaviour (there is no
    /// variable to find in a term that does not exist).
    fn uses_vars(term: TermId, vars: &[TermId], manager: &TermManager) -> bool {
        use nixie_core::TermKind;

        crate::walk::any_node(manager, term, |id, kind| {
            matches!(kind, Some(TermKind::Var(_))) && vars.contains(&id)
        })
    }

    /// Strengthen a lemma using theory-specific information
    pub fn theory_strengthen(
        lemma: TermId,
        _pred: PredId,
        manager: &mut TermManager,
    ) -> Option<TermId> {
        // Theory-specific lemma strengthening
        // For LIA: Add bounds, octagon constraints
        // For Arrays: Add array axioms, extensionality
        // For BV: Add bit-level constraints
        // For ADT: Add constructor constraints

        use nixie_core::TermKind;

        // Enhanced: try to add theory-specific constraints for linear arithmetic
        if Self::is_linear_arithmetic(lemma, manager) {
            // Extract term kind and operands first before mutable borrow
            let term_info = manager.get(lemma).map(|t| t.kind.clone());

            let kind = term_info?;

            // For linear arithmetic, we can add implied bounds
            match kind {
                TermKind::Eq(a, b) => {
                    // x = y implies x <= y AND x >= y
                    let le = manager.mk_le(a, b);
                    let ge = manager.mk_ge(a, b);
                    Some(manager.mk_and(vec![lemma, le, ge]))
                }
                TermKind::Lt(a, b) => {
                    // x < y implies x <= y
                    let le = manager.mk_le(a, b);
                    Some(manager.mk_and(vec![lemma, le]))
                }
                TermKind::Gt(a, b) => {
                    // x > y implies x >= y
                    let ge = manager.mk_ge(a, b);
                    Some(manager.mk_and(vec![lemma, ge]))
                }
                _ => None,
            }
        } else {
            None
        }
    }

    /// Extract theory-specific witnesses from a model
    pub fn extract_witness(term: TermId, sort: SortId, manager: &TermManager) -> Option<Witness> {
        // Extract concrete values for different theories
        // For LIA: Extract integer/real values
        // For Arrays: Extract array contents as map
        // For BV: Extract bitvector values
        // For ADT: Extract constructor applications

        use nixie_core::TermKind;

        let t = manager.get(term)?;

        // Enhanced: extract witnesses for basic theories
        if sort == manager.sorts.bool_sort {
            // Boolean witness
            match &t.kind {
                TermKind::True => Some(Witness::Bool(true)),
                TermKind::False => Some(Witness::Bool(false)),
                _ => None,
            }
        } else {
            // For integer/real/other theories, would need additional dependencies
            // or model extraction from solver
            // Placeholder: return None for now
            let _ = term; // Suppress warning
            None
        }
    }

    /// Generalize a cube using theory-specific techniques
    pub fn theory_generalize(cube: &[TermId], manager: &mut TermManager) -> SmallVec<[TermId; 8]> {
        // Theory-aware generalization
        // For LIA: Widen bounds, drop disjuncts, merge intervals
        // For Arrays: Generalize array properties
        // For BV: Generalize bit patterns
        // For ADT: Generalize constructor patterns

        use nixie_core::TermKind;

        let mut generalized = SmallVec::new();

        // First pass: collect constraints and categorize them
        let mut arithmetic_constraints = Vec::new();
        let mut other_constraints = Vec::new();

        for &lit in cube {
            if Self::is_arithmetic_literal(lit, manager) {
                arithmetic_constraints.push(lit);
            } else {
                other_constraints.push(lit);
            }
        }

        // Enhanced arithmetic generalization
        for &lit in &arithmetic_constraints {
            let Some(kind) = manager.get(lit).map(|t| t.kind.clone()) else {
                generalized.push(lit);
                continue;
            };

            match kind {
                // For strict inequalities over integers, convert to the
                // exactly-equivalent non-strict form: `x < b` <=> `x <=
                // b-1` (and dually for `>`). This is *only* exact for
                // integers -- reals are dense, so `x < b` has no
                // non-strict equivalent there at all. The previous code
                // rewrote `x < b` to the *weaker* `x <= b` (dropping the
                // `-1`/`+1` entirely, contradicting its own comment) for
                // every sort including Real, which for Real additionally
                // fabricates a claimed-equivalent constraint that isn't
                // even approximately the same set (`x <= b` admits
                // `x = b`, which `x < b` explicitly excludes).
                TermKind::Lt(a, b) if Self::is_int_sorted(a, manager) => {
                    let one = manager.mk_int(1);
                    let b_minus_one = manager.mk_sub(b, one);
                    let le = manager.mk_le(a, b_minus_one);
                    generalized.push(le);
                }
                TermKind::Gt(a, b) if Self::is_int_sorted(a, manager) => {
                    let one = manager.mk_int(1);
                    let b_plus_one = manager.mk_add([b, one]);
                    let ge = manager.mk_ge(a, b_plus_one);
                    generalized.push(ge);
                }
                // Non-integer strict inequalities (e.g. Real): no exact
                // non-strict equivalent exists, so keep the literal as-is
                // rather than fabricate an incorrect one.
                TermKind::Lt(_, _) | TermKind::Gt(_, _) => {
                    generalized.push(lit);
                }
                // For equalities, try to weaken to interval constraints
                TermKind::Eq(a, b) if Self::can_weaken_equality(a, b, manager) => {
                    // x = c can be weakened to x >= c AND x <= c
                    // but we keep just the equality for precision
                    // A more aggressive generalization could drop the equality
                    generalized.push(lit);
                }
                // Keep bounds as-is (they're already general)
                TermKind::Le(_, _) | TermKind::Ge(_, _) => {
                    generalized.push(lit);
                }
                // For other arithmetic constraints
                _ => {
                    generalized.push(lit);
                }
            }
        }

        // Add non-arithmetic constraints unchanged
        generalized.extend(other_constraints);

        // Additional optimization: merge overlapping bounds
        Self::merge_arithmetic_bounds(&mut generalized, manager);

        generalized
    }

    /// Check if an equality can be safely weakened
    fn can_weaken_equality(a: TermId, b: TermId, manager: &TermManager) -> bool {
        use nixie_core::TermKind;

        // Can weaken x = c where c is a constant
        let a_is_const = matches!(
            manager.get(a).map(|t| &t.kind),
            Some(TermKind::IntConst(_) | TermKind::RealConst(_))
        );
        let b_is_const = matches!(
            manager.get(b).map(|t| &t.kind),
            Some(TermKind::IntConst(_) | TermKind::RealConst(_))
        );

        a_is_const || b_is_const
    }

    /// Check whether `term` has `Int` sort -- the only sort for which a
    /// strict inequality has an exact non-strict equivalent.
    fn is_int_sorted(term: TermId, manager: &TermManager) -> bool {
        manager
            .get(term)
            .is_some_and(|t| t.sort == manager.sorts.int_sort)
    }

    /// Merge overlapping arithmetic bounds
    /// For example: x <= 5 AND x <= 10 becomes just x <= 5
    fn merge_arithmetic_bounds(
        constraints: &mut SmallVec<[TermId; 8]>,
        _manager: &mut TermManager,
    ) {
        // Advanced optimization: detect and merge redundant bounds
        // For now, this is a placeholder for future optimization
        // Full implementation would:
        // 1. Group constraints by variable
        // 2. Identify redundant bounds (x <= 5 subsumes x <= 10)
        // 3. Remove subsumed constraints

        // Placeholder: no merging yet, just return as-is
        // This prevents unnecessary code churn while keeping the structure
        let _ = constraints;
    }

    /// Check if a term is integer zero
    fn is_int_zero(term: TermId, manager: &TermManager) -> bool {
        use nixie_core::TermKind;

        manager
            .get(term)
            .is_some_and(|t| matches!(&t.kind, TermKind::IntConst(n) if n.to_string() == "0"))
    }

    /// Check if a term is integer one
    fn is_int_one(term: TermId, manager: &TermManager) -> bool {
        use nixie_core::TermKind;

        manager
            .get(term)
            .is_some_and(|t| matches!(&t.kind, TermKind::IntConst(n) if n.to_string() == "1"))
    }

    /// Simplify arithmetic expressions using theory-specific rules
    pub fn arithmetic_simplify(expr: TermId, manager: &mut TermManager) -> TermId {
        use nixie_core::TermKind;

        let Some(term) = manager.get(expr) else {
            return expr;
        };

        match term.kind.clone() {
            // Simplify x + 0 to x
            TermKind::Add(args) => {
                let simplified_args: Vec<TermId> = args
                    .iter()
                    .filter(|&&arg| !Self::is_int_zero(arg, manager))
                    .copied()
                    .collect();

                if simplified_args.is_empty() {
                    manager.mk_int(0)
                } else if simplified_args.len() == 1 {
                    simplified_args[0]
                } else if simplified_args.len() < args.len() {
                    manager.mk_add(simplified_args)
                } else {
                    expr
                }
            }
            // Simplify x * 1 to x
            TermKind::Mul(args) => {
                let has_zero = args.iter().any(|&arg| Self::is_int_zero(arg, manager));

                if has_zero {
                    return manager.mk_int(0);
                }

                let simplified_args: Vec<TermId> = args
                    .iter()
                    .filter(|&&arg| !Self::is_int_one(arg, manager))
                    .copied()
                    .collect();

                if simplified_args.is_empty() {
                    manager.mk_int(1)
                } else if simplified_args.len() == 1 {
                    simplified_args[0]
                } else if simplified_args.len() < args.len() {
                    manager.mk_mul(simplified_args)
                } else {
                    expr
                }
            }
            // x - 0 = x
            TermKind::Sub(a, b) => {
                if Self::is_int_zero(b, manager) {
                    a
                } else {
                    expr
                }
            }
            _ => expr,
        }
    }
}

impl Default for TheoryIntegration {
    fn default() -> Self {
        Self::new()
    }
}

/// A concrete witness value from the model
#[derive(Debug, Clone)]
pub enum Witness {
    /// Integer value
    Int(i64),
    /// Real value (as rational)
    Real(i64, u64), // numerator, denominator
    /// Boolean value
    Bool(bool),
    /// Array value (map from indices to elements)
    Array(SmallVec<[(Box<Witness>, Box<Witness>); 4]>, Box<Witness>), // entries + default
    /// Bitvector value
    BitVector(u64, u32), // value, width
    /// Constructor application
    Constructor(String, SmallVec<[Box<Witness>; 4]>), // name, arguments
}

#[cfg(test)]
mod tests;
