//! Datatype theory constraint checking

use crate::prelude::*;
use nixie_core::ast::{TermId, TermKind, TermManager};

use super::Solver;

impl Solver {
    pub(super) fn check_dt_constraints(&self, manager: &TermManager) -> bool {
        // Collect positive constructor tester constraints: ((_ is Constructor) x)
        let mut constructor_testers: FxHashMap<TermId, Vec<String>> = FxHashMap::default();
        // Collect negative constructor tester constraints: (not ((_ is Constructor) x))
        let mut negative_testers: FxHashMap<TermId, Vec<String>> = FxHashMap::default();
        // Collect constructor equalities: x = Constructor(...)
        let mut constructor_equalities: FxHashMap<TermId, Vec<String>> = FxHashMap::default();
        // Collect DT variable equalities: x = y where both are DT variables
        let mut dt_var_equalities: Vec<(TermId, TermId)> = Vec::new();

        self.collect_dt_constraints_v2(
            manager,
            &mut constructor_testers,
            &mut negative_testers,
            &mut constructor_equalities,
            &mut dt_var_equalities,
        );

        // Check: If a variable has multiple different constructor testers, it's UNSAT
        for testers in constructor_testers.values() {
            if testers.len() > 1 {
                // Multiple different constructors asserted for the same variable
                // Check if they're actually different
                let first = &testers[0];
                for tester in testers.iter().skip(1) {
                    if tester != first {
                        return true; // Conflict: x is Constructor1 AND x is Constructor2
                    }
                }
            }
        }

        // Check: If a variable has a positive and negative tester for the same constructor
        for (var, pos_testers) in &constructor_testers {
            if let Some(neg_testers) = negative_testers.get(var) {
                for pos in pos_testers {
                    for neg in neg_testers {
                        if pos == neg {
                            return true; // Conflict: (is Cons x) AND (not (is Cons x))
                        }
                    }
                }
            }
        }

        // Check: If a variable has different constructor equalities, it's UNSAT
        for constructors in constructor_equalities.values() {
            if constructors.len() > 1 {
                let first = &constructors[0];
                for cons in constructors.iter().skip(1) {
                    if cons != first {
                        return true; // Conflict: x = Constructor1 AND x = Constructor2
                    }
                }
            }
        }

        // Check: If a variable has a constructor tester that conflicts with its equality
        for (var, testers) in &constructor_testers {
            if let Some(equalities) = constructor_equalities.get(var) {
                for tester in testers {
                    for eq_cons in equalities {
                        if tester != eq_cons {
                            return true; // Conflict: (is Cons1 x) AND x = Cons2(...)
                        }
                    }
                }
            }
        }

        // Check: If a variable has a negative tester that conflicts with its equality
        for (var, neg_testers) in &negative_testers {
            if let Some(equalities) = constructor_equalities.get(var) {
                for neg in neg_testers {
                    for eq_cons in equalities {
                        if neg == eq_cons {
                            return true; // Conflict: (not (is Cons x)) AND x = Cons(...)
                        }
                    }
                }
            }
        }

        // Check cross-variable constraints through equality
        // If l1 = l2 and they have conflicting tester constraints, it's UNSAT
        for &(var1, var2) in &dt_var_equalities {
            // Case 1: var1 has positive tester, var2 has negative tester for same constructor
            if let Some(pos1) = constructor_testers.get(&var1) {
                if let Some(neg2) = negative_testers.get(&var2) {
                    for p in pos1 {
                        for n in neg2 {
                            if p == n {
                                // l1 = l2, (is Cons l1), (not (is Cons l2)) => UNSAT
                                return true;
                            }
                        }
                    }
                }
            }
            // Case 2: var2 has positive tester, var1 has negative tester for same constructor
            if let Some(pos2) = constructor_testers.get(&var2) {
                if let Some(neg1) = negative_testers.get(&var1) {
                    for p in pos2 {
                        for n in neg1 {
                            if p == n {
                                // l1 = l2, (is Cons l2), (not (is Cons l1)) => UNSAT
                                return true;
                            }
                        }
                    }
                }
            }

            // Case 3: var1 has different positive tester than var2
            if let Some(pos1) = constructor_testers.get(&var1) {
                if let Some(pos2) = constructor_testers.get(&var2) {
                    for p1 in pos1 {
                        for p2 in pos2 {
                            if p1 != p2 {
                                // l1 = l2, (is Cons1 l1), (is Cons2 l2) where Cons1 != Cons2 => UNSAT
                                return true;
                            }
                        }
                    }
                }
            }

            // Case 4: var1 has constructor equality, var2 has conflicting negative tester
            if let Some(eq1) = constructor_equalities.get(&var1) {
                if let Some(neg2) = negative_testers.get(&var2) {
                    for e in eq1 {
                        for n in neg2 {
                            if e == n {
                                // l1 = l2, l1 = Cons(...), (not (is Cons l2)) => UNSAT
                                return true;
                            }
                        }
                    }
                }
            }
            // Case 5: var2 has constructor equality, var1 has conflicting negative tester
            if let Some(eq2) = constructor_equalities.get(&var2) {
                if let Some(neg1) = negative_testers.get(&var1) {
                    for e in eq2 {
                        for n in neg1 {
                            if e == n {
                                // l1 = l2, l2 = Cons(...), (not (is Cons l1)) => UNSAT
                                return true;
                            }
                        }
                    }
                }
            }

            // Case 6: var1 has constructor equality, var2 has conflicting positive tester
            if let Some(eq1) = constructor_equalities.get(&var1) {
                if let Some(pos2) = constructor_testers.get(&var2) {
                    for e in eq1 {
                        for p in pos2 {
                            if e != p {
                                // l1 = l2, l1 = Cons1(...), (is Cons2 l2) where Cons1 != Cons2 => UNSAT
                                return true;
                            }
                        }
                    }
                }
            }
            // Case 7: var2 has constructor equality, var1 has conflicting positive tester
            if let Some(eq2) = constructor_equalities.get(&var2) {
                if let Some(pos1) = constructor_testers.get(&var1) {
                    for e in eq2 {
                        for p in pos1 {
                            if e != p {
                                // l1 = l2, l2 = Cons1(...), (is Cons2 l1) where Cons1 != Cons2 => UNSAT
                                return true;
                            }
                        }
                    }
                }
            }

            // Case 8: Both have different constructor equalities
            if let Some(eq1) = constructor_equalities.get(&var1) {
                if let Some(eq2) = constructor_equalities.get(&var2) {
                    for e1 in eq1 {
                        for e2 in eq2 {
                            if e1 != e2 {
                                // l1 = l2, l1 = Cons1(...), l2 = Cons2(...) where Cons1 != Cons2 => UNSAT
                                return true;
                            }
                        }
                    }
                }
            }
        }

        false
    }

    /// Collect datatype constraints from the sub-terms of every assertion that
    /// are asserted **unconditionally**, carrying a polarity that records
    /// whether an odd number of `Not`s has been crossed on the way in.
    ///
    /// Every fact recorded here feeds a definite-conflict check in
    /// [`Self::check_dt_constraints`], which answers `Unsat` outright, so the
    /// descent is restricted to the sub-terms the assertion set genuinely
    /// entails – see
    /// [`super::term_walk::asserted_children`] for the rule and its rationale.
    /// The two boundaries this collector used to cross:
    ///
    /// * An equality's operands. This AST has no `Iff`, so `(= t p)` on two
    ///   Bool-sorted terms is a `TermKind::Eq`; it is satisfied with both sides
    ///   false, so `(= ((_ is cons) x) p)` does not assert `((_ is cons) x)`.
    /// * `And` conjuncts reached at negative polarity, where
    ///   `(not (and a b))` is a disjunction and entails neither conjunct.
    ///
    /// The walk is driven by an explicit heap worklist rather than by
    /// recursion: it runs on whatever stack `check_sat`'s caller happens to
    /// have, and an assertion's nesting depth is attacker-controlled, so one
    /// native frame per level is a process abort waiting to happen.  Children
    /// are pushed in reverse so that popping visits them left to right – the
    /// order the recursive descent had, which matters because several of the
    /// maps below are order-sensitive (`testers[0]` is compared against the
    /// rest, and `push` order decides it).
    ///
    /// There is deliberately no `visited` set.  A shared sub-term can be
    /// reached at *both* polarities on a DAG, and skipping the second visit on
    /// a `TermId`-keyed set would silently drop the fact that belongs to the
    /// other polarity.
    fn collect_dt_constraints_v2(
        &self,
        manager: &TermManager,
        constructor_testers: &mut FxHashMap<TermId, Vec<String>>,
        negative_testers: &mut FxHashMap<TermId, Vec<String>>,
        constructor_equalities: &mut FxHashMap<TermId, Vec<String>>,
        dt_var_equalities: &mut Vec<(TermId, TermId)>,
    ) {
        // Assertions are themselves visited left to right, so the first one
        // must be on top of the stack.
        let mut worklist: Vec<(TermId, bool)> = self
            .assertions
            .iter()
            .rev()
            .map(|&assertion| (assertion, true))
            .collect();

        while let Some((term, in_positive_context)) = worklist.pop() {
            let Some(term_data) = manager.get(term) else {
                continue;
            };

            match &term_data.kind {
                TermKind::DtTester { constructor, arg } => {
                    let cons_name = manager.resolve_str(*constructor).to_string();
                    if in_positive_context {
                        // Positive: ((_ is Constructor) var)
                        constructor_testers.entry(*arg).or_default().push(cons_name);
                    } else {
                        // Negative: (not ((_ is Constructor) var))
                        negative_testers.entry(*arg).or_default().push(cons_name);
                    }
                }
                // A negated equality is a DISequality and yields no constructor
                // fact, so the arm is guarded rather than entered-then-tested.
                // Either way there is no descent into `lhs` / `rhs`: an equality's
                // operands are a polarity boundary.  `(= ((_ is cons) x) p)` is
                // satisfied with both sides false, so recording `((_ is cons) x)`
                // as a tester fact refuted satisfiable inputs.
                TermKind::Eq(lhs, rhs) if in_positive_context => {
                    // Check for x = Constructor(...)
                    if let Some(rhs_data) = manager.get(*rhs) {
                        if let TermKind::DtConstructor { constructor, .. } = &rhs_data.kind {
                            if self.is_dt_variable(*lhs, manager) {
                                constructor_equalities
                                    .entry(*lhs)
                                    .or_default()
                                    .push(manager.resolve_str(*constructor).to_string());
                            }
                        }
                    }
                    if let Some(lhs_data) = manager.get(*lhs) {
                        if let TermKind::DtConstructor { constructor, .. } = &lhs_data.kind {
                            if self.is_dt_variable(*rhs, manager) {
                                constructor_equalities
                                    .entry(*rhs)
                                    .or_default()
                                    .push(manager.resolve_str(*constructor).to_string());
                            }
                        }
                    }

                    // Check for DT variable equality: x = y where both are DT variables
                    if self.is_dt_variable(*lhs, manager) && self.is_dt_variable(*rhs, manager) {
                        dt_var_equalities.push((*lhs, *rhs));
                    }
                }
                // `And` / `Or` / `Not` are the only nodes that can carry an
                // unconditional fact downwards, and `asserted_children` is the
                // single place that decides which – in particular it refuses to
                // hand out `And` conjuncts at negative polarity.
                TermKind::And(_) | TermKind::Or(_) | TermKind::Not(_) => {
                    let children =
                        super::term_walk::asserted_children(&term_data.kind, in_positive_context);
                    worklist.extend(children.into_iter().rev());
                }
                _ => {}
            }
        }
    }

    /// Check if a term is a datatype variable
    fn is_dt_variable(&self, term: TermId, manager: &TermManager) -> bool {
        let Some(term_data) = manager.get(term) else {
            return false;
        };
        matches!(term_data.kind, TermKind::Var(_))
    }
}

#[cfg(test)]
mod tests {
    use super::Solver;
    use crate::prelude::*;
    use nixie_core::ast::{TermId, TermManager};

    /// The four fact sets [`Solver::collect_dt_constraints_v2`] fills in.
    type DtFacts = (
        FxHashMap<TermId, Vec<String>>,
        FxHashMap<TermId, Vec<String>>,
        FxHashMap<TermId, Vec<String>>,
        Vec<(TermId, TermId)>,
    );

    /// Run the datatype collector over `assertions`.
    fn collect(manager: &TermManager, assertions: Vec<TermId>) -> DtFacts {
        let mut solver = Solver::new();
        solver.assertions = assertions;
        let mut testers = FxHashMap::default();
        let mut negative = FxHashMap::default();
        let mut equalities = FxHashMap::default();
        let mut var_equalities = Vec::new();
        solver.collect_dt_constraints_v2(
            manager,
            &mut testers,
            &mut negative,
            &mut equalities,
            &mut var_equalities,
        );
        (testers, negative, equalities, var_equalities)
    }

    /// A conjunction hands every conjunct to the collector at positive
    /// polarity; a `Not` flips the polarity, so the tester underneath becomes a
    /// *negative* fact.
    #[test]
    fn conjuncts_are_collected_and_negation_flips_the_side() {
        let mut manager = TermManager::new();
        let list = manager.sorts.mk_datatype_sort("List");
        let x = manager.mk_var("x", list);
        let is_cons = manager.mk_dt_tester("cons", x);
        let is_nil = manager.mk_dt_tester("nil", x);
        let not_nil = manager.mk_not(is_nil);
        let assertion = manager.mk_and([is_cons, not_nil]);

        let (testers, negative, _, _) = collect(&manager, vec![assertion]);
        assert_eq!(testers.get(&x), Some(&vec!["cons".to_string()]));
        assert_eq!(negative.get(&x), Some(&vec!["nil".to_string()]));
    }
}
