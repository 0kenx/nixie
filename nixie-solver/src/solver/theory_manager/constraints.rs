//! `TheoryManager`: the constraints half of the implementation, split out of the
//! parent module so that file holds the struct, the configuration and
//! construction only (issue #64).

use super::*;

impl TheoryManager<'_> {
    /// Build the `(ite-result, const) → (le_var, ge_var)` map for the z3-style
    /// triangle axioms by scanning the encoded comparison atoms.
    ///
    /// For every `le`/`ge` atom whose left operand is an axiomatized
    /// `ite`-result term and whose right operand is an integer constant, record
    /// the atom's SAT variable keyed by `(term, const_value)`.  `final_check`
    /// then theory-propagates both variables when arithmetic fixes the term to
    /// that constant, so the triangle clause `(eq ∨ ¬le ∨ ¬ge)` forces the
    /// equality deterministically.
    pub(crate) fn build_ite_const_axioms(
        var_to_constraint: &FxHashMap<Var, Constraint>,
        ite_result_terms: &FxHashSet<TermId>,
        manager: &TermManager,
    ) -> FxHashMap<(TermId, i64), (Var, Var)> {
        let int_const_value = |t: TermId| -> Option<i64> {
            manager.get(t).and_then(|tm| match &tm.kind {
                TermKind::IntConst(n) => n.to_i64(),
                _ => None,
            })
        };
        let mut map: FxHashMap<(TermId, i64), (Option<Var>, Option<Var>)> = FxHashMap::default();
        for (&var, constraint) in var_to_constraint {
            let (lhs, rhs, is_le) = match constraint {
                Constraint::Le(l, r) => (*l, *r, true),
                Constraint::Ge(l, r) => (*l, *r, false),
                _ => continue,
            };
            if !ite_result_terms.contains(&lhs) {
                continue;
            }
            let Some(c) = int_const_value(rhs) else {
                continue;
            };
            let entry = map.entry((lhs, c)).or_insert((None, None));
            if is_le {
                entry.0 = Some(var);
            } else {
                entry.1 = Some(var);
            }
        }
        map.into_iter()
            .filter_map(|(k, (le, ge))| Some((k, (le?, ge?))))
            .collect()
    }

    pub(crate) fn arith_assert_parsed(
        &mut self,
        var: Var,
        parsed: &ParsedArithConstraint,
        is_positive: bool,
    ) {
        // Borrow the parsed terms: the writers take slices, and the former
        // per-assertion `Vec` copy was pure churn on this hot path.
        let terms: &[(TermId, Rational64)] = parsed.terms.as_slice();
        self.pin_big_const_columns(terms);
        let reason = parsed.reason_term;
        let constant = parsed.constant;
        use super::super::types::ArithConstraintType::{Ge, Gt, Le, Lt};
        // Equalities: the positive polarity is the tableau row (`assert_eq`);
        // the negative polarity (a disequality) never reached the simplex in
        // `process_constraint` either (the trichotomy clauses carry the
        // split), so the replay mirrors that.
        if matches!(
            self.tables.var_to_constraint.get(&var),
            Some(Constraint::Eq(_, _))
        ) {
            if is_positive {
                self.theories.arith().assert_eq(terms, constant, reason);
            }
            return;
        }
        match (parsed.constraint_type, is_positive) {
            (Lt, true) | (Ge, false) => self.theories.arith().assert_lt(terms, constant, reason),
            (Le, true) | (Gt, false) => self.theories.arith().assert_le(terms, constant, reason),
            (Gt, true) | (Le, false) => self.theories.arith().assert_gt(terms, constant, reason),
            (Ge, true) | (Lt, false) => self.theories.arith().assert_ge(terms, constant, reason),
        }
    }

    /// Process a theory constraint
    pub(crate) fn process_constraint(
        &mut self,
        var: Var,
        constraint: Constraint,
        is_positive: bool,
        manager: &TermManager,
    ) -> TheoryCheckResult {
        // Idempotence guard (see `processed_lits`): the SAT core re-sends
        // already-assigned literals (same-polarity re-send after a backtrack
        // that did not pop this literal's scope, propagation replays).  Every
        // effect of this literal is still live at the current scope in that
        // case, so re-processing would only duplicate tableau rows / DL edges
        // / BV encodings.  A literal whose scope WAS popped had its guard
        // entry popped with it and re-processes normally.
        let lit_key = (var, is_positive);
        if self.memo.processed_lits.contains(&lit_key) {
            // Same-polarity re-send whose effects are still live (see the
            // comment above): idempotently a no-op.  Skipping here is what
            // keeps the sparse DL engine from re-adding duplicate edges and
            // re-running an O(affected) SPFA per re-sent literal – measured
            // 350k feeds for a ~7k-atom problem on gryzzles.37, with the
            // re-feeds dominating the whole run.
            return TheoryCheckResult::Sat;
        }
        self.memo.processed_lit_trail.push(lit_key);
        match constraint {
            Constraint::Eq(lhs, rhs) => {
                if is_positive {
                    // Positive assignment: a = b, tell EUF to merge.
                    // Use the constraint term (which has a SAT variable) as the
                    // merge reason so that conflict clause generation can find it
                    // in term_to_var.
                    let constraint_term = self.term_for_var(var);
                    // Lean-BV path (see `bv_pure`): in exactly-QF_BV, BV-
                    // and Bool-sorted equalities need no EUF treatment –
                    // the blast decides bit-vector equality bit-wise and
                    // Boolean equality as iff, and no congruence exists.
                    let bv_no_euf = self.bv_pure
                        && manager
                            .get(lhs)
                            .and_then(|t| manager.sorts.get(t.sort))
                            .is_some_and(|s| s.is_bitvec() || s.is_bool());
                    if bv_no_euf {
                        self.intern_arith_shared_terms(var, manager);
                    } else {
                        // Use intern_term_for_congruence so that Apply/Select terms are
                        // registered with intern_app, enabling EUF congruence closure
                        // (e.g., a=b → f(a)=f(b)).  This variant does NOT add IntConst
                        // pairwise disequality edges, keeping arithmetic reasoning in the
                        // ArithSolver and avoiding spurious UNSAT in SAT cases.
                        let lhs_node = self.intern_term_for_congruence(lhs, manager);
                        let rhs_node = self.intern_term_for_congruence(rhs, manager);
                        if let Err(_e) =
                            self.theories
                                .euf()
                                .merge(lhs_node, rhs_node, constraint_term)
                        {
                            // Merge failed - should not happen in normal operation
                            return TheoryCheckResult::Sat;
                        }

                        // Check for immediate conflicts
                        if let Some(conflict_terms) = self.theories.euf().check_conflicts() {
                            // Convert term IDs to literals for conflict clause
                            return self.conflict_from_terms(&conflict_terms);
                        }
                    }

                    // For arithmetic equalities, also send to ArithSolver
                    self.intern_arith_shared_terms(var, manager);
                    if let Some(parsed) = self.tables.var_to_parsed_arith.get(&var).cloned() {
                        // Pure-DL fast path: the dense core owns arithmetic
                        // (conflicts + propagation); the simplex never sees
                        // the atom (Z3 `setup_QF_IDL`'s dense solver).
                        if self.dl_pure {
                            match self.diff_primary_check(
                                var,
                                &parsed.terms,
                                parsed.constant,
                                ArithConstraintType::Le,
                                true,
                                is_positive,
                            ) {
                                DlPrimaryResult::Conflict(dl_conflict) => return dl_conflict,
                                DlPrimaryResult::Propagated(props) => {
                                    return TheoryCheckResult::Propagated(props);
                                }
                                DlPrimaryResult::Consistent => return TheoryCheckResult::Sat,
                                DlPrimaryResult::NotApplicable => {
                                    self.break_dl_purity();
                                }
                            }
                        }
                        self.theories.arith().assert_eq(
                            &parsed.terms.iter().copied().collect::<Vec<_>>(),
                            parsed.constant,
                            parsed.reason_term,
                        );
                        // Record a propagation bound ONLY for a GENUINE
                        // `var = constant` equality (plain variable directly
                        // equated to a numeric constant).  Such a bound's
                        // single-atom reason is sufficient (no EUF chain), so
                        // the cheap derived-reason propagator stays sound.
                        // Other equalities (EUF-mediated, or whose linear parse
                        // dropped an operand) are skipped – their bound's
                        // reason would be incomplete.
                        // A pin decides the term's other `(= x c)` atoms
                        // here, and a witness's order atoms (and refutes a
                        // bound it crosses) – not one complete assignment
                        // later (`pin_propagation.rs`).
                        if let Some(fv) = genuine_fixed_var(lhs, rhs, manager) {
                            self.theories
                                .arith()
                                .note_fixed_var(lhs, fv, parsed.reason_term);
                            if let Some(result) = self.derive_bound_propagations(lhs, var) {
                                return result;
                            }
                        }
                        if let Some(fv) = genuine_fixed_var(rhs, lhs, manager) {
                            self.theories
                                .arith()
                                .note_fixed_var(rhs, fv, parsed.reason_term);
                            if let Some(result) = self.derive_bound_propagations(rhs, var) {
                                return result;
                            }
                        }
                        // Incremental DL conflict check for equalities (the
                        // pure path returned above; sparse engine, HEAD order).
                        if let DlPrimaryResult::Conflict(dl_conflict) = self.diff_primary_check(
                            var,
                            &parsed.terms,
                            parsed.constant,
                            ArithConstraintType::Le,
                            true,
                            is_positive,
                        ) {
                            return dl_conflict;
                        }
                        // Eager detection of the CHEAP conflict class only
                        // (crossed bounds, O(vars), no pivoting / B&B).
                        // The full LP + integer feasibility solve runs at
                        // `final_check`: a full simplex + branch-and-bound
                        // per literal assignment made every SAT step pay
                        // O(tableau) over a tableau that carries one row per
                        // assigned atom (QF_AUFLIA/swap: thousands of full
                        // solves, none of which the reference solvers run).
                        if let Ok(nixie_theories::TheoryCheckResult::Unsat(conflict_terms)) =
                            self.theories.arith().check_bound_conflicts()
                        {
                            #[cfg(feature = "std")]
                            if aprop_census_enabled() {
                                aprop_tick(3);
                            }
                            return self.conflict_from_terms(&conflict_terms);
                        }
                    }

                    // For bitvector equalities, also send to BvSolver
                    // Handle variables, constants, and BV operations
                    // Check if terms have BV sort (not just if they're in bv_terms)
                    let lhs_is_bv = manager
                        .get(lhs)
                        .and_then(|t| manager.sorts.get(t.sort))
                        .is_some_and(|s| s.is_bitvec());
                    let rhs_is_bv = manager
                        .get(rhs)
                        .and_then(|t| manager.sorts.get(t.sort))
                        .is_some_and(|s| s.is_bitvec());

                    // Bit-blast the equality through the *general* recursive
                    // encoder rather than a hand-rolled case analysis over
                    // operand shapes.
                    //
                    // The previous implementation dispatched on a whitelist of
                    // "BV operation" kinds that listed only the arithmetic and
                    // bitwise ops (`bvadd`/`bvmul`/`bvand`/`bvudiv`/...).  Every
                    // BV term whose head was outside that list – `concat`,
                    // `extract`, the shifts `bvshl`/`bvlshr`/`bvashr`, and any
                    // BV-sorted `ite` (which is what `bvsmod`, `bvcomp`,
                    // `rotate_*`, `zero_extend`/`sign_extend` lower to) – matched
                    // none of the cases, left `did_assert` false, and so was
                    // never asserted into the embedded SAT solver at all.  The
                    // atom then survived as a *free boolean*, and the solver
                    // happily reported `sat` with a model that does not satisfy
                    // it (`(= (concat #b000000 w) #x10)` answered `sat, w = #b00`
                    // where every model is impossible).
                    //
                    // `bv_check_eq` bit-blasts both sides with
                    // `encode_bv_term_recursive` – which handles the full BV
                    // TermKind set and pins `BitVecConst` leaves to their concrete
                    // bits – asserts the bit-level equality and consults the
                    // embedded SAT solver.  It is the same path the negative-`Eq`
                    // and `Diseq` branches already take, so the four polarities of
                    // a BV (dis)equality now share one encoding.
                    if lhs_is_bv
                        && rhs_is_bv
                        && let Some(result) = self.bv_check_eq(lhs, rhs, constraint_term, manager)
                    {
                        return result;
                    }
                } else {
                    // Negative assignment: a != b, tell EUF about disequality.
                    // Use the constraint term as the reason (it has a SAT variable).
                    //
                    // ARITHMETIC IS DELIBERATELY NOT INFORMED HERE, and cannot
                    // be: the simplex has no `!=`.  A numeric disequality
                    // reaches the tableau only through the atom's trichotomy
                    // clause `(a = b) | (a < b) | (a > b)`, which unit-
                    // propagates to a strict bound once this atom is false.
                    // Every numeric equality atom is therefore *required* to
                    // carry one – see `Solver::pending_numeric_eq_splits` and
                    // the `every_numeric_equality_atom_carries_its_trichotomy`
                    // regression.  An atom that reaches here without one is a
                    // wrong `sat` waiting to happen: the Boolean level
                    // believes the sides differ while the tableau is free to
                    // give them the same value.
                    let constraint_term = self.term_for_var(var);
                    // Lean-BV (see `bv_pure`): a disequality over BV/Bool-
                    // sorted terms in exactly-QF_BV needs no EUF watch –
                    // the blast's bit-wise disequality constraint decides
                    // it (this arm keeps the `bv_check_neq` blast below).
                    let bv_no_euf = self.bv_pure
                        && manager
                            .get(lhs)
                            .and_then(|t| manager.sorts.get(t.sort))
                            .is_some_and(|s| s.is_bitvec() || s.is_bool());
                    if !bv_no_euf {
                        let lhs_node = self.intern_term_for_congruence(lhs, manager);
                        let rhs_node = self.intern_term_for_congruence(rhs, manager);
                        self.theories
                            .euf()
                            .assert_diseq(lhs_node, rhs_node, constraint_term);

                        // Check for immediate conflicts (if a = b was already derived)
                        if let Some(conflict_terms) = self.theories.euf().check_conflicts() {
                            return self.conflict_from_terms(&conflict_terms);
                        }
                    }

                    // For bit-vector operands also send the disequality to the BV
                    // solver.  Mirrors the positive branch: fully bit-blast both
                    // operands, assert `a != b` at the bit level, then consult the
                    // embedded SAT solver.  This catches e.g. `not(= x x)` and
                    // `not(= (bvadd x y) (bvadd y x))`, which the EUF layer alone
                    // cannot refute (it has no bit-level arithmetic semantics).
                    if let Some(result) = self.bv_check_neq(lhs, rhs, constraint_term, manager) {
                        return result;
                    }
                }
            }
            // Arithmetic constraints - use parsed linear expressions
            Constraint::Lt(lhs, rhs)
            | Constraint::Le(lhs, rhs)
            | Constraint::Gt(lhs, rhs)
            | Constraint::Ge(lhs, rhs) => {
                // Intern both sides into EUF with congruence support so that
                // Apply/Select terms are registered for congruence closure.
                // Deferred until after the difference-engine feed below: an
                // atom the dense core accepted wholesale (plain numeric
                // endpoints – no Apply/Select structure congruence could
                // close over) needs no EUF presence on the pure-DL path,
                // while every other atom still interns (its operands may be
                // shared function applications whose equality the comparison
                // depends on).

                // Check if this is a BV comparison.  Detect it from the operand
                // *sorts*, exactly as the `Eq` arm above does – `bv_terms` only
                // holds BV-sorted *variables*, so keying off it silently skipped
                // every comparison whose sides are both compound, such as
                // `(bvugt (bvxor x x) (bvand #xff x))`, leaving the atom as a
                // free boolean and answering a spurious `sat`.
                let is_bv_sorted = |tid: TermId| -> bool {
                    manager
                        .get(tid)
                        .and_then(|t| manager.sorts.get(t.sort))
                        .is_some_and(|s| s.is_bitvec())
                };
                let lhs_is_bv = is_bv_sorted(lhs);
                let rhs_is_bv = is_bv_sorted(rhs);

                // Handle BV comparisons
                if lhs_is_bv || rhs_is_bv {
                    // Unified generation (`bv_unified`): a linked comparison
                    // atom's circuit already lives in the main SAT core as
                    // clauses – no embedded assert+check.  An atom without a
                    // link is recorded as pending (see `bv_check_neq`).  The
                    // unsigned arithmetic relaxation below is *not* skipped:
                    // it is a sound consequence channel the general path
                    // keeps for every BV comparison regardless of who owns
                    // the bit level.
                    let bv_unified = self.theories.bv().is_unified();
                    if bv_unified {
                        let constraint_term = self.term_for_var(var);
                        if !self.theories.bv().is_unified_atom(constraint_term) {
                            self.theories
                                .bv()
                                .note_unlinked_atom_assigned(constraint_term);
                        }
                    }
                    // Get BV width.  Both operands must agree: `BvSolver`'s
                    // comparison asserts require equal-width operands, and
                    // bit-blasting each side at its *own* declared width (which
                    // `encode_bv_term_recursive` does) would otherwise hand it a
                    // mismatched pair for an ill-sorted input term.  A
                    // width-mismatched comparison is not a well-sorted SMT-LIB
                    // atom, so leaving it to the remaining (boolean) handling is
                    // the correct conservative response.
                    let bv_width_of = |tid: TermId| -> Option<u32> {
                        manager
                            .get(tid)
                            .and_then(|t| manager.sorts.get(t.sort).and_then(|s| s.bitvec_width()))
                    };
                    if (bv_width_of(lhs).is_some() || bv_width_of(rhs).is_some()) && !bv_unified {
                        if !self.bit_blast_bv_pair(lhs, rhs, manager) {
                            return TheoryCheckResult::Sat;
                        }

                        // Derive signedness from the original TermKind stored for
                        // the SAT variable.  Both BvSlt and BvUlt encode to
                        // Constraint::Lt(lhs, rhs) during formula encoding (encode.rs),
                        // so the distinction is only recoverable by inspecting the term
                        // that the SAT variable was created for.
                        let constraint_term_id = self.term_for_var(var);
                        let is_signed = manager.get(constraint_term_id).is_some_and(|t| {
                            matches!(t.kind, TermKind::BvSlt(_, _) | TermKind::BvSle(_, _))
                        });

                        let asserted = match (constraint, is_positive, is_signed) {
                            (Constraint::Lt(a, b), true, true) => {
                                self.theories.bv().assert_slt(a, b)
                            }
                            (Constraint::Lt(a, b), true, false) => {
                                self.theories.bv().assert_ult(a, b)
                            }
                            (Constraint::Le(a, b), true, true) => {
                                self.theories.bv().assert_sle(a, b)
                            }
                            (Constraint::Le(a, b), true, false) => {
                                self.theories.bv().assert_ule(a, b)
                            }
                            (Constraint::Lt(a, b), false, true) => {
                                self.theories.bv().assert_sle(b, a)
                            }
                            (Constraint::Lt(a, b), false, false) => {
                                self.theories.bv().assert_ule(b, a)
                            }
                            (Constraint::Le(a, b), false, true) => {
                                self.theories.bv().assert_slt(b, a)
                            }
                            (Constraint::Le(a, b), false, false) => {
                                self.theories.bv().assert_ult(b, a)
                            }
                            _ => false,
                        };

                        // Check BV solver for conflicts.  Routed through
                        // `bv_run_check` so the comparison path shares the
                        // (dis)equality path's debug-only model-validity net.
                        let constraint_term = self.term_for_var(var);
                        if let Some(result) =
                            self.bv_run_check(constraint_term, (lhs, rhs), manager, asserted)
                        {
                            return result;
                        }
                    }
                }

                // Look up the pre-parsed linear constraint for arithmetic.
                // Clone out so the immutable borrow ends before the `&mut self`
                // DL/arith conflict checks below.
                let Some(parsed) = self.tables.var_to_parsed_arith.get(&var).cloned() else {
                    return TheoryCheckResult::Sat;
                };
                {
                    let terms: Vec<(TermId, Rational64)> = parsed.terms.iter().copied().collect();
                    let reason = parsed.reason_term;
                    let constant = parsed.constant;
                    let _ = (terms.as_slice(), reason, constant);

                    // Pin wide-constant columns before anything consumes the
                    // row.  A row carrying one is NOT difference-logic-pure:
                    // the pin is a simplex bound the DL graph cannot see, so
                    // a `Consistent` verdict over the floating column would
                    // certify a relaxation – break purity first and let the
                    // general path assert the row into the simplex (the
                    // replay in `break_dl_purity` re-pins, idempotently).
                    let has_wide_const_column = self.pin_big_const_columns(&terms);
                    if has_wide_const_column {
                        self.break_dl_purity();
                    }

                    // Pure-DL fast path: the difference engines run BEFORE
                    // the simplex assert, and a `Consistent` verdict finishes
                    // the atom – the simplex never sees it (Z3
                    // `setup_QF_IDL`'s dense solver).  The general path keeps
                    // the historical order (simplex assert first, difference
                    // check after): the sparse conflict explanations are
                    // validated against that interleaving, and changing it
                    // perturbs conflict-clause bookkeeping (see
                    // `repro_disjunctive_lia`).
                    if self.dl_pure {
                        let dl_res = self.diff_primary_check(
                            var,
                            &parsed.terms,
                            parsed.constant,
                            parsed.constraint_type,
                            false,
                            is_positive,
                        );
                        match dl_res {
                            DlPrimaryResult::Conflict(dl_conflict) => return dl_conflict,
                            DlPrimaryResult::Propagated(props) => {
                                return TheoryCheckResult::Propagated(props);
                            }
                            DlPrimaryResult::Consistent => return TheoryCheckResult::Sat,
                            DlPrimaryResult::NotApplicable => {
                                self.break_dl_purity();
                            }
                        }
                    }

                    self.intern_term_for_congruence(lhs, manager);
                    self.intern_term_for_congruence(rhs, manager);
                    self.intern_arith_shared_terms(var, manager);

                    if is_positive {
                        // Positive assignment: constraint holds
                        match parsed.constraint_type {
                            ArithConstraintType::Lt => {
                                // lhs - rhs < 0, i.e., sum of terms < constant
                                self.theories.arith().assert_lt(&terms, constant, reason);
                            }
                            ArithConstraintType::Le => {
                                // lhs - rhs <= 0
                                self.theories.arith().assert_le(&terms, constant, reason);
                            }
                            ArithConstraintType::Gt => {
                                // lhs - rhs > 0, i.e., sum of terms > constant
                                self.theories.arith().assert_gt(&terms, constant, reason);
                            }
                            ArithConstraintType::Ge => {
                                // lhs - rhs >= 0
                                self.theories.arith().assert_ge(&terms, constant, reason);
                            }
                        }
                    } else {
                        // Negative assignment: negation of constraint holds
                        // ~(a < b) => a >= b
                        // ~(a <= b) => a > b
                        // ~(a > b) => a <= b
                        // ~(a >= b) => a < b
                        match parsed.constraint_type {
                            ArithConstraintType::Lt => {
                                // ~(lhs < rhs) => lhs >= rhs
                                self.theories.arith().assert_ge(&terms, constant, reason);
                            }
                            ArithConstraintType::Le => {
                                // ~(lhs <= rhs) => lhs > rhs
                                self.theories.arith().assert_gt(&terms, constant, reason);
                            }
                            ArithConstraintType::Gt => {
                                // ~(lhs > rhs) => lhs <= rhs
                                self.theories.arith().assert_le(&terms, constant, reason);
                            }
                            ArithConstraintType::Ge => {
                                // ~(lhs >= rhs) => lhs < rhs
                                self.theories.arith().assert_lt(&terms, constant, reason);
                            }
                        }
                    }

                    // Incremental DL conflict check (sparse engine; the
                    // pure path returned above).  DL-representable
                    // comparisons were already checked by the exact
                    // incremental graph; keep their constraints in the
                    // simplex tableau for mixed-fragment interaction and
                    // model construction, but defer its global feasibility
                    // pass until a non-DL atom or `final_check`.  Running
                    // the full tableau after every edge makes dense
                    // all-different cliques quadratic checks over a
                    // quadratically growing tableau.
                    let dl_exact = match self.diff_primary_check(
                        var,
                        &parsed.terms,
                        parsed.constant,
                        parsed.constraint_type,
                        false,
                        is_positive,
                    ) {
                        DlPrimaryResult::Conflict(dl_conflict) => return dl_conflict,
                        DlPrimaryResult::Propagated(props) => {
                            return TheoryCheckResult::Propagated(props);
                        }
                        DlPrimaryResult::Consistent => true,
                        DlPrimaryResult::NotApplicable => false,
                    };
                    // EXPERIMENT A (#246): under `dl_any_endpoint` the graph is
                    // not exact (a node is a term; congruent terms stay apart,
                    // so a cycle can be missed), and its verdict must not
                    // suppress the simplex's own crossed-bound probe.
                    let dl_exact = dl_exact
                        && !(self.round.knobs.dl_any_endpoint
                            && self.round.logic == Some("QF_AUFLIA"));
                    // A one-variable atom just bounded its term: the
                    // term's `(= x c)` atoms are decided here, and a
                    // witness's order atoms (a crossed bound on a witness
                    // refuted) – `pin_propagation.rs`.
                    let mut nonzero = parsed
                        .terms
                        .iter()
                        .filter(|(_, c)| !num_traits::Zero::is_zero(c));
                    if let (Some((term, _)), None) = (nonzero.next(), nonzero.next())
                        && let Some(result) = self.derive_bound_propagations(*term, var)
                    {
                        return result;
                    }
                    if !dl_exact {
                        // See the equality branch above: cheap crossed-bound
                        // probe here, full LP solve at `final_check`.  (The
                        // probe call matters: a full `arith.check()` here
                        // re-solved the LP from a stale assignment on every
                        // arith literal – 50%+ of runtime on the SVC `dlx` /
                        // `pp-*` processor-verification goals, whose searches
                        // assign thousands of literals.)
                        if let Ok(nixie_theories::TheoryCheckResult::Unsat(conflict_terms)) =
                            self.theories.arith().check_bound_conflicts()
                        {
                            #[cfg(feature = "std")]
                            if aprop_census_enabled() {
                                aprop_tick(3);
                            }
                            return self.conflict_from_terms(&conflict_terms);
                        }
                    }
                }
            }
            Constraint::BoolApp(app_term) => {
                // Bool-valued function application (e.g., `t(m)`).
                // Intern the application in EUF so that congruence closure
                // can fire.  Then merge its EUF node with the canonical
                // true or false node depending on the SAT assignment.
                //
                // Lean-BV (see `bv_pure`): in exactly-QF_BV every Boolean
                // application is a BV comparison or a Boolean connective –
                // no UF/select can appear, so no congruence over these
                // nodes can ever fire, and interning + truth-node merging
                // only feeds the congruence walk work the bit-blast already
                // decides (asp-class profile: 35 % of the solve in
                // `congruence::propagate`, every comparison atom feeding a
                // merge).  Same soundness envelope as the Eq/Diseq gates.
                if self.bv_pure {
                    return TheoryCheckResult::Sat;
                }
                //
                // IEEE strict comparisons whose operand classes have merged
                // are refutable on the spot: `fp.lt x x` and `fp.gt x x`
                // are FALSE for every `x` (NaN included), so a POSITIVE
                // assignment with same-class operands conflicts, carrying
                // the merge's own explanation as the justification core.
                if is_positive
                    && let Some(td) = manager.get(app_term)
                    && matches!(td.kind, TermKind::FpLt(_, _) | TermKind::FpGt(_, _))
                {
                    let (a, b) = match &td.kind {
                        TermKind::FpLt(a, b) | TermKind::FpGt(a, b) => (*a, *b),
                        _ => unreachable!("matched just above"),
                    };
                    // Intern the ARGUMENT TERMS (not just their leaf nodes):
                    // the operands are typically fp applications whose
                    // congruence merges (`fp.abs a` ≡ `fp.abs b` under
                    // `a ≡ b`) fire during the interning walk itself.
                    let (na, nb) = (
                        self.intern_term_for_congruence(a, manager),
                        self.intern_term_for_congruence(b, manager),
                    );
                    if self.theories.euf().are_equal(na, nb) {
                        let mut core = self.theories.euf().explain_eq(na, nb);
                        core.push(app_term);
                        return self.conflict_from_terms(&core);
                    }
                }
                let app_node = self.intern_term_for_congruence(app_term, manager);
                let (true_node, false_node) = self.ensure_bool_nodes();
                let merge_target = if is_positive { true_node } else { false_node };
                let constraint_term = self.term_for_var(var);
                if let Err(_e) = self
                    .theories
                    .euf()
                    .merge(app_node, merge_target, constraint_term)
                {
                    // Merge error (should not happen in normal operation)
                    return TheoryCheckResult::Sat;
                }

                // Check for immediate conflicts
                if let Some(conflict_terms) = self.theories.euf().check_conflicts() {
                    return self.conflict_from_terms(&conflict_terms);
                }
            }
        }
        TheoryCheckResult::Sat
    }

    pub(crate) fn final_check_before_bv_exchange(&mut self) -> TheoryCheckResult {
        if self.timed_out() || self.bv_embedded_budget_spent() {
            self.resource_exhausted = true;
            return TheoryCheckResult::Sat;
        }
        #[cfg(feature = "std")]
        if aprop_census_enabled() {
            aprop_tick(0);
        }

        // Lazy checking is a from-scratch check of the *current* complete SAT
        // assignment.  Replay each shadow-trail atom at its original decision
        // level so a conflict-driven backtrack can pop exactly the facts that
        // ceased to hold, while retaining every surviving lower-level fact.
        // This also ensures the DL check below sees the current assignment,
        // rather than the stale/empty graph that existed before the old pending
        // batch was processed.
        if self.round.theory_mode == TheoryMode::Lazy {
            let replay = self.resync_theory_state();
            if let TheoryCheckResult::Conflict(conflict) = replay {
                self.accounting.statistics.theory_conflicts += 1;
                self.accounting.statistics.conflicts += 1;
                if self.round.max_conflicts > 0
                    && self.accounting.statistics.conflicts >= self.round.max_conflicts
                {
                    self.resource_exhausted = true;
                    return TheoryCheckResult::Sat;
                }
                return TheoryCheckResult::Conflict(conflict);
            }
        }

        // Boolean argument equalities must reach congruence before array and
        // arithmetic final checks consume the classes they induce.
        if let Some(result) = self.share_boolean_values_with_euf() {
            return result;
        }

        // A selector may be assigned after the last BV atom was checked.
        // Check the full current scope before accepting a candidate. The BV
        // solver reuses its last model when it satisfies the same definitions
        // and all current assumptions, so this adds no redundant SAT search.
        if !self.theories.bv().is_unified() && self.theories.bv().has_circuits() {
            use nixie_theories::Theory;
            if self.charge_bv_embedded_check() {
                self.resource_exhausted = true;
                return TheoryCheckResult::Sat;
            }
            match self.theories.bv().check() {
                Ok(nixie_theories::TheoryCheckResult::Unsat(terms)) => {
                    return self.conflict_from_terms(&terms);
                }
                Ok(nixie_theories::TheoryCheckResult::Sat) => {}
                Ok(
                    nixie_theories::TheoryCheckResult::Unknown
                    | nixie_theories::TheoryCheckResult::Propagate(_),
                )
                | Err(_) => {
                    self.resource_exhausted = true;
                    return TheoryCheckResult::Sat;
                }
            }
        }

        // DL conflict backstop at full assignment using the incrementally-
        // maintained solver (one full `check()` here is cheap – once per final
        // check, not per atom).  A negative cycle is a sound refutation.
        if !self.tables.var_to_parsed_arith.is_empty()
            && let nixie_theories::DiffLogicResult::Conflict(cycle_terms) =
                self.theories.diff().check()
        {
            return self.conflict_from_terms(&cycle_terms);
        }

        // Check EUF for conflicts
        if let Some(conflict_terms) = self.theories.euf().check_conflicts() {
            // Convert TermIds to Lits for the conflict clause
            let conflict = self.conflict_from_terms(&conflict_terms);
            self.accounting.statistics.theory_conflicts += 1;
            self.accounting.statistics.conflicts += 1;

            // Check conflict limit
            if self.round.max_conflicts > 0
                && self.accounting.statistics.conflicts >= self.round.max_conflicts
            {
                // Dropping a real EUF conflict at the limit: flag it so the
                // solver reports Unknown rather than trusting Sat.
                self.resource_exhausted = true;
                return TheoryCheckResult::Sat; // Signal resource exhaustion
            }

            return conflict;
        }

        if self.array_theory.is_empty()
            && self.tables.var_to_parsed_arith.is_empty()
            && self.tables.bv_terms.is_empty()
        {
            // (The pure-EUF per-final-check `resync_theory_state` replay used
            // to live here; it moved to the restart hook in `on_backtrack` –
            // see the note there.)
            return TheoryCheckResult::Sat;
        }

        // Array-theory read-over-write propagation (Stage 5 of
        // `agent/memory/handoffs/2026-09-array-theory-plan.md`): for each `select(store(b,i,v), j)`
        // whose `i = j` is already in EUF, the read-over-write axiom forces
        // `select = v`; merge the two in EUF so congruence / `check_conflicts`
        // and the arithmetic pass below observe the consequence.  Additive to
        // the lazy lemma instantiator (kept as a fallback); single pass per
        // final_check for now (a fixpoint loop arrives with the incremental
        // stages).  SOUND: only ever merges a term with the value the array
        // axiom *proves* it equals, so it can only strengthen, never fabricate.
        if let Some(r) = self.propagate_array_read_over_write() {
            self.accounting.statistics.theory_conflicts += 1;
            self.accounting.statistics.conflicts += 1;
            if self.round.max_conflicts > 0
                && self.accounting.statistics.conflicts >= self.round.max_conflicts
            {
                self.resource_exhausted = true;
                return TheoryCheckResult::Sat;
            }
            return r;
        }
        // Array extensionality (Stage 5): catch `a ≠ b` while the witness reads
        // `select(a, k)` / `select(b, k)` are EUF-equal (extensionality then
        // forces `a = b`).
        if let Some(r) = self.check_array_extensionality() {
            self.accounting.statistics.theory_conflicts += 1;
            self.accounting.statistics.conflicts += 1;
            if self.round.max_conflicts > 0
                && self.accounting.statistics.conflicts >= self.round.max_conflicts
            {
                self.resource_exhausted = true;
                return TheoryCheckResult::Sat;
            }
            return r;
        }

        // NOTE (2026-09-10): this site used to run an unconditional
        // `resync_theory_state` per final check – a full reset+replay of
        // EUF/arith/DL on the premise that "the incremental EUF state can
        // lose a congruence or disequality".  That premise is refuted by the
        // three incremental-vs-replay differential fuzzers
        // (`euf_incremental_matches_replay_fuzz`,
        // `arith_incremental_matches_replay_fuzz`,
        // `dl_incremental_matches_replay_fuzz`), and across the 270-file
        // differential sample (~50k final checks on UF-bearing problems) the
        // backstop NEVER produced a conflict the incremental checks missed –
        // while its reset+replay was ~2/3 of all theory-layer work.  The
        // rebuild now happens once per restart instead (`on_backtrack(0)`):
        // that is where it is cheap (the shadow trail is root-only at that
        // moment) and it still bounds the permanent-row accumulation that
        // otherwise grows the tableau over the whole search.

        // Propagate EUF-derived equalities into the arithmetic solver.
        // When EUF fires congruence closure and derives f(x) = f(y) because
        // x = y was asserted, the arithmetic solver is unaware of this equality.
        // We must propagate it so the arithmetic solver can detect contradictions.
        //
        // Skipped on the pure-DL path: without UF the only merges come from
        // the asserted `Eq` atoms themselves, which the dense closure already
        // carries as edges – re-asserting them into the (otherwise empty)
        // simplex only re-runs its integer search over rows the DL core has
        // already decided (observed degrading SAL bakery/lpsat to Unknown
        // through that solver's B&B budget).
        if !self.dl_pure {
            let mut propagate_dedup: FxHashSet<(TermId, TermId)> = FxHashSet::default();
            let eq_result = self.propagate_euf_equalities_to_arith(&mut propagate_dedup);
            if let TheoryCheckResult::Conflict(_) = eq_result {
                self.accounting.statistics.theory_conflicts += 1;
                self.accounting.statistics.conflicts += 1;
                return eq_result;
            }
        }

        // Check arithmetic.  A `Sat` is only provisional until the
        // stranded-bound re-homing below confirms no asserted constraint was
        // dropped from the live system (a slack whose defining row a pivot
        // consumed – see `ArithSolver::rehome_stranded_row_bounds`); the
        // loop re-checks whenever a re-homing moved something, so a model is
        // never accepted while it hides a re-homed constraint.
        for _round in 0..4 {
            let outcome = self.theories.arith().check();
            // The LIA combination pass's work (issue #140), read after the
            // check that may have run it.
            let (pairs, refutations) = self.theories.arith_ref().combination_stats();
            self.accounting.statistics.lia_combination_pairs = pairs;
            self.accounting.statistics.lia_combination_refutations = refutations;
            match outcome {
                Ok(result) => {
                    match result {
                        nixie_theories::TheoryCheckResult::Sat => {
                            // The check's internal branch-and-bound unwound its
                            // scopes AFTER accepting its leaf: the persisted
                            // pivots can leave the raw LP point outside bound
                            // windows.  Re-establish a feasible current
                            // assignment before anything reads values (the ite
                            // triangle propagation, the Nelson-Oppen model
                            // rounds, model printing); an infeasible live bound
                            // set is an honest conflict.
                            if let Some(conflict_terms) =
                                self.theories.arith().ensure_feasible_or_conflict()
                            {
                                let conflict = self.conflict_from_terms(&conflict_terms);
                                self.accounting.statistics.theory_conflicts += 1;
                                self.accounting.statistics.conflicts += 1;
                                if self.round.max_conflicts > 0
                                    && self.accounting.statistics.conflicts
                                        >= self.round.max_conflicts
                                {
                                    self.resource_exhausted = true;
                                    return TheoryCheckResult::Sat;
                                }
                                return conflict;
                            }
                            #[cfg(feature = "std")]
                            if aprop_census_enabled() {
                                aprop_tick(1);
                                self.aprop_census();
                            }
                            // Re-home and, if anything moved, re-run this check:
                            // the check's own pivots can strand a bound AFTER the
                            // pre-check re-homing, and an accepted `Sat` over a
                            // stranded constraint prints a model that violates
                            // the asserted atom (the QF_ANIA/sum10 invalid-model
                            // class).
                            if self.theories.arith().rehome_stranded_row_bounds() > 0
                                && _round + 1 < 4
                            {
                                continue;
                            }
                            // z3-style theory propagation: for every axiomatized
                            // `ite`-result term `t`, read its current arithmetic
                            // value `v`; if arithmetic provably fixes `t = v` (with
                            // an all-atom explanation), propagate the triangle's
                            // `le`/`ge` atoms.  The clause `(eq ∨ ¬le ∨ ¬ge)` then
                            // forces `eq`, EUF merges `t` with `v` using the `eq`
                            // atom (SAT-backed reason), and congruence closure
                            // collapses the nested chain – deterministically.
                            // Cost: O(#ite-terms) – one value lookup + at most one
                            // probe per term (only the constant it's assigned).
                            let mut theory_props: Vec<(Lit, SmallVec<[Lit; 8]>)> = Vec::new();
                            for &term in self.tables.ite_result_terms {
                                let Some(val) = self.theories.arith().value(term) else {
                                    continue;
                                };
                                let Some(v) = (if val.is_integer() { val.to_i64() } else { None })
                                else {
                                    continue;
                                };
                                let Some(&(le_var, ge_var)) = self.ite_const_axioms.get(&(term, v))
                                else {
                                    continue;
                                };
                                // Skip if both already assigned (avoids re-emitting
                                // a no-op Propagated on a fully-assigned trail).
                                if self.assigned_pol_of(le_var).is_some()
                                    && self.assigned_pol_of(ge_var).is_some()
                                {
                                    continue;
                                }
                                let Some(reasons) =
                                    self.theories.arith().fixed_to_const_reason(term, v)
                                else {
                                    continue;
                                };
                                let mut reason_lits: SmallVec<[Lit; 8]> = SmallVec::new();
                                let mut ok = true;
                                for &r in &reasons {
                                    match self.tables.term_to_var.get(&r) {
                                        Some(&var) if self.assigned_pol_of(var) == Some(true) => {
                                            reason_lits.push(Lit::pos(var));
                                        }
                                        _ => {
                                            ok = false;
                                            break;
                                        }
                                    }
                                }
                                if !ok {
                                    continue;
                                }
                                if self.assigned_pol_of(le_var).is_none() {
                                    theory_props.push((Lit::pos(le_var), reason_lits.clone()));
                                }
                                if self.assigned_pol_of(ge_var).is_none() {
                                    theory_props.push((Lit::pos(ge_var), reason_lits));
                                }
                            }
                            if !theory_props.is_empty() {
                                self.accounting.statistics.theory_propagations +=
                                    theory_props.len() as u64;
                                return TheoryCheckResult::Propagated(theory_props);
                            }
                            // Arithmetic is consistent, now check model-based theory combination
                            // This ensures that different theories agree on shared terms
                            return self.nelson_oppen_combine();
                        }
                        nixie_theories::TheoryCheckResult::Unsat(conflict_terms) => {
                            // Arithmetic conflict detected - convert to SAT conflict clause
                            #[cfg(feature = "std")]
                            if aprop_census_enabled() {
                                aprop_tick(2);
                            }
                            let conflict = self.conflict_from_terms(&conflict_terms);
                            self.accounting.statistics.theory_conflicts += 1;
                            self.accounting.statistics.conflicts += 1;

                            // Check conflict limit
                            if self.round.max_conflicts > 0
                                && self.accounting.statistics.conflicts >= self.round.max_conflicts
                            {
                                // Dropping a real arithmetic conflict at the limit:
                                // flag it so the solver reports Unknown, not Sat.
                                self.resource_exhausted = true;
                                return TheoryCheckResult::Sat; // Signal resource exhaustion
                            }

                            return conflict;
                        }
                        nixie_theories::TheoryCheckResult::Propagate(_) => {
                            // Propagations should be handled in on_assignment
                            return self.model_based_combination();
                        }
                        nixie_theories::TheoryCheckResult::Unknown => {
                            // The arithmetic solver could not decide this state
                            // (e.g. LIA branch-and-bound / LP budget exhausted).
                            // Returning a plain `Sat` here would fabricate a model
                            // the solver never verified – an unsound `Sat`.  Flag
                            // resource exhaustion so the owning solver answers
                            // `Unknown`, and stop the search by reporting Sat.
                            // ABSTENTION (nothing suppressed – see
                            // `abstention_exhausted`): the LIA branch-lemma
                            // channel may clear this via a re-solve round.
                            self.resource_exhausted = true;
                            self.abstention_exhausted = true;
                            return TheoryCheckResult::Sat;
                        }
                    }
                }
                Err(_error) => {
                    // Internal error in the arithmetic solver.  We have no verified
                    // model, so we must not claim `Sat`.  Flag resource exhaustion
                    // (→ solver answers `Unknown`) and stop the search.
                    self.resource_exhausted = true;
                    return TheoryCheckResult::Sat;
                }
            }
        }
        // Re-homing rounds exhausted with constraints still stranding: the
        // arithmetic verdict above cannot be trusted for a model.  Answer
        // honestly rather than accept it.
        self.resource_exhausted = true;
        TheoryCheckResult::Sat
    }

    /// Assert `term` with `is_positive` on every theory registered through
    /// [`Theory`](nixie_theories::Theory) alone that can handle it, in
    /// registration order. Verdicts are read like
    /// [`Self::check_registered_theories`]'s: a conflict is a conflict
    /// clause over the theory's terms, `Sat` moves on, anything else flags
    /// resource exhaustion.
    pub(crate) fn assert_registered(
        &mut self,
        term: TermId,
        is_positive: bool,
    ) -> Option<TheoryCheckResult> {
        use nixie_theories::TheoryCheckResult as TraitResult;
        for index in 0..self.theories.registered_count() {
            let theory = self
                .theories
                .registered_mut()
                .nth(index)
                .expect("index below the registered count");
            if !theory.can_handle(term) {
                continue;
            }
            let verdict = if is_positive {
                theory.assert_true(term)
            } else {
                theory.assert_false(term)
            };
            match verdict {
                Ok(TraitResult::Sat) => {}
                Ok(TraitResult::Unsat(terms)) => {
                    self.accounting.statistics.theory_conflicts += 1;
                    self.accounting.statistics.conflicts += 1;
                    return Some(self.conflict_from_terms(&terms));
                }
                Ok(TraitResult::Unknown | TraitResult::Propagate(_)) | Err(_) => {
                    self.resource_exhausted = true;
                    return Some(TheoryCheckResult::Sat);
                }
            }
        }
        None
    }

    /// The final check of every theory registered through
    /// [`Theory`](nixie_theories::Theory) alone, in registration order.
    ///
    /// A conflict over the theory's terms becomes a conflict clause through
    /// the same path every built-in theory's does
    /// ([`Self::conflict_from_terms`]). `Sat` moves on to the next theory.
    /// An `Unknown`, a propagation or an error is treated the way the
    /// built-in paths treat their own: the manager cannot vouch for the
    /// state, so it flags resource exhaustion and the owning solver answers
    /// `Unknown` – never a `Sat` the theory did not give.
    pub(crate) fn check_registered_theories(&mut self) -> Option<TheoryCheckResult> {
        use nixie_theories::TheoryCheckResult as TraitResult;
        // One borrow per theory: acting on a verdict (`conflict_from_terms`)
        // needs `&mut self`, which the registry's iterator would still hold.
        for index in 0..self.theories.registered_count() {
            let verdict = self
                .theories
                .registered_mut()
                .nth(index)
                .expect("index below the registered count")
                .check();
            match verdict {
                Ok(TraitResult::Sat) => {}
                Ok(TraitResult::Unsat(terms)) => {
                    self.accounting.statistics.theory_conflicts += 1;
                    self.accounting.statistics.conflicts += 1;
                    return Some(self.conflict_from_terms(&terms));
                }
                Ok(TraitResult::Unknown | TraitResult::Propagate(_)) | Err(_) => {
                    self.resource_exhausted = true;
                    return Some(TheoryCheckResult::Sat);
                }
            }
        }
        None
    }
}
