//! `ArithSolver`: the assert half of the implementation, split out of the parent
//! module so that file holds the struct, the configuration and construction only
//! (issue #64).

use super::*;

impl ArithSolver {
    /// The z3 `cheap_eq_on_nbase` fixed-table candidate set: term-backed
    /// columns pinned to a δ-free singleton bound (`fixed_terms`), and the
    /// adjacent same-value pairs among them (`fixed_same_value_pairs`).
    #[cfg(feature = "std")]
    pub(crate) fn fixed_pair_counts(&self, fixed_terms: &mut usize, fixed_pairs: &mut usize) {
        let mut fixed: Vec<(num_rational::BigRational, VarId)> = Vec::new();
        for (&_term, &var) in self.term_to_var.iter() {
            if let Some(v) = self.simplex.debug_fixed_value(var) {
                fixed.push((v, var));
            }
        }
        fixed.sort();
        *fixed_terms = fixed.len();
        *fixed_pairs = fixed.windows(2).filter(|w| w[0].0 == w[1].0).count();
    }

    /// Build the canonical [`RowKey`] for an assertion `Σ lhs·coef ~ rhs`.
    ///
    /// Canonical form: terms sorted by TermId with duplicate terms merged and
    /// zero coefficients dropped, constant `- rhs`, GCD-reduced (integer
    /// coefficients only), and – for equalities – sign-normalized so the
    /// first coefficient is positive (matching [`Self::normalize_expr`]).
    /// Comparison keys skip the sign step so the inequality direction is
    /// preserved (matching [`Self::normalize_ineq_expr`]).
    /// Negate every coefficient and the constant in place, returning
    /// `false` (with `terms` untouched) when any negation does not fit –
    /// the `i64::MIN`-numerator corner.  The un-flipped form is the SAME
    /// linear function, so skipping the flip loses only canonical-form
    /// sharing, never semantics; `row_key`'s sign normalization and
    /// `normalize_expr`'s use the same predicate so the key and the
    /// interned row stay consistent.
    pub(crate) fn try_flip_terms<T: Copy>(
        terms: &mut [(T, Rational64)],
        constant: &mut Rational64,
    ) -> bool {
        let mut flipped: Vec<Rational64> = Vec::with_capacity(terms.len());
        for (_, c) in terms.iter() {
            match checked_neg_r64(*c) {
                Some(n) => flipped.push(n),
                None => return false,
            }
        }
        let Some(nc) = checked_neg_r64(*constant) else {
            return false;
        };
        for ((_, c), n) in terms.iter_mut().zip(flipped) {
            *c = n;
        }
        *constant = nc;
        true
    }

    /// Re-establish a FEASIBLE, current assignment before model values are
    /// read after a `check()` that ended in `Sat`: the check's internal
    /// branch-and-bound unwinds its scopes AFTER accepting its leaf, and the
    /// persisted pivots can leave the raw LP point outside some bound
    /// windows – a stale or infeasible vector read by `value()` (for
    /// variables the accepted snapshot does not cover) publishes a model
    /// that violates asserted atoms.
    ///
    /// Returns `Some(conflict_terms)` when the live bound set is
    /// infeasible – the caller converts that into an honest conflict.
    pub fn ensure_feasible_or_conflict(&mut self) -> Option<Vec<TermId>> {
        if self.simplex.state_feasible() {
            return None;
        }
        match self.simplex.check() {
            Ok(()) => None,
            Err(reasons) => {
                let mut terms: Vec<TermId> = Vec::with_capacity(reasons.len());
                for r in reasons {
                    if let Some(&t) = self.reasons.get(r as usize) {
                        terms.push(t);
                    }
                }
                if terms.is_empty() {
                    terms.extend(self.full_unsat_core());
                }
                Some(terms)
            }
        }
    }

    /// Re-home stranded row bounds: a slack that once defined a row
    /// (`slack_forms`) but no longer does (`row_defines_var` false – a pivot
    /// consumed its defining row) while still carrying bounds leaves those
    /// bounds constraining a FREE-floating variable: the semantic constraint
    /// on the linear form is silently dropped from the live system, and a
    /// model accepted over that system violates the asserted atom (the
    /// QF_ANIA/sum10 invalid-model class, exposed once the per-final-check
    /// reset+replay – which re-homed every atom by re-assertion – was
    /// replaced by the restart rebuild).
    ///
    /// # Soundness gates (the item-69 false-`unsat` fix)
    ///
    /// The historical sweep re-interned the recorded form and copied the
    /// old slack's CURRENT bound values onto the fresh row (`copy_bounds`,
    /// since removed).  That copy was sound only under the assumption
    /// `fresh ≡ old`, which stranding breaks from BOTH ends:
    ///
    /// * **The fresh row is the form rendered through the CURRENT tableau,
    ///   not a copy of the old slack.**  After a pivot consumed the old
    ///   row, later rows may have been substituted through the old slack,
    ///   and the rendering can resolve the form as a MULTIPLE of the old
    ///   slack itself – the observed case rendered `form ≡ (20/7)·old`
    ///   while `old`'s live (propagated) pin said `old = 7/20`.  Copying
    ///   the pin value-for-value then asserted `(20/7)·old = 7/20` – a
    ///   constraint nobody ever derived – which crossed the sound
    ///   derivation `old = 7/20` and produced a SINGLETON conflict blaming
    ///   one Euclidean `div`/`mod` axiom, i.e. a learned unit `¬axiom` and
    ///   a false `unsat` (the seed-20261102 mixed-fuzz core,
    ///   `agent/memory/studies/assets/2026-09-18/`; the completion of study
    ///   item 70's decode – the rescale factor item 70 fingered was
    ///   dropped by exactly this value copy).  The re-intern itself is
    ///   sound (the fresh row is substitution-derived from live rows); only
    ///   carrying bound VALUES across the stranding boundary was not.
    ///
    /// * **Only the atom's OWN bound may be re-asserted.**  A bound is only
    ///   translatable to the fresh row when its justification is the
    ///   recorded atom itself, because the fresh row is that atom's form:
    ///   the atom's assertion is exactly `slack ∘ 0` on it, a value-free
    ///   statement.  A TIGHTER bound on the old slack (a propagated pin,
    ///   justified through rows that expressed the form via the old slack)
    ///   has both a value and a justification tied to the OLD variable's
    ///   coordinates; moving either fabricates.  If the atom's own bound is
    ///   not live on the old slack, the atom is not currently asserted and
    ///   re-asserting it would constrain the search with a dead literal.
    ///
    /// So the sweep now: (1) re-interns the recorded form (unchanged – the
    /// restoration IS load-bearing; the `parity_infeasibility` and
    /// `bnb_dead_leaf` regressions pin that even a slack still referenced
    /// by narrow rows can have its constraint dropped from the live LP);
    /// (2) re-asserts ONLY the atom's own `∘ 0` bound – scale-invariant,
    /// so it carries soundly onto any rescaled rendering – and only when a
    /// live bound on the old slack carries the recorded atom's reason (a
    /// dead atom is never re-imposed).  Returns how many constraints were
    /// re-homed; the caller re-checks feasibility when it is non-zero.
    ///
    /// Scope note: the re-homed bounds live at the CURRENT scope, while the
    /// stranded originals stay trailed at their own (possibly shallower)
    /// scopes.  A backtrack past the re-homing scope re-strands the
    /// constraint until the next call – callers must run this before every
    /// feasibility decision that can accept a model, which `final_check`
    /// does.
    pub fn rehome_stranded_row_bounds(&mut self) -> usize {
        let stranded: Vec<VarId> = self
            .slack_forms
            .keys()
            .copied()
            .filter(|&slack| {
                self.simplex.has_any_bound(slack) && !self.simplex.row_defines_var(slack)
            })
            .collect();
        let n = stranded.len();
        if n > 0 {
            tracing::debug!(target: "nixie_theories::arith", "[rehome] {n} stranded");
        }
        let mut rehomed = 0usize;
        for old in stranded {
            let Some(form) = self.slack_forms.get(&old).cloned() else {
                continue;
            };
            // Gate 1: still a column of a NARROW row – the bounds constrain
            // the system through that live equation; nothing to restore, and
            // a re-intern can fabricate (see the doc comment).  Wide-store
            // references do NOT count: the wide side table is invisible to
            // pivoting and LP feasibility, so a wide-referenced slack's
            // constraint is genuinely dropped and must be re-homed.
            // Gate: the atom's own bound must be live on the old slack.
            // A bound's reason ids stay mapped to their terms for as long
            // as the bound itself is live (bounds and reasons are undone by
            // the same pops), so a reason id resolving to the recorded
            // atom term is live – but a PINNED constant's id resolves to
            // the constant, and an EUF-explained equality between that
            // constant and a variable is tagged by the same term (its
            // smaller side).  Matching the term alone let a bound DERIVED
            // through the column's pin pass for the equality's assertion:
            // the sweep re-imposed `c = x` as the atom's own `= 0` bound
            // after the atom's scope had been popped and its justification
            // with it, and the crossing against the exact pins was a
            // conflict whose one non-tautological antecedent was a level
            // unit.  A pinned term never asserts a row, so its id is no
            // evidence of the atom; the equality itself needs no re-homing
            // – it is implied by the rows of the literals that justify it.
            let atom_live = |bounds: Option<&Bound>| -> Option<u32> {
                bounds?.all_reasons().find(|&r| {
                    self.reasons.get(r as usize).is_some_and(|&term| {
                        term == form.reason && !self.pinned_terms.contains(&term)
                    })
                })
            };
            let lo_atom = atom_live(self.simplex.get_lower(old));
            let hi_atom = atom_live(self.simplex.get_upper(old));
            let (want_lower, want_upper) = match form.dir {
                SlackDir::Le | SlackDir::Lt => (false, hi_atom.is_some()),
                SlackDir::Ge | SlackDir::Gt => (lo_atom.is_some(), false),
                SlackDir::Eq => (lo_atom.is_some(), hi_atom.is_some()),
            };
            if !want_lower && !want_upper {
                continue; // the atom's own assertion is not live: restore nothing
            }
            // Re-intern through the SAME path that built the row: the
            // strict dirs must not run the equality/inequality normalizer's
            // sign flip (it would reverse a strict bound's direction), so
            // they rebuild exactly `lhs - rhs` like the delta paths did.
            let fresh = if form.exact {
                // The row was interned EXACTLY (`-rhs` beyond width): the
                // narrow re-intern below would build `-rhs` with the
                // UNCHECKED negation and wrap to a different row.  Route
                // through the same exact path that built it.
                self.intern_exact_row(&form.lhs, form.rhs, form.dir, form.reason)
            } else {
                match form.dir {
                    SlackDir::Lt | SlackDir::Gt => {
                        let key = self.row_key(&form.lhs, form.rhs, false);
                        self.cached_row_slack_strict(
                            &key,
                            &form.lhs,
                            form.rhs,
                            form.dir,
                            form.reason,
                        )
                    }
                    SlackDir::Le | SlackDir::Ge | SlackDir::Eq => {
                        let key = self.row_key(&form.lhs, form.rhs, form.dir == SlackDir::Eq);
                        self.cached_row_slack(&key, &form.lhs, form.rhs, form.dir, form.reason)
                    }
                }
            };
            if fresh == old {
                continue;
            }
            // The re-asserted bound VALUE is exactly the atom's own `∘ 0`:
            // the fresh slack is the recorded form, so this says precisely
            // what the atom said when it was first asserted.  The reason id
            // is one already live for this atom (never a recycled id).  The
            // `if let`s keep that invariant structural: no arm can fire
            // without the matching live atom reason in hand.
            let mut moved = false;
            // Strict atoms re-assert STRICT zero bounds (`slack < 0` /
            // `slack > 0`, the delta encoding) – matching the original
            // assertion exactly, never a weakened `<= 0` / `>= 0`.
            // The WEAK side is never written (the item-76 discipline): a
            // live tighter bound on the fresh row SUBSUMES the atom's own
            // zero bound (both constrain the same variable), so keeping it
            // is sound and writing under it would silently drop a
            // constraint the propagated bound carried.
            let zero = DeltaRational::from_rational(Rational64::zero());
            if want_lower
                && let Some(id) = lo_atom
                && self.simplex.get_lower(fresh).is_none_or(|b| {
                    BoundValue::Narrow(zero).cmp_value(&b.value) != core::cmp::Ordering::Less
                })
            {
                match form.dir {
                    SlackDir::Gt => self.simplex.set_strict_lower(fresh, Rational64::zero(), id),
                    _ => self.simplex.set_lower(fresh, Rational64::zero(), id),
                }
                moved = true;
            }
            if want_upper
                && let Some(id) = hi_atom
                && self.simplex.get_upper(fresh).is_none_or(|b| {
                    BoundValue::Narrow(zero).cmp_value(&b.value) != core::cmp::Ordering::Greater
                })
            {
                match form.dir {
                    SlackDir::Lt => self.simplex.set_strict_upper(fresh, Rational64::zero(), id),
                    _ => self.simplex.set_upper(fresh, Rational64::zero(), id),
                }
                moved = true;
            }
            if moved {
                rehomed += 1;
            }
        }
        rehomed
    }

    /// Assert: lhs <= rhs
    pub fn assert_le(&mut self, lhs: &[(TermId, Rational64)], rhs: Rational64, reason: TermId) {
        // `-rhs` beyond `Rational64` (the `i64::MIN` corner): the row is
        // interned EXACTLY (rescaled into width or captured in the wide
        // store) instead of declined – the constraint is represented, not
        // dropped (the wide-LP build retiring the sticky decline).
        if checked_neg_r64(rhs).is_none() {
            let slack = self.intern_exact_row(lhs, rhs, SlackDir::Le, reason);
            let reason_id = self.add_reason(reason);
            self.simplex.set_upper(slack, Rational64::zero(), reason_id);
            return;
        }
        // Re-assertion of an atom this search already resolved: replay the
        // memoized row (no key rebuild, no canonical-form pass).
        if let Some((slack, single)) = self.atom_slack_hit(AssertKind::Le, lhs, rhs, reason) {
            let reason_id = self.add_reason(reason);
            self.simplex.set_upper(slack, Rational64::zero(), reason_id);
            if let Some((var, coef)) = single {
                tracing::debug!("[asrt] Le n_terms={} reason={reason:?}", lhs.len());

                self.record_prop_bound(var, coef, rhs, PropCmp::Le, reason);
            }
            return;
        }
        // Single-term detection must be a COUNT, not a two-state latch:
        // the previous `None => Some, Some(_) => None` form re-armed on the
        // THIRD term (state `None` again after the second), so any 3+-term
        // atom recorded a spurious single-variable bound on its LAST term,
        // justified by the whole multi-term atom – the invalid-clause
        // generator behind the convert-family false `unsat` (difference
        // logic never fired it: DL atoms are 2-term).
        let mut n_nonzero = 0usize;
        let mut first: Option<(VarId, Rational64)> = None;
        for (term, coef) in lhs {
            let var = self.intern(*term);
            if !coef.is_zero() {
                n_nonzero += 1;
                if first.is_none() {
                    first = Some((var, *coef));
                }
            }
        }
        let single = if n_nonzero == 1 { first } else { None };

        let reason_id = self.add_reason(reason);
        // One shared, interned row per linear form; the assertion itself is
        // just the bound `slack <= 0` on it.
        let key = self.row_key(lhs, rhs, false);
        let slack = self.cached_row_slack(&key, lhs, rhs, SlackDir::Le, reason);
        self.atom_slack_record(AssertKind::Le, lhs, rhs, reason, slack, single);
        self.simplex.set_upper(slack, Rational64::zero(), reason_id);
        if let Some((var, coef)) = single {
            tracing::debug!("[asrt] Le n_terms={} reason={reason:?}", lhs.len());

            self.record_prop_bound(var, coef, rhs, PropCmp::Le, reason);
        }
    }

    /// Assert: lhs >= rhs
    pub fn assert_ge(&mut self, lhs: &[(TermId, Rational64)], rhs: Rational64, reason: TermId) {
        // `-rhs` beyond `Rational64`: exact intern (see `assert_le`).
        if checked_neg_r64(rhs).is_none() {
            let slack = self.intern_exact_row(lhs, rhs, SlackDir::Ge, reason);
            let reason_id = self.add_reason(reason);
            self.simplex.set_lower(slack, Rational64::zero(), reason_id);
            return;
        }
        // Re-assertion fast path (see `assert_le`).
        if let Some((slack, single)) = self.atom_slack_hit(AssertKind::Ge, lhs, rhs, reason) {
            let reason_id = self.add_reason(reason);
            self.simplex.set_lower(slack, Rational64::zero(), reason_id);
            if let Some((var, coef)) = single {
                tracing::debug!("[asrt] Ge n_terms={} reason={reason:?}", lhs.len());

                self.record_prop_bound(var, coef, rhs, PropCmp::Ge, reason);
            }
            return;
        }
        // Single-term detection must be a COUNT, not a two-state latch:
        // the previous `None => Some, Some(_) => None` form re-armed on the
        // THIRD term (state `None` again after the second), so any 3+-term
        // atom recorded a spurious single-variable bound on its LAST term,
        // justified by the whole multi-term atom – the invalid-clause
        // generator behind the convert-family false `unsat` (difference
        // logic never fired it: DL atoms are 2-term).
        let mut n_nonzero = 0usize;
        let mut first: Option<(VarId, Rational64)> = None;
        for (term, coef) in lhs {
            let var = self.intern(*term);
            if !coef.is_zero() {
                n_nonzero += 1;
                if first.is_none() {
                    first = Some((var, *coef));
                }
            }
        }
        let single = if n_nonzero == 1 { first } else { None };

        let reason_id = self.add_reason(reason);
        let key = self.row_key(lhs, rhs, false);
        let slack = self.cached_row_slack(&key, lhs, rhs, SlackDir::Ge, reason);
        self.atom_slack_record(AssertKind::Ge, lhs, rhs, reason, slack, single);
        self.simplex.set_lower(slack, Rational64::zero(), reason_id);
        if let Some((var, coef)) = single {
            tracing::debug!("[asrt] Ge n_terms={} reason={reason:?}", lhs.len());

            self.record_prop_bound(var, coef, rhs, PropCmp::Ge, reason);
        }
    }

    /// Assert: lhs = rhs
    ///
    /// For integer arithmetic (LIA), checks GCD-based infeasibility:
    /// If all coefficients share a common GCD that doesn't divide the RHS,
    /// the constraint is infeasible over integers.
    ///
    /// Example: 2x + 2y = 7 is infeasible because gcd(2,2) = 2 doesn't divide 7.
    pub fn assert_eq(&mut self, lhs: &[(TermId, Rational64)], rhs: Rational64, reason: TermId) {
        // `-rhs` beyond `Rational64`: exact intern (see `assert_le`).  The
        // narrow-only GCD/Diophantine bookkeeping below is SKIPPED for the
        // exact row (its `i64` coefficient/constant reads would wrap);
        // those feeds are optimizations – the LP refutes the same
        // constraints through the interned row.
        if checked_neg_r64(rhs).is_none() {
            let slack = self.intern_exact_row(lhs, rhs, SlackDir::Eq, reason);
            let reason_id = self.add_reason(reason);
            self.simplex.set_lower(slack, Rational64::zero(), reason_id);
            self.simplex.set_upper(slack, Rational64::zero(), reason_id);
            return;
        }
        // Compute the row key up front: the LIA Diophantine bookkeeping below
        // is only performed for the FIRST assertion of this linear form at
        // the current scope (re-assertions set the same bounds again and
        // would otherwise duplicate `int_equalities` entries).
        let lia_key = self.row_key(lhs, rhs, true);
        // Diophantine bookkeeping: record on every assertion, exactly like
        // the pre-row-cache code (duplicate entries are harmless – the
        // feasibility check is memoized over the list).  Do NOT gate on
        // row-cache presence: with scoped rows, a pop removes the row (and
        // the ArithSolver cache entry goes stale) while `int_equalities` was
        // truncated by the same pop, so the next assertion must re-record.
        let lia_is_new = true;
        let vars: Vec<(VarId, Rational64)> = lhs
            .iter()
            .map(|&(term, coef)| (self.intern(term), coef))
            .collect();
        let expr = LinExpr::from_terms(vars, -rhs);

        // For LIA, check GCD-based infeasibility BEFORE normalization
        // (normalization divides by GCD, which would lose the infeasibility signal).
        // Only for the first assertion of this form at this scope: a
        // re-assertion's contradictory bounds are already live.
        //
        // The guard is PER-ROW, not per-mode: the row's reasoning (GCD
        // divisibility, "integral lhs ≠ fractional rhs ⇒ infeasible") needs
        // every coefficient integral AND every variable known-integer.  In
        // mixed mode a row over `Real` variables satisfies neither, and
        // applying the integer argument to it would fabricate infeasibility
        // that does not exist (`0.5·y = 1.2` has the solution `y = 2.4`).
        let row_integer = self.is_integer()
            && expr
                .terms
                .iter()
                .all(|&(v, c)| c.denom() == &1 && self.int_vars.contains(&v));
        if row_integer && lia_is_new {
            // Extract integer coefficients
            let coeffs: Vec<i64> = expr
                .terms
                .iter()
                .filter_map(|(_, c)| {
                    if c.denom() == &1 {
                        Some(*c.numer())
                    } else {
                        None
                    }
                })
                .collect();

            // Extract the constant (which is -rhs in expr = 0 form)
            let const_term = if expr.constant.denom() == &1 {
                -*expr.constant.numer()
            } else {
                // Non-integer constant in equality - infeasible for integers.
                // Attribute the contradiction to the actual assertion that
                // caused it (not a hardcoded/arbitrary reason id), so the
                // resulting unsat core cites the real culprit.
                //
                // An EMPTY row (`0 = c`, `c` fractional – every coefficient
                // cancelled, e.g. `xr - xr` under a `/`-linearization) has
                // no variable to plant the crossed bounds on: it used to
                // plant NOTHING and silently DROP the equality, leaving the
                // atom a free Boolean and reporting `sat` for `0 = 5/3`.
                // A var-free infeasible row gets a fresh witness variable
                // instead – the crossed bounds `[1, 0]` refute regardless.
                let reason_id = self.add_reason(reason);
                let victim = expr
                    .terms
                    .first()
                    .map(|&(v, _)| v)
                    .unwrap_or_else(|| self.simplex.new_var());
                self.simplex
                    .set_lower(victim, Rational64::from_integer(1), reason_id);
                self.simplex
                    .set_upper(victim, Rational64::from_integer(0), reason_id);
                return;
            };

            // Check GCD infeasibility if all coefficients are integers
            if !coeffs.is_empty() && coeffs.len() == expr.terms.len() {
                // Compute GCD of all coefficients – on the RAW form, so the
                // divisibility test below sees the original magnitudes.
                let g = coeffs.iter().fold(0i64, |acc, &c| gcd_i64(acc, c.abs()));

                // Record the integer equality (sum a_i·x_i = const_term),
                // rescaled by gcd(coefficients ∪ {rhs}) so the Hermite view
                // gets minimal magnitudes: a scaled `gap` system (all
                // constants multiples of 10⁹) is recorded as its small-integer
                // core instead of tripping the 2⁴⁰ `i128` magnitude guard.
                // The division is exact and the factor is positive, so the
                // integer solution set – and the infeasibility lineage the
                // Hermite solve reports – is unchanged.
                let mut scale_g = g;
                if scale_g > 1 {
                    // `checked_abs`: `i64::MIN` has no magnitude; keep the raw
                    // form for that pathological case (recording is still
                    // exact, just not minimal).
                    if let Some(rhs_abs) = const_term.checked_abs() {
                        scale_g = gcd_i64(scale_g, rhs_abs);
                    }
                }
                let eq_terms: Vec<(VarId, i64)> = expr
                    .terms
                    .iter()
                    .map(|&(v, c)| {
                        let n = *c.numer();
                        if scale_g > 1 {
                            (v, n / scale_g)
                        } else {
                            (v, n)
                        }
                    })
                    .collect();
                let eq_rhs = if scale_g > 1 {
                    const_term / scale_g
                } else {
                    const_term
                };
                self.int_equalities.push(IntEquation {
                    terms: eq_terms,
                    rhs: eq_rhs,
                    reason,
                });
                // A new equality changes the Diophantine system → invalidate
                // the cached feasibility verdict.
                self.int_eq_verdict_cache = None;

                if g > 0 && const_term % g != 0 {
                    // GCD infeasibility detected!
                    // Add contradictory constraints: x >= 1 and x <= 0,
                    // attributed to the actual equality assertion that
                    // caused the contradiction (not a hardcoded reason id)
                    // so `check()`'s unsat core cites the real culprit
                    // instead of whatever the first reason ever added
                    // happened to be.
                    let reason_id = self.add_reason(reason);
                    // Empty-row GCD infeasibility needs a witness variable
                    // too (see the fractional-constant branch above).
                    let victim = expr
                        .terms
                        .first()
                        .map(|&(v, _)| v)
                        .unwrap_or_else(|| self.simplex.new_var());
                    self.simplex
                        .set_lower(victim, Rational64::from_integer(1), reason_id);
                    self.simplex
                        .set_upper(victim, Rational64::from_integer(0), reason_id);
                    return;
                }
            }
        }

        // One shared, interned row per linear form; the equality is the two
        // bounds `slack <= 0` and `slack >= 0` on it.
        let reason_id = self.add_reason(reason);
        let slack = self.cached_row_slack(&lia_key, lhs, rhs, SlackDir::Eq, reason);
        // A pin's WEAK side is never written (the item-76 discipline): a
        // live tighter bound on either side means the equality CONFLICTS
        // with it, and the tighter write of the pair has already recorded
        // that crossing.  Writing the weak side over the live tighter
        // bound would silently drop a constraint the old bound carried;
        // a skipped write leaves the crossed pair for the crossing scan.
        if self.simplex.get_lower(slack).is_none_or(|b| {
            BoundValue::Narrow(DeltaRational::from_rational(Rational64::zero())).cmp_value(&b.value)
                != core::cmp::Ordering::Less
        }) {
            self.simplex.set_lower(slack, Rational64::zero(), reason_id);
        }
        if self.simplex.get_upper(slack).is_none_or(|b| {
            BoundValue::Narrow(DeltaRational::from_rational(Rational64::zero())).cmp_value(&b.value)
                != core::cmp::Ordering::Greater
        }) {
            self.simplex.set_upper(slack, Rational64::zero(), reason_id);
        }
        // NOTE: no `record_prop_bound` here.  An equality's single-variable
        // constant bound is only sound for propagation when it is a GENUINE
        // `var = constant` (a plain variable directly equated to a numeric
        // constant).  Equalities reached through EUF congruence – or whose
        // linear parse dropped a non-constant operand – would record a bound
        // whose single-atom reason is insufficient (the real justification is
        // an equality chain the prop tracker does not see), yielding unsound
        // propagation.  Genuine `var = const` equalities are recorded by the
        // caller ([`Self::note_fixed_var`]) which can distinguish them.
    }

    /// Assert: lhs < rhs (strict inequality)
    /// For LRA, uses infinitesimals: lhs <= rhs - δ
    /// For LIA, transforms to: lhs <= rhs - 1 (since no integer exists between k and k+1)
    pub fn assert_lt(&mut self, lhs: &[(TermId, Rational64)], rhs: Rational64, reason: TermId) {
        // `-rhs` beyond `Rational64`: exact intern (see `assert_le`), with
        // the STRICT delta bound on the slack (the row-level `∘ 0`
        // encoding is what carries strictness at any width).
        if checked_neg_r64(rhs).is_none() {
            let slack = self.intern_exact_row(lhs, rhs, SlackDir::Lt, reason);
            let reason_id = self.add_reason(reason);
            self.simplex
                .set_strict_upper(slack, Rational64::zero(), reason_id);
            return;
        }
        // For an INTEGRAL row, x < k is equivalent to x <= k - 1
        // because there is no integer strictly between k-1 and k.
        //
        // Per-row, not per-mode: the tightening `k-1` is exact only when the
        // row takes integer values AND `k` itself is an integer.  A
        // fractional `k` would tighten too far (integral `x < 5/2` admits
        // `x = 2`, but `x <= 3/2` does not), and a row over `Real`
        // variables has no integer gap at all.  Both fall through to the
        // delta-rational path, which is exact for reals and integers alike.
        //
        // The shift itself is CHECKED: at `k = i64::MAX` the `k+1`/`k-1`
        // used to overflow – a debug panic, and in release a SILENT WRAP to
        // `i64::MIN`, turning `x < i64::MAX` into a different constraint
        // than the one asserted.  An unshiftable bound falls through to the
        // delta path, which represents the strict bound exactly.
        if rhs.denom() == &1
            && self.lhs_is_integral(lhs)
            && let Some(shifted) = rhs.checked_sub(&Rational64::one())
        {
            // Transform: lhs < rhs becomes lhs <= rhs - 1
            self.assert_le(lhs, shifted, reason);
            return;
        }

        // Re-assertion fast path (see `assert_le`; the strict row).
        if let Some((slack, single)) =
            self.atom_slack_hit(AssertKind::StrictUpper, lhs, rhs, reason)
        {
            let reason_id = self.add_reason(reason);
            self.simplex
                .set_strict_upper(slack, Rational64::zero(), reason_id);
            if let Some((var, coef)) = single {
                tracing::debug!("[asrt] Lt n_terms={} reason={reason:?}", lhs.len());

                self.record_prop_bound(var, coef, rhs, PropCmp::Lt, reason);
            }
            return;
        }

        // For reals, use delta-rationals: `lhs < rhs` is the strict upper
        // bound `slack < 0` on the interned row for `lhs - rhs`.
        //
        // Note: no `normalize_expr` here (it may negate the expression to
        // make the first coefficient positive, flipping the strict
        // inequality's direction); the row key therefore also uses the
        // direction-preserving comparison canonicalization.
        // Single-term detection must be a COUNT, not a two-state latch:
        // the previous `None => Some, Some(_) => None` form re-armed on the
        // THIRD term (state `None` again after the second), so any 3+-term
        // atom recorded a spurious single-variable bound on its LAST term,
        // justified by the whole multi-term atom – the invalid-clause
        // generator behind the convert-family false `unsat` (difference
        // logic never fired it: DL atoms are 2-term).
        let mut n_nonzero = 0usize;
        let mut first: Option<(VarId, Rational64)> = None;
        for (term, coef) in lhs {
            let var = self.intern(*term);
            let _ = var;
            if !coef.is_zero() {
                n_nonzero += 1;
                if first.is_none() {
                    first = Some((var, *coef));
                }
            }
        }
        let single = if n_nonzero == 1 { first } else { None };

        let reason_id = self.add_reason(reason);
        let key = self.row_key(lhs, rhs, false);
        let slack = self.cached_row_slack_strict(&key, lhs, rhs, SlackDir::Lt, reason);
        self.atom_slack_record(AssertKind::StrictUpper, lhs, rhs, reason, slack, single);
        self.simplex
            .set_strict_upper(slack, Rational64::zero(), reason_id);
        if let Some((var, coef)) = single {
            tracing::debug!("[asrt] Lt n_terms={} reason={reason:?}", lhs.len());

            self.record_prop_bound(var, coef, rhs, PropCmp::Lt, reason);
        }
    }

    /// Assert: lhs > rhs (strict inequality)
    /// For LRA, uses infinitesimals: lhs >= rhs + δ
    /// For LIA, transforms to: lhs >= rhs + 1 (since no integer exists between k and k+1)
    pub fn assert_gt(&mut self, lhs: &[(TermId, Rational64)], rhs: Rational64, reason: TermId) {
        // `-rhs` beyond `Rational64`: exact intern (see `assert_lt`).
        if checked_neg_r64(rhs).is_none() {
            let slack = self.intern_exact_row(lhs, rhs, SlackDir::Gt, reason);
            let reason_id = self.add_reason(reason);
            self.simplex
                .set_strict_lower(slack, Rational64::zero(), reason_id);
            return;
        }
        // For an INTEGRAL row, x > k is equivalent to x >= k + 1 (same
        // per-row conditions and CHECKED shift as `assert_lt`; see the
        // soundness note there – at `k = i64::MAX` the unchecked `k+1`
        // wrapped to `i64::MIN` in release).
        if rhs.denom() == &1
            && self.lhs_is_integral(lhs)
            && let Some(shifted) = rhs.checked_add(&Rational64::one())
        {
            // Transform: lhs > rhs becomes lhs >= rhs + 1
            self.assert_ge(lhs, shifted, reason);
            return;
        }

        // Re-assertion fast path (see `assert_le`; the strict row).
        if let Some((slack, single)) =
            self.atom_slack_hit(AssertKind::StrictLower, lhs, rhs, reason)
        {
            let reason_id = self.add_reason(reason);
            self.simplex
                .set_strict_lower(slack, Rational64::zero(), reason_id);
            if let Some((var, coef)) = single {
                tracing::debug!("[asrt] Gt n_terms={} reason={reason:?}", lhs.len());

                self.record_prop_bound(var, coef, rhs, PropCmp::Gt, reason);
            }
            return;
        }

        // For reals, use delta-rationals: `lhs > rhs` is the strict lower
        // bound `slack > 0` on the interned row for `lhs - rhs` (the SAME
        // row `assert_le` interns, so both polarities share it).
        // Single-term detection must be a COUNT, not a two-state latch:
        // the previous `None => Some, Some(_) => None` form re-armed on the
        // THIRD term (state `None` again after the second), so any 3+-term
        // atom recorded a spurious single-variable bound on its LAST term,
        // justified by the whole multi-term atom – the invalid-clause
        // generator behind the convert-family false `unsat` (difference
        // logic never fired it: DL atoms are 2-term).
        let mut n_nonzero = 0usize;
        let mut first: Option<(VarId, Rational64)> = None;
        for (term, coef) in lhs {
            let var = self.intern(*term);
            let _ = var;
            if !coef.is_zero() {
                n_nonzero += 1;
                if first.is_none() {
                    first = Some((var, *coef));
                }
            }
        }
        let single = if n_nonzero == 1 { first } else { None };

        let reason_id = self.add_reason(reason);
        let key = self.row_key(lhs, rhs, false);
        let slack = self.cached_row_slack_strict(&key, lhs, rhs, SlackDir::Gt, reason);
        self.atom_slack_record(AssertKind::StrictLower, lhs, rhs, reason, slack, single);
        self.simplex
            .set_strict_lower(slack, Rational64::zero(), reason_id);
        if let Some((var, coef)) = single {
            tracing::debug!("[asrt] Gt n_terms={} reason={reason:?}", lhs.len());

            self.record_prop_bound(var, coef, rhs, PropCmp::Gt, reason);
        }
    }

    /// Status of the equality `a = b` from arithmetic's current bounds.
    /// Covers the `equalsConstant` / point-bounded case.  Individually
    /// classifies 0/14637 on pete2 (IDL terms are difference-linked, not
    /// point-fixed), but may compound on the chain as a cheap pre-filter
    /// for the care graph.
    pub fn equality_status(&self, a: TermId, b: TermId) -> ArithEqualityStatus {
        let (Some(va), Some(vb)) = (
            self.term_to_var.get(&a).copied(),
            self.term_to_var.get(&b).copied(),
        ) else {
            return ArithEqualityStatus::Unknown;
        };
        let fa = fixed_value(self.simplex.get_lower(va), self.simplex.get_upper(va));
        let fb = fixed_value(self.simplex.get_lower(vb), self.simplex.get_upper(vb));
        match (fa, fb) {
            (Some(x), Some(y)) if x == y => ArithEqualityStatus::EntailedEqual,
            (Some(_), Some(_)) => ArithEqualityStatus::EntailedDisequal,
            _ => ArithEqualityStatus::Unknown,
        }
    }

    /// Every term the arithmetic solver has internalised (interface / shared).
    pub fn interface_terms(&self) -> &[TermId] {
        &self.var_to_term
    }

    /// Soundly determine whether `term = const_value` is *entailed* by the
    /// current arithmetic assignment, and if so return an all-atom reason
    /// (the SAT atoms whose assertion forces the equality).
    ///
    /// Implemented as two infeasibility probes on a scratch simplex scope:
    /// `term >= const_value` holds iff `term < const_value` is infeasible, and
    /// `term <= const_value` holds iff `term > const_value` is infeasible.  The
    /// reason is the union of the two Farkas certificates, with the probe's own
    /// marker reason excluded.  When both hold with no collected reasons, the
    /// equality is entailed by the empty set (level-0 facts) and the full
    /// unsat-core is returned instead.
    ///
    /// Used by the z3-style `final_check` theory propagation to justify the
    /// triangle `le`/`ge` atoms deterministically.
    pub fn fixed_to_const_reason(&mut self, term: TermId, const_value: i64) -> Option<Vec<TermId>> {
        let &var = self.term_to_var.get(&term)?;
        let cv = Rational64::from_integer(const_value);
        // `x < cv` probe row needs `-cv`: at `cv = i64::MIN` the negation
        // does not fit – decline (None = no reason derived, always sound).
        checked_neg_r64(cv)?;
        let base = self.reasons.len();
        let mut collected: Vec<TermId> = Vec::new();
        // term < const_value infeasible  ⟺  term >= const_value entailed.
        let ge_entailed = {
            self.simplex.push();
            let marker = self.add_reason(term);
            let mut e = LinExpr::new();
            e.add_term(var, Rational64::one());
            e.add_constant(-cv);
            self.simplex.add_strict_lt(e, marker);
            let r = match self.simplex.check() {
                Ok(()) => false,
                Err(reasons) => {
                    for &rid in &reasons {
                        if rid != marker
                            && let Some(&t) = self.reasons.get(rid as usize)
                        {
                            collected.push(t);
                        }
                    }
                    true
                }
            };
            self.simplex.pop();
            r
        };
        if !ge_entailed {
            self.reasons.truncate(base);
            self.reason_counter = base as u32;
            return None;
        }
        // term > const_value infeasible  ⟺  term <= const_value entailed.
        let le_entailed = {
            self.simplex.push();
            let marker = self.add_reason(term);
            let mut e = LinExpr::new();
            e.add_term(var, -Rational64::one());
            e.add_constant(cv);
            self.simplex.add_strict_lt(e, marker);
            let r = match self.simplex.check() {
                Ok(()) => false,
                Err(reasons) => {
                    for &rid in &reasons {
                        if rid != marker
                            && let Some(&t) = self.reasons.get(rid as usize)
                        {
                            collected.push(t);
                        }
                    }
                    true
                }
            };
            self.simplex.pop();
            r
        };
        self.reasons.truncate(base);
        self.reason_counter = base as u32;
        if !le_entailed {
            return None;
        }
        collected.sort_unstable();
        collected.dedup();
        if collected.is_empty() {
            return Some(self.full_unsat_core());
        }
        Some(collected)
    }
}
