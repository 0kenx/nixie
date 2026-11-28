//! `ArithSolver`: the propagate half of the implementation, split out of the
//! parent module so that file holds the struct, the configuration and
//! construction only (issue #64).

use super::*;

impl ArithSolver {
    /// Read-only yield census for the z3-shaped LP bound propagation
    /// (`NIXIE_APROP_CENSUS`; the SAT-side half – "is the forced atom
    /// unassigned / already assigned this way?" – is
    /// `TheoryManager::aprop_census`): one pass of
    /// [`Self::implied_atom_polarities`] plus the bookkeeping that says how
    /// much of the atom table it could see.
    #[cfg(feature = "std")]
    pub fn debug_implied_atom_polarities(&mut self) -> ApropCensus {
        let mut census = ApropCensus {
            forms: self.slack_forms.len(),
            ..ApropCensus::default()
        };
        for (&slack, form) in self.slack_forms.iter() {
            if form.exact || form.dir == SlackDir::Eq {
                census.skipped_exact_or_eq += 1;
            } else if self.simplex.row_defines_var(slack) {
                census.basic_live += 1;
            } else {
                census.not_basic += 1;
            }
        }
        let implied = self.implied_atom_polarities();
        census.derivable = implied.len();
        for imp in &implied {
            census
                .forced
                .push((imp.reason, imp.form_pol, imp.form_le_side));
            if imp.form_pol {
                census.implied_pos += 1;
            } else {
                census.implied_neg += 1;
            }
        }
        self.fixed_pair_counts(&mut census.fixed_terms, &mut census.fixed_same_value_pairs);
        census
    }

    /// Row-driven atom propagation, theory half (z3
    /// `lar_solver::propagate_bounds_for_touched_rows` +
    /// `calculate_implied_bounds_for_row`'s bound on the row's basic): for
    /// every inequality atom row whose slack is BASIC with a live narrow row,
    /// derive the row's interval from the current bound store and report each
    /// atom polarity the interval forces – the recorded form's own polarity
    /// when its `slack ∘ 0` bound is entailed, its negation when the strict
    /// opposite is – with the terms of every bound the derivation consumed.
    /// Pure interval arithmetic over bounds the asserted atoms (and earlier
    /// bound derivations, through `all_reasons`) already imply: sound
    /// without an LP solve and valid at any assignment depth. Nothing is
    /// stored; the LP state is untouched.
    ///
    /// The caller owns the remaining z3 halves: "is the atom still
    /// unassigned" (`bound_is_interesting`), the polarity translation through
    /// the atom's type, and the explanation clause.
    pub fn implied_atom_polarities(&mut self) -> Vec<ImpliedAtom> {
        let mut out: Vec<ImpliedAtom> = Vec::new();
        self.refresh_single_term_index();
        for &slack in self.slack_forms.keys() {
            self.implied_for_row(slack, &mut out);
        }
        out
    }

    /// Start the touched-row tracking behind
    /// [`Self::drain_implied_atom_polarities`] (idempotent).
    pub fn enable_row_propagation_tracking(&mut self) {
        self.simplex.set_aprop_tracking(true);
    }

    /// [`Self::implied_atom_polarities`] restricted to the rows a bound
    /// write has touched since the previous drain (z3
    /// `propagate_bounds_for_touched_rows`): the cost-faithful form. A row
    /// consumed by a pivot leaves the set with its bounds still stale-marked
    /// until a write re-marks it – completeness only.
    pub fn drain_implied_atom_polarities(&mut self, out: &mut Vec<ImpliedAtom>) {
        out.clear();
        self.refresh_single_term_index();
        while let Some(basic) = self.simplex.take_dirty_row() {
            self.implied_for_row(basic, out);
        }
    }

    /// Oracle for one forced polarity (`NIXIE_APROP_ROW_VERIFY`): re-prove it
    /// with the LP itself – push a scratch scope, assert the form's OPPOSITE
    /// `∘ 0` bound on its own slack, and require the simplex to report
    /// infeasibility. `false` means the propagation had no LP justification.
    /// The scratch scope is popped; pivots it caused persist (any basis
    /// spanning the row space is valid), so an oracle run is a different
    /// trajectory from an un-oracled one. The LP sees simplex bounds only –
    /// a tracker-only antecedent makes this probe weaker than the clause.
    pub fn verify_implied(&mut self, imp: &ImpliedAtom) -> bool {
        self.simplex.push();
        let zero = Rational64::zero();
        let slack = imp.slack;
        if imp.form_pol {
            // The form holds: its strict negation must be infeasible.
            if imp.form_le_side {
                self.simplex.set_strict_lower(slack, zero, BRANCH_REASON);
            } else {
                self.simplex.set_strict_upper(slack, zero, BRANCH_REASON);
            }
        } else if imp.form_le_side {
            self.simplex.set_upper(slack, zero, BRANCH_REASON);
        } else {
            self.simplex.set_lower(slack, zero, BRANCH_REASON);
        }
        let infeasible = self.simplex.check().is_err();
        self.simplex.pop();
        infeasible
    }

    /// One row's contribution to [`Self::implied_atom_polarities`]: the
    /// interval of the row defining `slack` (when `slack` is basic with a
    /// live narrow row) and the polarities of the recorded form it forces.
    pub(crate) fn implied_for_row(&self, slack: VarId, out: &mut Vec<ImpliedAtom>) {
        let Some(form) = self.slack_forms.get(&slack) else {
            return;
        };
        if form.exact {
            return;
        }
        if form.dir == SlackDir::Eq {
            self.implied_from_eq_pin(slack, form, out);
            return;
        }
        let Some(row) = self.simplex.defining_row(slack) else {
            return;
        };
        let lo = self.derive_bound_with_reasons(&row, true);
        let hi = self.derive_bound_with_reasons(&row, false);
        // δ-ordering predicates on a derived bound `real + delta·δ`.
        let le_zero = |v: &DeltaRational| {
            v.real < Rational64::zero() || (v.real.is_zero() && v.delta <= Rational64::zero())
        };
        let lt_zero = |v: &DeltaRational| {
            v.real < Rational64::zero() || (v.real.is_zero() && v.delta < Rational64::zero())
        };
        let ge_zero = |v: &DeltaRational| {
            v.real > Rational64::zero() || (v.real.is_zero() && v.delta >= Rational64::zero())
        };
        let gt_zero = |v: &DeltaRational| {
            v.real > Rational64::zero() || (v.real.is_zero() && v.delta > Rational64::zero())
        };
        let le_side = matches!(form.dir, SlackDir::Le | SlackDir::Lt);
        // (form-true test over the forcing side, form-false test over the other).
        let (pos, neg) = match form.dir {
            // form `lhs <= rhs'`: true iff `slack <= 0`; false iff `slack > 0`.
            SlackDir::Le => (
                hi.as_ref().filter(|(v, _)| le_zero(v)),
                lo.as_ref().filter(|(v, _)| gt_zero(v)),
            ),
            // form `lhs >= rhs'`: true iff `slack >= 0`; false iff `slack < 0`.
            SlackDir::Ge => (
                lo.as_ref().filter(|(v, _)| ge_zero(v)),
                hi.as_ref().filter(|(v, _)| lt_zero(v)),
            ),
            // form `lhs < rhs'`: true iff `slack < 0`; false iff `slack >= 0`.
            SlackDir::Lt => (
                hi.as_ref().filter(|(v, _)| lt_zero(v)),
                lo.as_ref().filter(|(v, _)| ge_zero(v)),
            ),
            // form `lhs > rhs'`: true iff `slack > 0`; false iff `slack <= 0`.
            SlackDir::Gt => (
                lo.as_ref().filter(|(v, _)| gt_zero(v)),
                hi.as_ref().filter(|(v, _)| le_zero(v)),
            ),
            SlackDir::Eq => return,
        };
        let mut push = |form_pol: bool, (_, ant): &(DeltaRational, SmallVec<[Antecedent; 8]>)| {
            let mut terms = SmallVec::<[TermId; 8]>::new();
            for a in ant {
                match *a {
                    Antecedent::Term(t) => terms.push(t),
                    // A dangling id is a scope bug elsewhere: the derivation
                    // cannot name that antecedent, so it must not fire.
                    Antecedent::Reason(id) => match self.reasons.get(id as usize) {
                        Some(&t) => terms.push(t),
                        None => return,
                    },
                }
            }
            terms.sort_unstable();
            terms.dedup();
            out.push(ImpliedAtom {
                reason: form.reason,
                slack,
                form_pol,
                form_le_side: le_side,
                antecedents: terms,
            });
        };
        if let Some(bound) = pos {
            push(true, bound);
        }
        if let Some(bound) = neg {
            push(false, bound);
        }
    }

    /// Direction-2 derivation off a PINNED equality row (the fixed-table
    /// half of z3's `cheap_eq_on_nbase`): `s = coef·x - rhs` with `s`
    /// pinned to one δ-free value pins `x` to `(s + rhs)/coef`, and every
    /// other SINGLE-term inequality atom row on `x` – `s2 = c2·x - rhs2` –
    /// then has a derivable value, so its polarity is forced exactly as in
    /// `implied_for_row`. Valid whether or not `s2` is still basic: a slack's
    /// defining equation stays implied through every pivot. Multi-term rows
    /// through `x` are not revisited (nothing is stored; the closure is the
    /// next slice). The equality's own atom is never propagated here.
    pub(crate) fn implied_from_eq_pin(
        &self,
        slack: VarId,
        form: &SlackForm,
        out: &mut Vec<ImpliedAtom>,
    ) {
        let [(term, coef)] = form.lhs.as_slice() else {
            return;
        };
        if coef.is_zero() {
            return;
        }
        let (Some((lo, lo_ant)), Some((hi, hi_ant))) = (
            self.effective_bound(slack, true),
            self.effective_bound(slack, false),
        ) else {
            return;
        };
        if dr_cmp(&lo, &hi) != core::cmp::Ordering::Equal || !lo.delta.is_zero() {
            return;
        }
        let Some(&x) = self.term_to_var.get(term) else {
            return;
        };
        // `coef·x = s + rhs` with `s = lo`.
        let Some(xval) = checked_add_r64(lo.real, form.rhs).and_then(|v| checked_div_r64(v, *coef))
        else {
            return;
        };
        let mut antecedents: SmallVec<[Antecedent; 8]> = SmallVec::new();
        for a in lo_ant.iter().chain(hi_ant.iter()) {
            if !antecedents.contains(a) {
                antecedents.push(*a);
            }
        }
        let le_zero = |v: &DeltaRational| v.real < Rational64::zero() || v.real.is_zero();
        let ge_zero = |v: &DeltaRational| v.real > Rational64::zero() || v.real.is_zero();
        let Some(slacks) = self.single_term_rows.get(&x) else {
            return;
        };
        for &s2 in slacks.iter() {
            let Some(f2) = self.slack_forms.get(&s2) else {
                continue;
            };
            if s2 == slack || f2.reason == form.reason {
                continue;
            }
            let [(_, c2)] = f2.lhs.as_slice() else {
                continue;
            };
            let Some(v) = checked_mul_r64(xval, *c2).and_then(|v| checked_sub_r64(v, f2.rhs))
            else {
                continue;
            };
            let val = DeltaRational {
                real: v,
                delta: Rational64::zero(),
            };
            let le_side = matches!(f2.dir, SlackDir::Le | SlackDir::Lt);
            // δ-free value: strict and non-strict tests coincide except at 0.
            let (pos, neg) = match f2.dir {
                SlackDir::Le => (le_zero(&val), !ge_zero(&val)),
                SlackDir::Ge => (ge_zero(&val), !le_zero(&val)),
                SlackDir::Lt => (!ge_zero(&val), le_zero(&val)),
                SlackDir::Gt => (!le_zero(&val), ge_zero(&val)),
                SlackDir::Eq => continue,
            };
            let mut terms = SmallVec::<[TermId; 8]>::new();
            for a in &antecedents {
                match *a {
                    Antecedent::Term(t) => terms.push(t),
                    Antecedent::Reason(id) => match self.reasons.get(id as usize) {
                        Some(&t) => terms.push(t),
                        None => return,
                    },
                }
            }
            terms.sort_unstable();
            terms.dedup();
            if pos {
                out.push(ImpliedAtom {
                    reason: f2.reason,
                    slack: s2,
                    form_pol: true,
                    form_le_side: le_side,
                    antecedents: terms.clone(),
                });
            }
            if neg {
                out.push(ImpliedAtom {
                    reason: f2.reason,
                    slack: s2,
                    form_pol: false,
                    form_le_side: le_side,
                    antecedents: terms,
                });
            }
        }
    }

    /// The Dutertre–de Moura interval bound of `expr` – `Σ coefⱼ·boundⱼ +
    /// constant`, each term taking the bound its coefficient's sign needs for
    /// the requested direction – with every consumed bound's antecedents.
    /// `i64`-checked narrow arithmetic (`checked_scale_add`): `None` when a
    /// contributing bound is missing, on any overflow (a wide value is the
    /// wide-LP machinery's, not this channel's), or on a crossed window (a
    /// contradictory bound set is the crossing channel's to report, not a
    /// propagation source).
    pub(crate) fn derive_bound_with_reasons(
        &self,
        expr: &LinExpr,
        lower: bool,
    ) -> Option<(DeltaRational, SmallVec<[Antecedent; 8]>)> {
        let mut acc = DeltaRational::from_rational(expr.constant);
        let mut ant: SmallVec<[Antecedent; 8]> = SmallVec::new();
        for (v, c) in &expr.terms {
            let lo = self.effective_bound(*v, true);
            let hi = self.effective_bound(*v, false);
            if let (Some((lv, _)), Some((hv, _))) = (&lo, &hi)
                && dr_cmp(lv, hv) == core::cmp::Ordering::Greater
            {
                return None;
            }
            let positive = *c > Rational64::zero();
            let want_lower = if lower { positive } else { !positive };
            let (value, src) = (if want_lower { lo } else { hi })?;
            acc = checked_scale_add(acc, value, *c)?;
            for a in src {
                if !ant.contains(&a) {
                    ant.push(a);
                }
            }
        }
        Some((acc, ant))
    }

    /// The memoized row for an inequality atom, if this search already
    /// resolved exactly this `(kind, lhs, rhs, reason)` and the row is still
    /// live. The validation mirrors `cached_row_slack`'s own liveness probe
    /// (`row_defines_var`), so a hit is precisely the case where that cache
    /// would have hit too – minus the canonical-key rebuild it pays to find
    /// out. `None` sends the caller down the unchanged slow path, which then
    /// (re)records the entry.
    pub(crate) fn atom_slack_hit(
        &self,
        kind: AssertKind,
        lhs: &[(TermId, Rational64)],
        rhs: Rational64,
        reason: TermId,
    ) -> Option<(VarId, Option<(VarId, Rational64)>)> {
        if !matches!(atom_slack_memo_mode(), MemoMode::All)
            && !matches!(
                (atom_slack_memo_mode(), kind),
                (MemoMode::NonStrict, AssertKind::Le | AssertKind::Ge)
                    | (
                        MemoMode::Strict,
                        AssertKind::StrictUpper | AssertKind::StrictLower
                    )
            )
        {
            return None;
        }
        let hit = self.atom_slack.get(&(reason, kind))?;
        if hit.rhs != rhs || hit.lhs.as_ref() != lhs || !self.simplex.row_defines_var(hit.slack) {
            return None;
        }
        // Dev oracle: a hit is exactly the slow path's own `atom_rows` hit
        // (same slack, same liveness verdict) – the two caches are kept in
        // lockstep by `atom_slack_record` / `atom_slack_drop_reason`.
        #[cfg(debug_assertions)]
        {
            let key = match kind {
                AssertKind::Le | AssertKind::Ge => (self.row_key(lhs, rhs, false), reason),
                AssertKind::StrictUpper | AssertKind::StrictLower => {
                    (self.row_key_strict(lhs, rhs), reason)
                }
            };
            match self.atom_rows.get(&key) {
                Some(&slow) => debug_assert!(
                    slow == hit.slack && self.simplex.row_defines_var(slow),
                    "atom_slack memo diverged from atom_rows: memo={:?} slow={slow}",
                    hit.slack
                ),
                None => debug_assert!(false, "atom_slack memo hit with no atom_rows entry"),
            }
        }
        Some((hit.slack, hit.single))
    }

    /// Forget every memoized resolution that cites `reason`: called at each
    /// `(re-)intern` that rewrites an `atom_rows` entry. The stranded-bound
    /// re-homing sweep re-interns recorded forms *through `cached_row_slack`
    /// directly* (never via `assert_*`), moving `atom_rows` to the fresh
    /// slack while a stale memo entry would still name the consumed one –
    /// and a consumed slack can return to the basis later, at which point
    /// the memo would hit where the slow path resolves to the fresh row
    /// (two valid, different LP states: the trajectory fork measured on the
    /// wisa cells). Dropping the whole reason keeps the memo in lockstep
    /// with `atom_rows`, which is what makes a hit exactly the slow path's
    /// own cache hit.
    pub(crate) fn atom_slack_drop_reason(&mut self, reason: TermId) {
        for kind in [
            AssertKind::Le,
            AssertKind::Ge,
            AssertKind::StrictUpper,
            AssertKind::StrictLower,
        ] {
            self.atom_slack.remove(&(reason, kind));
        }
    }

    /// Record the slow path's resolution of one inequality atom.
    pub(crate) fn atom_slack_record(
        &mut self,
        kind: AssertKind,
        lhs: &[(TermId, Rational64)],
        rhs: Rational64,
        reason: TermId,
        slack: VarId,
        single: Option<(VarId, Rational64)>,
    ) {
        self.atom_slack.insert(
            (reason, kind),
            AtomSlack {
                slack,
                lhs: lhs.to_vec().into_boxed_slice(),
                rhs,
                single,
            },
        );
    }

    /// Active input reasons, for a nonminimal core after exhaustive interface
    /// case splitting. Branch-local reasons are excluded by snapshotting first.
    pub(crate) fn arrangement_reasons(&self) -> Vec<TermId> {
        self.reasons.clone()
    }

    /// Ensure the propagation-bound arrays cover `var`.
    pub(crate) fn prop_ensure(&mut self, var: VarId) {
        let idx = var as usize;
        if idx >= self.prop_lower.len() {
            self.prop_lower.resize(idx + 1, None);
            self.prop_upper.resize(idx + 1, None);
        }
    }

    /// Record a propagation lower bound `var ≥ value` (with `reason`), keeping
    /// the tightest (monotonic).  Sound: a valid consequence of one atom.
    pub(crate) fn prop_set_lower(&mut self, var: VarId, value: DeltaRational, reason: TermId) {
        tracing::debug!("[twrite] lo var={var} v={value:?} r={reason:?}");

        self.prop_ensure(var);
        let idx = var as usize;
        let tighten = match self.prop_lower[idx] {
            None => true,
            Some(cur) => value > cur.value,
        };
        if tighten {
            self.prop_undo
                .push(PropBoundUndo::Lower(var, self.prop_lower[idx]));
            self.prop_lower[idx] = Some(PropBoundEntry { value, reason });
            self.note_prop_bound_change(idx);
        }
    }

    /// Record a propagation upper bound `var ≤ value` (with `reason`), keeping
    /// the tightest (monotonic).  Sound: a valid consequence of one atom.
    pub(crate) fn prop_set_upper(&mut self, var: VarId, value: DeltaRational, reason: TermId) {
        tracing::debug!("[twrite] hi var={var} v={value:?} r={reason:?}");

        self.prop_ensure(var);
        let idx = var as usize;
        let tighten = match self.prop_upper[idx] {
            None => true,
            Some(cur) => value < cur.value,
        };
        if tighten {
            self.prop_undo
                .push(PropBoundUndo::Upper(var, self.prop_upper[idx]));
            self.prop_upper[idx] = Some(PropBoundEntry { value, reason });
            self.note_prop_bound_change(idx);
        }
    }

    /// Propagation lower bound for `var`, if any.
    pub(crate) fn prop_get_lower(&self, var: VarId) -> Option<PropBoundEntry> {
        self.prop_lower.get(var as usize).copied().flatten()
    }

    /// Propagation upper bound for `var`, if any.
    pub(crate) fn prop_get_upper(&self, var: VarId) -> Option<PropBoundEntry> {
        self.prop_upper.get(var as usize).copied().flatten()
    }

    /// Record the single-variable constant bound implied by a one-term LHS
    /// `coef·x ◦ rhs` on its variable `x`, where the comparison is given by
    /// `kind` and a δ gap encodes strict (`Lt`/`Gt`) bounds for LRA (LIA
    /// strict bounds are already folded to non-strict `±1` by the callers).
    ///
    /// No-op for `coef == 0`.  SOUND: a direct consequence of one atom.
    pub(crate) fn record_prop_bound(
        &mut self,
        var: VarId,
        coef: Rational64,
        rhs: Rational64,
        kind: PropCmp,
        reason: TermId,
    ) {
        if coef.is_zero() {
            return;
        }
        // bound on x:  coef·x ◦ rhs  ⟺  x ◦' rhs/coef  (comparison flips when coef<0).
        // Checked: the division can leave `i64` width (fractional row
        // coefficients against near-`i64::MAX` bounds – the scaled pin
        // rows produce exactly that shape), and propagation is an
        // OPTIMIZATION: declining to record a bound that does not fit
        // costs completeness only, never soundness.  Unchecked, it wrapped
        // in release and propagated a fabricated bound.
        tracing::debug!("[rpb] var={var} coef={coef} rhs={rhs} kind={kind:?} reason={reason:?}");

        use num_traits::CheckedDiv;
        let Some(ratio) = rhs.checked_div(&coef) else {
            return;
        };
        let flip = coef.is_negative();
        match kind {
            PropCmp::Le => {
                // coef·x ≤ rhs
                if flip {
                    self.prop_set_lower(var, DeltaRational::from_rational(ratio), reason);
                } else {
                    self.prop_set_upper(var, DeltaRational::from_rational(ratio), reason);
                }
            }
            PropCmp::Ge => {
                // coef·x ≥ rhs
                if flip {
                    self.prop_set_upper(var, DeltaRational::from_rational(ratio), reason);
                } else {
                    self.prop_set_lower(var, DeltaRational::from_rational(ratio), reason);
                }
            }
            PropCmp::Lt => {
                // coef·x < rhs
                if flip {
                    // x > ratio  ⇒  lower (ratio, +δ)
                    self.prop_set_lower(var, DeltaRational::new(ratio, Rational64::one()), reason);
                } else {
                    // x < ratio  ⇒  upper (ratio, -δ)
                    self.prop_set_upper(var, DeltaRational::new(ratio, -Rational64::one()), reason);
                }
            }
            PropCmp::Gt => {
                // coef·x > rhs
                if flip {
                    // x < ratio  ⇒  upper (ratio, -δ)
                    self.prop_set_upper(var, DeltaRational::new(ratio, -Rational64::one()), reason);
                } else {
                    // x > ratio  ⇒  lower (ratio, +δ)
                    self.prop_set_lower(var, DeltaRational::new(ratio, Rational64::one()), reason);
                }
            }
        }
    }

    /// Tighten the simplex's tableau variable bounds to a fixpoint by running
    /// [`Simplex::propagate_bounds`] until it stops changing anything (bounded
    /// iterations).  This populates the simplex's `lower`/`upper` with the
    /// *transitive* bounds derived through tableau rows (e.g. a recurrence
    /// `x1 = f(x0)` derives `x1`'s bound once `x0` is pinned) – the bounds the
    /// cheap single-variable prop tracker cannot see.
    ///
    /// Call ONCE per assertion (not per atom) so the O(tableau) cost is paid
    /// once, then [`Self::derive_expr_bound_reasons`] reads the populated
    /// bounds cheaply.  SOUND: `propagate_bounds` only tightens (monotonic),
    /// with proper antecedent reasons, and is push/pop-scoped.
    pub fn tighten_tableau_bounds(&mut self) {
        // `propagate_bounds` derives basic-variable bounds from non-basic in
        // one pass; loop to a fixpoint so chains (x<-y<-z) fully propagate.
        // Cap iterations to avoid pathological non-termination on cyclic
        // tightenings.  The change signal is STORES (`applied`), not
        // derivations: a pass that derives plenty but stores nothing IS the
        // fixpoint (slice-6 only queues, the application loop stores), and
        // the old derived-count signal ran one vacuous full derivation pass
        // past it on every call.
        for _ in 0..16 {
            let applied = self.simplex.propagate_bounds_in(&self.int_vars);
            if applied == 0 {
                break;
            }
        }
    }

    /// Tighten constraints for integer arithmetic
    ///
    /// Returns true if any tightening was performed
    pub fn tighten_constraints(&mut self) -> bool {
        if !self.is_integer() {
            return false;
        }

        // In a full implementation, we would:
        // 1. Iterate through all bounds
        // 2. Apply tightening rules
        // 3. Propagate tightened bounds
        //
        // For now, tightening is applied during assertion
        false
    }

    /// Whether some TERM-BACKED variable's exact value is unavailable: its
    /// defining row lives in the wide store and its exact value does not
    /// narrow.  Such a variable has no honest witness value – the model
    /// layer would print the stale `assignment` entry (a fabricated value
    /// violating the row that defines the variable: the wide-coefficient
    /// false-`sat` class of 2026-09-15, where `v1` printed `0` against a row
    /// forcing `v1 = −9 − 41/2⁶³`).  Purely internal slacks are exempt
    /// (their values are never printed), which keeps otherwise-decidable
    /// wide formulas decidable.
    pub(crate) fn wide_underivable_blocks_sat(&self) -> bool {
        let mut any_wide = false;
        for (var, wexpr) in self.simplex.wide_rows_iter() {
            any_wide = true;
            let _ = wexpr;
            // Derivable values do not block: a NARROWING value publishes
            // through `value`, and an unrepresentable one still publishes
            // EXACTLY through the wide channel (`value_exact` synthesizes
            // the rational term on the model side).  Only a value not even
            // exactly derivable (stale reference) is a genuine block.
            if self.simplex.delta_value_exact(var).is_some()
                || self.simplex.wide_basic_value_exact(var).is_some()
            {
                continue;
            }
            if self.term_to_var.values().any(|&v| v == var) {
                return true;
            }
        }
        let _ = any_wide;
        false
    }

    /// Sound Nelson-Oppen equality propagation.
    ///
    /// Returns entailed equalities between interface terms that are shared between
    /// this arithmetic theory and other theories in the Nelson-Oppen combination.
    ///
    /// Only emits `x = y` if BOTH `x < y` and `x > y` are infeasible in the
    /// current simplex state – this guarantees soundness: no false equality is
    /// ever propagated.
    ///
    /// Uses probe-and-pop to avoid permanently modifying the simplex state.
    pub fn derive_shared_equalities(&mut self) -> Vec<EqualityNotification> {
        let num_interface_terms = self.var_to_term.len();
        if num_interface_terms < 2 {
            return self.shared_equalities.clone();
        }

        // Collect (delta_value, VarId, TermId) for all interned variables.
        let mut candidates: Vec<(super::super::delta::DeltaRational, VarId, TermId)> = self
            .var_to_term
            .iter()
            .enumerate()
            .filter_map(|(idx, &term)| {
                // term_to_var maps TermId → VarId; we stored in var_to_term in order
                let var = self.term_to_var.get(&term).copied()?;
                let _ = idx; // suppress warning
                // Wide-aware read: a variable whose honest value does not
                // narrow (wide basic / wide point) is SKIPPED, never read
                // from the stale narrow entry – a fabricated `0` would
                // merge two such variables into a phony equality.
                let dval = self.simplex.delta_value_exact(var)?;
                Some((dval, var, term))
            })
            .collect();

        if candidates.len() < 2 {
            return self.shared_equalities.clone();
        }

        // Sort by current assignment value so same-valued pairs are adjacent.
        candidates.sort_by_key(|a| a.0);

        let mut result = self.shared_equalities.clone();

        // Check adjacent same-bucket pairs.
        let mut i = 0;
        while i < candidates.len() {
            // Find end of this bucket (same delta_value)
            let bucket_start = i;
            while i < candidates.len() && candidates[i].0 == candidates[bucket_start].0 {
                i += 1;
            }
            let bucket = &candidates[bucket_start..i];

            // For each adjacent pair in the bucket, probe for entailment.
            for pair_idx in 0..bucket.len().saturating_sub(1) {
                let (_, var_x, term_x) = bucket[pair_idx];
                let (_, var_y, term_y) = bucket[pair_idx + 1];

                // Probe 1: Can x < y? (i.e., x - y < 0)
                // If UNSAT → x >= y is entailed (x cannot be strictly less than y).
                let entailed_ge = {
                    self.simplex.push();
                    // Add strict x - y < 0
                    let mut expr = LinExpr::new();
                    expr.add_term(var_x, Rational64::one());
                    expr.add_term(var_y, -Rational64::one());
                    self.simplex.add_strict_lt(expr, 0);
                    let infeasible = self.simplex.check().is_err();
                    self.simplex.pop();
                    infeasible
                };

                // Probe 2: Can x > y? (i.e., y - x < 0)
                // If UNSAT → x <= y is entailed (x cannot be strictly greater than y).
                let entailed_le = {
                    self.simplex.push();
                    // Add strict y - x < 0
                    let mut expr = LinExpr::new();
                    expr.add_term(var_y, Rational64::one());
                    expr.add_term(var_x, -Rational64::one());
                    self.simplex.add_strict_lt(expr, 0);
                    let infeasible = self.simplex.check().is_err();
                    self.simplex.pop();
                    infeasible
                };

                // Both strict directions infeasible → x = y is entailed.
                if entailed_ge && entailed_le {
                    // Avoid duplicates from shared_equalities.
                    let already_known = result.iter().any(|eq| {
                        (eq.lhs == term_x && eq.rhs == term_y)
                            || (eq.lhs == term_y && eq.rhs == term_x)
                    });
                    if !already_known {
                        result.push(EqualityNotification {
                            lhs: term_x,
                            rhs: term_y,
                            reason: None,
                        });
                    }
                }
            }
        }

        result
    }

    /// Group the interface (arith-interned) terms by their current simplex
    /// model value, returning every group of size >= 2 (terms the arithmetic
    /// model currently holds *equal*).  Cheap -- no feasibility probe, just a
    /// value read and a sort.  These groups are the candidate set for
    /// [`Self::entailed_equal_reason`]; the caller (which knows the EUF class
    /// structure) filters out pairs already equal in EUF before paying for a
    /// probe, which is what keeps theory combination affordable on large
    /// interfaces.
    pub fn interface_value_buckets(&self) -> Vec<Vec<TermId>> {
        if self.var_to_term.len() < 2 {
            return Vec::new();
        }
        let mut candidates: Vec<(super::super::delta::DeltaRational, TermId)> = self
            .var_to_term
            .iter()
            .filter_map(|&term| {
                let var = self.term_to_var.get(&term).copied()?;
                // Wide-aware read (see the shared-equality candidates).
                Some((self.simplex.delta_value_exact(var)?, term))
            })
            .collect();
        if candidates.len() < 2 {
            return Vec::new();
        }
        candidates.sort_by_key(|a| a.0);
        let mut buckets: Vec<Vec<TermId>> = Vec::new();
        let mut i = 0;
        while i < candidates.len() {
            let start = i;
            while i < candidates.len() && candidates[i].0 == candidates[start].0 {
                i += 1;
            }
            if i - start >= 2 {
                buckets.push(candidates[start..i].iter().map(|(_, t)| *t).collect());
            }
        }
        buckets
    }

    /// Sound comparison-entailment probe (bound propagation core).
    ///
    /// For a comparison atom `sum(coef_i·x_i) <op> constant`, returns
    /// `Some((truth, reason))` iff arithmetic *forces* the atom to `truth`
    /// (true or false) – implemented as two push/check/pop probes: assert the
    /// atom (if infeasible, FALSE is forced) and assert its negation (if
    /// infeasible, TRUE is forced).  `reason` is the Farkas certificate.
    /// Sound by construction: the probes are on a scratch simplex scope.
    ///
    /// `less`: `sum ≤/< c` (Le/Lt) vs `sum ≥/> c` (Ge/Gt).
    /// `strict`: strict inequality (Lt/Gt) vs non-strict (Le/Ge).
    pub fn comparison_entailed_reason(
        &mut self,
        terms: &[(TermId, Rational64)],
        constant: Rational64,
        less: bool,
        strict: bool,
    ) -> Option<(bool, Vec<TermId>)> {
        let mut e = LinExpr::constant(-constant);
        for &(term, coef) in terms {
            let &var = self.term_to_var.get(&term)?;
            e.add_term(var, coef);
        }
        let mut neg_e = LinExpr::constant(constant);
        for &(term, coef) in terms {
            if let Some(&var) = self.term_to_var.get(&term) {
                neg_e.add_term(var, -coef);
            }
        }
        let base = self.reasons.len();
        let probe = |simplex: &mut Simplex, expr: LinExpr, is_strict: bool| -> Option<Vec<u32>> {
            simplex.push();
            if is_strict {
                simplex.add_strict_lt(expr, 0);
            } else {
                simplex.add_le(expr, 0);
            }
            let r = simplex.check().err();
            simplex.pop();
            r
        };
        let (atom_expr, atom_strict, neg_expr, neg_strict) = match (less, strict) {
            (true, false) => (e.clone(), false, neg_e.clone(), true),
            (true, true) => (e.clone(), true, neg_e.clone(), false),
            (false, false) => (neg_e.clone(), false, e.clone(), true),
            (false, true) => (neg_e.clone(), true, e.clone(), false),
        };
        if let Some(reasons) = probe(&mut self.simplex, neg_expr, neg_strict) {
            return Some((true, self.reasons_from_ids(&reasons, base)));
        }
        if let Some(reasons) = probe(&mut self.simplex, atom_expr, atom_strict) {
            return Some((false, self.reasons_from_ids(&reasons, base)));
        }
        None
    }

    /// Collect reason terms from simplex Farkas IDs, truncate scratch buffer.
    pub(crate) fn reasons_from_ids(&mut self, ids: &[u32], base: usize) -> Vec<TermId> {
        let mut out: Vec<TermId> = Vec::new();
        for &rid in ids {
            if let Some(&t) = self.reasons.get(rid as usize) {
                out.push(t);
            }
        }
        self.reasons.truncate(base);
        self.reason_counter = base as u32;
        out.sort_unstable();
        out.dedup();
        if out.is_empty() {
            out = self.full_unsat_core();
        }
        out
    }

    /// Soundly derive lower/upper bounds on a linear expression `Σ coefᵢ·termᵢ
    /// + constant` from the simplex's current per-variable bounds, returning
    /// the reason `TermId`s (the atoms whose assertions produced the bounds).
    ///
    /// Each direction is `None` when some variable lacks the needed bound
    /// direction.  This is the cheap (`O(expr)`, no LP solve) Dutertre–de
    /// Oliveira bound derivation: a *relaxation* that is never tighter than
    /// the true bound, so any atom it forces is genuinely forced (sound).
    ///
    pub(crate) fn note_prop_bound_change(&mut self, idx: usize) {
        if idx >= self.prop_ver.len() {
            self.prop_ver.resize(idx + 1, 0);
        }
        self.prop_ver[idx] = self.prop_ver[idx].wrapping_add(1);
    }

    /// Memoization stamp for [`Self::derive_expr_bound_reasons`]: the
    /// wrapping sum of every referenced variable's prop-tracker and simplex
    /// bound versions.  The derivation is a pure function of those bounds
    /// (values, reasons, aux-reason lists – all rewritten only through the
    /// versioned write sites), so an unchanged sum means an unchanged
    /// result.  A wrapping-sum collision needs two changes that cancel
    /// exactly; a hit would surface as counter drift in the A/B identity
    /// gate, never as a wrong verdict (a skipped derivation only withholds
    /// an identical propagation).
    #[must_use]
    pub fn expr_bound_version(&self, terms: &[(TermId, Rational64)]) -> u64 {
        let mut sum = 0u64;
        for &(term, _) in terms {
            if let Some(&var) = self.term_to_var.get(&term) {
                let vi = var as usize;
                if let Some(v) = self.simplex.bound_ver_of(vi) {
                    sum = sum.wrapping_add(v);
                }
                if vi < self.prop_ver.len() {
                    sum = sum.wrapping_add(self.prop_ver[vi]);
                }
            }
        }
        sum
    }

    /// Debug oracle for the bound-propagation channel (env-gated caller):
    /// check, in a SCRATCH SCOPE on top of the live rows, whether the
    /// negation of the forced literal is satisfiable together with every
    /// currently asserted row.  Returns `true` when the propagation clause
    /// is VALID (negation unsat); `false` = INVALID - the caller dumps and
    /// drops.  `(less, strict)` describe the comparison; `negate` flips it
    /// (probing the forced literal's negation).
    #[doc(hidden)]
    pub fn prop_verify_probe(
        &mut self,
        terms: &[(TermId, Rational64)],
        constant: Rational64,
        less: bool,
        strict: bool,
        negate: bool,
    ) -> bool {
        let mut var_terms: Vec<(VarId, Rational64)> = Vec::with_capacity(terms.len());
        for &(t, c) in terms {
            let Some(&v) = self.term_to_var.get(&t) else {
                return true;
            };
            var_terms.push((v, c));
        }
        self.simplex.push();
        // Atom:  sum(terms) ○ -constant   (the parse moved the folded
        // constant to the RHS as `constant`, so the LHS-RHS row is
        // sum + constant' ○ 0 with constant' = -constant).
        let mut e = LinExpr::new();
        for (v, c) in &var_terms {
            e.add_term(*v, *c);
        }
        e.constant = -constant;
        let (less, strict) = if negate {
            (!less, !strict)
        } else {
            (less, strict)
        };
        match (less, strict) {
            (true, false) => self.simplex.add_le(e, BRANCH_REASON),
            (false, false) => self.simplex.add_ge(e, BRANCH_REASON),
            (true, true) => self.simplex.add_strict_lt(e, BRANCH_REASON),
            (false, true) => self.simplex.add_strict_gt(e, BRANCH_REASON),
        }
        let sat = self.simplex.check().is_ok();
        self.simplex.pop();
        !sat
    }

    /// Optionally tighten the tableau's variable bounds first via
    /// [`Simplex::propagate_bounds`] (`tighten = true`) so derived (transitive)
    /// bounds feed the expression derivation – needed to catch propagation
    /// chains through tableau rows (e.g. finite-domain recurrences).
    #[must_use]
    pub fn derive_expr_bound_reasons(
        &mut self,
        terms: &[(TermId, Rational64)],
        constant: Rational64,
        tighten: bool,
    ) -> (ExplainedBound, ExplainedBound) {
        // NOTE: `tighten` is accepted for API stability but the tableau
        // tightening is now done ONCE per assertion by the caller
        // ([`Self::tighten_tableau_bounds`]) rather than per-atom here –
        // running `propagate_bounds` (O(tableau)) inside this per-atom method
        // made `=tight` O(tableau × atoms × assertions), far too slow.  The
        // populated simplex bounds are read below regardless.
        let _ = tighten;
        let mut var_terms: Vec<(VarId, Rational64)> = Vec::with_capacity(terms.len());
        for &(term, coef) in terms {
            let Some(&var) = self.term_to_var.get(&term) else {
                return (None, None);
            };
            var_terms.push((var, coef));
        }
        // Derive the expression bound from the propagation-only single-variable
        // tracker (`prop_lower`/`prop_upper`), falling back to the simplex's own
        // bounds (slack-derived, via `propagate_bounds`) so transitive bounds
        // also feed the derivation when `tighten` was requested.  Each bound's
        // antecedent is its `reason` id; collecting all of them yields a sound
        // explanation of the derived expression bound.
        let map_reasons = |rts: &SmallVec<[TermId; 4]>| -> Vec<TermId> {
            let mut out: Vec<TermId> = rts.to_vec();
            out.sort_unstable();
            out.dedup();
            out
        };
        // Lower bound of e = Σ coefᵢ·varᵢ + constant.
        let mut lo_val = DeltaRational::from_rational(constant);
        let mut lo_reasons: SmallVec<[TermId; 4]> = SmallVec::new();
        let mut lo_ok = true;
        for &(var, coef) in &var_terms {
            if coef.is_zero() {
                continue;
            }
            // Each candidate bound carries its FULL antecedent set:
            // - tracker entries are single-atom consequences by construction
            //   ([`Self::record_prop_bound`] / [`Self::note_fixed_var`] only
            //   record genuine one-atom implications), so their single
            //   `reason` is complete;
            // - simplex bounds can be row-derived (`slice6` machinery), whose
            //   justification is the union of the contributing endpoints'
            //   reasons – `all_reasons()` (primary + aux), the same
            //   collection `derive_var_bound_big_parts` audits.  Taking only
            //   the primary `reason` here was the insufficient-subset hole
            //   that kept the propagator gated to the difference-logic
            //   family; the old both-sides `aux_reasons` shotgun compensated
            //   only partially (it could cite the UNUSED side's reasons –
            //   sound but bloated – and never the primary of a side whose
            //   value came from the tracker).
            let bound = if coef.is_positive() {
                // needs lower(var): tracker first, then simplex
                self.prop_get_lower(var)
                    .map(|e| (e.value, smallvec::smallvec![e.reason]))
                    .or_else(|| {
                        self.simplex.get_lower(var).and_then(|b| {
                            b.value.narrow().and_then(|v| {
                                // Map reason ids to their atom TERMS; a
                                // dangling id (scope-recycled index) declines
                                // the bound – citing a possibly-aliased atom
                                // is exactly the invalid-clause shape.
                                let mut ts = SmallVec::<[TermId; 4]>::new();
                                for r in b.all_reasons() {
                                    ts.push(*self.reasons.get(r as usize)?);
                                }
                                Some((v, ts))
                            })
                        })
                    })
            } else {
                self.prop_get_upper(var)
                    .map(|e| (e.value, smallvec::smallvec![e.reason]))
                    .or_else(|| {
                        self.simplex.get_upper(var).and_then(|b| {
                            b.value.narrow().and_then(|v| {
                                // Map reason ids to their atom TERMS; a
                                // dangling id (scope-recycled index) declines
                                // the bound – citing a possibly-aliased atom
                                // is exactly the invalid-clause shape.
                                let mut ts = SmallVec::<[TermId; 4]>::new();
                                for r in b.all_reasons() {
                                    ts.push(*self.reasons.get(r as usize)?);
                                }
                                Some((v, ts))
                            })
                        })
                    })
            };
            let Some((bv, brs)) = bound else {
                lo_ok = false;
                break;
            };
            // CHECKED accumulation: an i64-wrapping product or sum would
            // fabricate the bound it is trying to derive (LIA atoms reach
            // ~4.3e9 bounds against ~1.8e19 coefficients; the convert
            // family's false `unsat` was exactly a wrapped accumulation
            // that forced an atom whose true expression minimum was ~1e20
            // below the threshold).  Overflow declines the derivation -
            // completeness cost, never soundness.
            let Some(term_lo) = checked_scale_add(lo_val, bv, coef) else {
                lo_ok = false;
                break;
            };
            lo_val = term_lo;
            lo_reasons.extend(brs);
        }
        // Upper bound of e.
        let mut hi_val = DeltaRational::from_rational(constant);
        let mut hi_reasons: SmallVec<[TermId; 4]> = SmallVec::new();
        let mut hi_ok = true;
        for &(var, coef) in &var_terms {
            if coef.is_zero() {
                continue;
            }
            let bound = if coef.is_positive() {
                self.prop_get_upper(var)
                    .map(|e| (e.value, smallvec::smallvec![e.reason]))
                    .or_else(|| {
                        self.simplex.get_upper(var).and_then(|b| {
                            b.value.narrow().and_then(|v| {
                                // Map reason ids to their atom TERMS; a
                                // dangling id (scope-recycled index) declines
                                // the bound – citing a possibly-aliased atom
                                // is exactly the invalid-clause shape.
                                let mut ts = SmallVec::<[TermId; 4]>::new();
                                for r in b.all_reasons() {
                                    ts.push(*self.reasons.get(r as usize)?);
                                }
                                Some((v, ts))
                            })
                        })
                    })
            } else {
                self.prop_get_lower(var)
                    .map(|e| (e.value, smallvec::smallvec![e.reason]))
                    .or_else(|| {
                        self.simplex.get_lower(var).and_then(|b| {
                            b.value.narrow().and_then(|v| {
                                // Map reason ids to their atom TERMS; a
                                // dangling id (scope-recycled index) declines
                                // the bound – citing a possibly-aliased atom
                                // is exactly the invalid-clause shape.
                                let mut ts = SmallVec::<[TermId; 4]>::new();
                                for r in b.all_reasons() {
                                    ts.push(*self.reasons.get(r as usize)?);
                                }
                                Some((v, ts))
                            })
                        })
                    })
            };
            let Some((bv, brs)) = bound else {
                hi_ok = false;
                break;
            };
            let Some(term_hi) = checked_scale_add(hi_val, bv, coef) else {
                hi_ok = false;
                break;
            };
            hi_val = term_hi;
            hi_reasons.extend(brs);
        }
        lo_reasons.sort_unstable();
        lo_reasons.dedup();
        hi_reasons.sort_unstable();
        hi_reasons.dedup();
        let lower = lo_ok.then_some((lo_val, map_reasons(&lo_reasons)));
        let upper = hi_ok.then_some((hi_val, map_reasons(&hi_reasons)));
        (lower, upper)
    }

    /// Sound disequality-entailment probe.  Returns `Some(reason)` iff
    /// arithmetic forces `x ≠ y` (i.e. `x = y` is infeasible).  cvc5's
    /// `watchedVariableCannotBeZero` analogue.
    pub fn entailed_disequal_reason(&mut self, x: TermId, y: TermId) -> Option<Vec<TermId>> {
        let (Some(var_x), Some(var_y)) = (
            self.term_to_var.get(&x).copied(),
            self.term_to_var.get(&y).copied(),
        ) else {
            return None;
        };
        let base = self.reasons.len();
        self.simplex.push();
        let mut e1 = LinExpr::new();
        e1.add_term(var_x, Rational64::one());
        e1.add_term(var_y, -Rational64::one());
        self.simplex.add_le(e1, 0);
        let mut e2 = LinExpr::new();
        e2.add_term(var_y, Rational64::one());
        e2.add_term(var_x, -Rational64::one());
        self.simplex.add_le(e2, 0);
        let conflict = self.simplex.check().err();
        self.simplex.pop();
        let reasons = conflict?;
        Some(self.reasons_from_ids(&reasons, base))
    }

    /// Sound single-pair equality-entailment probe with a Farkas reason.
    ///
    /// Returns `Some(reason)` exactly when both `x < y` and `x > y` are
    /// infeasible in the current simplex state. The two scratch scopes are
    /// always popped, so probing does not alter incremental solver state.
    pub fn entailed_equal_reason(&mut self, x: TermId, y: TermId) -> Option<Vec<TermId>> {
        let (Some(var_x), Some(var_y)) = (
            self.term_to_var.get(&x).copied(),
            self.term_to_var.get(&y).copied(),
        ) else {
            return None;
        };
        let base = self.reasons.len();
        // x < y infeasible  <=>  x >= y entailed.
        let ge_reasons = {
            self.simplex.push();
            let mut e = LinExpr::new();
            e.add_term(var_x, Rational64::one());
            e.add_term(var_y, -Rational64::one());
            self.simplex.add_strict_lt(e, 0);
            let r = self.simplex.check().err();
            self.simplex.pop();
            r
        };
        let ge_reasons = ge_reasons?;
        // x > y infeasible  <=>  x <= y entailed.
        let le_reasons = {
            self.simplex.push();
            let mut e = LinExpr::new();
            e.add_term(var_y, Rational64::one());
            e.add_term(var_x, -Rational64::one());
            self.simplex.add_strict_lt(e, 0);
            let r = self.simplex.check().err();
            self.simplex.pop();
            r
        };
        let le_reasons = le_reasons?;
        let mut reason_terms: Vec<TermId> = Vec::new();
        for &rid in ge_reasons.iter().chain(le_reasons.iter()) {
            if let Some(&t) = self.reasons.get(rid as usize) {
                reason_terms.push(t);
            }
        }
        self.reasons.truncate(base);
        self.reason_counter = base as u32;
        reason_terms.sort_unstable();
        reason_terms.dedup();
        if reason_terms.is_empty() {
            // Entailed at decision level 0 (no atom reason): justify with the
            // full unsat-core so a conflict citing this merge is explainable.
            reason_terms = self.full_unsat_core();
        }
        Some(reason_terms)
    }
}
