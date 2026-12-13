//! `ArithSolver`: the intern half of the implementation, split out of the parent
//! module so that file holds the struct, the configuration and construction only
//! (issue #64).

use super::*;

impl ArithSolver {
    /// Bring [`Self::single_term_rows`] up to date with `slack_forms`.
    /// Iteration order is `slack_forms`'s, so the pin pass visits a
    /// variable's rows in the order the full scan did.
    pub(crate) fn refresh_single_term_index(&mut self) {
        if self.single_term_rows_for == self.slack_forms.len() {
            return;
        }
        self.single_term_rows.clear();
        for (&s2, f2) in self.slack_forms.iter() {
            if f2.exact || f2.dir == SlackDir::Eq {
                continue;
            }
            let [(t2, _)] = f2.lhs.as_slice() else {
                continue;
            };
            if let Some(&x) = self.term_to_var.get(t2) {
                self.single_term_rows.entry(x).or_default().push(s2);
            }
        }
        self.single_term_rows_for = self.slack_forms.len();
    }

    /// The tightest bound a derivation may rely on for `var` in direction
    /// `lower`: the simplex bound, the single-term tracker bound
    /// (`record_prop_bound`: a `coef·x ∘ rhs` atom bounds `x` directly,
    /// which the slack-per-atom tableau never shows as a bound on `x`
    /// itself – z3's internalization does), or the tighter of both. A
    /// branch-local bound (a B&B case split, no atom) reads as absent.
    pub(crate) fn effective_bound(
        &self,
        var: VarId,
        lower: bool,
    ) -> Option<(DeltaRational, SmallVec<[Antecedent; 8]>)> {
        let simplex_bound = if lower {
            self.simplex.get_lower(var)
        } else {
            self.simplex.get_upper(var)
        };
        let simplex_bound = simplex_bound
            .filter(|b| b.reason != BRANCH_REASON && !b.aux_reasons.contains(&BRANCH_REASON))
            .and_then(|b| Some((b.value.narrow()?, b)));
        let tracker = if lower {
            self.prop_lower.get(var as usize)
        } else {
            self.prop_upper.get(var as usize)
        }
        .copied()
        .flatten();
        let simplex = |b: &Bound| {
            let mut ant: SmallVec<[Antecedent; 8]> = SmallVec::new();
            for r in b.all_reasons() {
                if r != BRANCH_REASON && !ant.contains(&Antecedent::Reason(r)) {
                    ant.push(Antecedent::Reason(r));
                }
            }
            ant
        };
        match (simplex_bound, tracker) {
            (None, None) => None,
            (Some((v, b)), None) => Some((v, simplex(b))),
            (None, Some(t)) => Some((t.value, smallvec::smallvec![Antecedent::Term(t.reason)])),
            (Some((v, b)), Some(t)) => {
                // The tighter side wins (equal: the tracker's single atom).
                let take_tracker = if lower {
                    dr_cmp(&t.value, &v) != core::cmp::Ordering::Less
                } else {
                    dr_cmp(&t.value, &v) != core::cmp::Ordering::Greater
                };
                if take_tracker {
                    Some((t.value, smallvec::smallvec![Antecedent::Term(t.reason)]))
                } else {
                    Some((v, simplex(b)))
                }
            }
        }
    }

    pub(crate) fn row_key(
        &self,
        lhs: &[(TermId, Rational64)],
        rhs: Rational64,
        equality: bool,
    ) -> RowKey {
        let mut terms: Vec<(TermId, Rational64)> = Vec::with_capacity(lhs.len());
        for &(term, coef) in lhs {
            if coef.is_zero() {
                continue;
            }
            match terms.binary_search_by_key(&term, |(t, _)| *t) {
                Ok(i) => terms[i].1 += coef,
                Err(i) => terms.insert(i, (term, coef)),
            }
        }
        terms.retain(|(_, c)| !c.is_zero());
        let mut constant = -rhs;

        // GCD reduction over integer TERM numerators (the constant is scaled
        // along), mirroring `normalize_expr`/`normalize_ineq_expr` so a key
        // hit implies the normalized LinExpr the row was built from is
        // identical.
        let all_integer = terms.iter().all(|(_, c)| c.denom() == &1);
        if self.is_integer() && all_integer && !terms.is_empty() {
            let g = terms
                .iter()
                .map(|(_, c)| c.numer().abs())
                .fold(0i64, |acc, n| if acc == 0 { n } else { gcd_i64(acc, n) });
            if g > 1 {
                let divisor = Rational64::from_integer(g);
                for (_, c) in &mut terms {
                    *c /= divisor;
                }
                constant /= divisor;
            }
        }

        // Sign normalization for equalities only (inequalities keep their
        // direction; see `normalize_ineq_expr`).  CHECKED: a coefficient or
        // constant at `i64::MIN` cannot be negated – skip the flip (the
        // key then matches the equally-unflipped row `normalize_expr`
        // builds; only canonical-form sharing is lost).
        if equality
            && let Some((_, c)) = terms.first()
            && c.is_negative()
        {
            Self::try_flip_terms(&mut terms, &mut constant);
        }

        RowKey { terms, constant }
    }

    /// Canonical key for a STRICT comparison's row: sorted/merged terms and
    /// constant with zero coefficients dropped – NO GCD division and NO sign
    /// flip, mirroring exactly what [`Self::cached_row_slack_strict`] interns
    /// (normalization would be value-preserving but a sign flip would reverse
    /// the strict inequality's direction, and the key must equal the row).
    pub(crate) fn row_key_strict(&self, lhs: &[(TermId, Rational64)], rhs: Rational64) -> RowKey {
        let mut terms: Vec<(TermId, Rational64)> = Vec::with_capacity(lhs.len());
        for &(term, coef) in lhs {
            if coef.is_zero() {
                continue;
            }
            match terms.binary_search_by_key(&term, |(t, _)| *t) {
                Ok(i) => terms[i].1 += coef,
                Err(i) => terms.insert(i, (term, coef)),
            }
        }
        terms.retain(|(_, c)| !c.is_zero());
        RowKey {
            terms,
            constant: -rhs,
        }
    }

    /// Return the slack variable whose tableau row defines the linear form
    /// keyed by `key`, interning the row on the first request.
    ///
    /// Every assertion of an atom over a linear form – either polarity, any
    /// decision level, any number of SAT re-sends – shares ONE row and
    /// differs only in the (trailed, pop-rewound) bound it sets on the slack.
    /// This is Z3's `lar_solver` row representation: the tableau is indexed
    /// by *distinct linear forms*, not by assertion events.  Sharing is
    /// content-addressed (the normalized `LinExpr` passed to
    /// [`Simplex::intern_row_cached`], whose `LinKey` is the canonical form
    /// with zero coefficients dropped), NOT keyed by TermId: two atoms over
    /// the same form really do constrain the same row, so a cache hit can
    /// never import a foreign constraint.
    ///
    /// (The historical TermId-keyed cache mentioned below was unsound for a
    /// different reason – it reused a slack *by atom identity* across scopes
    /// whose bounds had been popped, so the row carried stale side
    /// conditions.  Content addressing cannot do that: the row is a pure
    /// definition `slack = form`, and only the caller's own trailed bound
    /// ever constrains it.)
    /// The slack of the row `lhs ∘ rhs` interned for `reason`: the row the
    /// atom interned before, when that still defines its slack; else a
    /// fresh intern.  The cache is probed BEFORE the row is rebuilt: the
    /// #102 study profiled the re-homing sweep (`rehome_stranded_row_bounds`)
    /// rebuilding and normalizing the expression on every hit, at every
    /// final check, for every stranded row.
    pub(crate) fn cached_row_slack(
        &mut self,
        lhs: &[(TermId, Rational64)],
        rhs: Rational64,
        dir: SlackDir,
        reason: TermId,
    ) -> VarId {
        let equality = dir == SlackDir::Eq;
        let cache_key = (self.row_key(lhs, rhs, equality), reason);
        if let Some(&slack) = self.atom_rows.get(&cache_key)
            && self.simplex.row_defines_var(slack)
        {
            return slack;
        }
        let vars: Vec<(VarId, Rational64)> = lhs
            .iter()
            .map(|&(term, coef)| (self.intern(term), coef))
            .collect();
        let mut expr = LinExpr::from_terms(vars, -rhs);
        // Normalize exactly like the non-cached path did, so the interned
        // row is byte-for-byte what `add_le`/`add_eq` used to build.
        if equality {
            self.normalize_expr(&mut expr);
        } else {
            self.normalize_ineq_expr(&mut expr);
        }
        let integral = self.is_integral_form(&expr);
        let (slack, mode) = self.simplex.intern_row_reported(expr);
        if integral && self.intern_keeps_integrality(mode, slack) {
            self.int_vars.insert(slack);
        }
        self.slack_forms.insert(
            slack,
            SlackForm {
                lhs: lhs.to_vec(),
                rhs,
                dir,
                reason,
                exact: false,
            },
        );
        self.atom_rows.insert(cache_key, slack);
        self.atom_slack_drop_reason(reason);
        slack
    }

    /// Like [`Self::cached_row_slack`] for strict comparisons: no
    /// normalization is applied when building the row (GCD division is
    /// value-preserving, but `normalize_expr`'s sign flip would reverse a
    /// strict inequality's direction), so the interned row is exactly
    /// `lhs - rhs` as given.
    pub(crate) fn cached_row_slack_strict(
        &mut self,
        lhs: &[(TermId, Rational64)],
        rhs: Rational64,
        dir: SlackDir,
        reason: TermId,
    ) -> VarId {
        let cache_key = (self.row_key_strict(lhs, rhs), reason);
        if let Some(&slack) = self.atom_rows.get(&cache_key)
            && self.simplex.row_defines_var(slack)
        {
            return slack;
        }
        let vars: Vec<(VarId, Rational64)> = lhs
            .iter()
            .map(|&(term, coef)| (self.intern(term), coef))
            .collect();
        let mut expr = LinExpr::from_terms(vars, -rhs);
        // Canonical integer rescaling, same as the non-strict path: the
        // factor is strictly positive, so neither the strict direction nor
        // the δ-encoding's satisfiability-equivalence is affected (a
        // positive rescaling of a row rescales its δ magnitudes, which the
        // ℚ[ε] framework admits – see `canonicalize_lin_form`).  Only the
        // SIGN-FLIP half of `normalize_expr` is forbidden here, and it is
        // not applied.
        super::super::simplex::canonicalize_lin_form(&mut expr.terms, &mut expr.constant);
        let integral = self.is_integral_form(&expr);
        let (slack, mode) = self.simplex.intern_row_reported(expr);
        if integral && self.intern_keeps_integrality(mode, slack) {
            self.int_vars.insert(slack);
        }
        // Recorded for the stranded-bound re-homing sweep like the
        // non-strict rows: a strict atom's row can be consumed by a pivot
        // exactly like any other, and its `slack < 0` bound then constrains
        // a free-floating variable – the constraint is dropped from the
        // live LP until the sweep re-asserts it.
        self.slack_forms.insert(
            slack,
            SlackForm {
                lhs: lhs.to_vec(),
                rhs,
                dir,
                reason,
                exact: false,
            },
        );
        self.atom_rows.insert(cache_key, slack);
        self.atom_slack_drop_reason(reason);
        slack
    }

    /// Intern a term as a variable
    pub fn intern(&mut self, term: TermId) -> VarId {
        if let Some(&var) = self.term_to_var.get(&term) {
            return var;
        }

        let var = self.simplex.new_var();
        // In LIA mode every interned term is Int-sorted, so every term
        // variable is integer-valued in every model.  The Gomory-cut
        // generator's integrality test and the branch-variable scan rely on
        // this set containing them.  Mixed mode does NOT blanket-mark here:
        // the sort of the term is not visible at this call site.  It marks
        // explicitly through [`Self::intern_integer`], which ALSO records the
        // term in [`Self::int_terms`] so the mark survives `reset()` – the
        // theory layer rebuilds its tableau from scratch on restarts and
        // replays literals through the sort-blind `assert_*` paths, and a
        // mark that lived only in the per-variable set would be lost to that
        // replay (re-interning `x:Int` as continuous).  An unmarked variable
        // is treated as continuous – the sound default (a relaxation).
        if matches!(self.mode, ArithMode::Lia)
            || (!matches!(self.mode, ArithMode::Lra) && self.int_terms.contains(&term))
        {
            self.int_vars.insert(var);
        }
        self.term_to_var.insert(term, var);
        self.var_to_term.push(term);
        let vi = var as usize;
        if vi >= self.var_term.len() {
            self.var_term.resize(vi + 1, None);
        }
        self.var_term[vi] = Some(term);
        var
    }

    /// Intern `term` as an **integer** variable.
    ///
    /// The caller must know the term is `Int`-sorted (or, for the
    /// bit-vector-as-bounded-integer encoding, that its values are
    /// integral).  In LIA mode this is identical to [`Self::intern`]; in
    /// mixed mode it is what puts the variable into the integer-variable set so
    /// Gomory cuts and branch-and-bound close its integrality gap; in LRA
    /// mode it behaves as [`Self::intern`] (the mode is a contract that no
    /// integer term appears; if one does anyway, marking it would only make
    /// the solver *more* exact, so the mark is kept for safety).
    ///
    /// The term is remembered in the integer-term registry, so a later plain
    /// [`Self::intern`] of the same term (e.g. from the theory layer's
    /// reset/replay) re-marks the fresh variable integer.
    pub fn intern_integer(&mut self, term: TermId) -> VarId {
        let var = self.intern(term);
        self.int_terms.insert(term);
        if !matches!(self.mode, ArithMode::Lra) {
            self.int_vars.insert(var);
        }
        var
    }

    /// Pin an integer-constant COLUMN to its exact value: the big-const
    /// abstraction (encode synthesizes a fresh free column for a folded
    /// constant that leaves `Rational64` width in every orientation – no
    /// λ can shrink a numerator, so powers of two only ever fix
    /// denominator width) historically left that column FLOATING.  A
    /// floating constant column makes the abstracted system a relaxation
    /// of the original: refutations stayed sound (an abstract conflict
    /// holds for every column value, in particular the constant's true
    /// value) but every `sat` rested on certification, and a model whose
    /// column drifted answered `unknown` after the evaluator refuted it
    /// (the gap survey's floating-constant slice).  The wide bound store
    /// (any width, exact comparisons) can carry the TRUE value as a
    /// singleton bound, which turns the abstraction into an exact
    /// representation: the column is the constant, at every scope where
    /// an atom using it is asserted.
    ///
    /// The reason is the constant term ITSELF, registered by the caller as
    /// a theory tautology (`a constant equals itself in every model`), so a
    /// conflict explanation citing the pin drops it from the learned
    /// clause knowingly – the clause stays entailed by the asserted atoms.
    ///
    /// Idempotent by BOUND INSPECTION, not a memo: bounds pop with the
    /// scope that asserted them, and the next assert of an atom using the
    /// column re-pins – a memo would skip that re-pin after a pop and let
    /// the column float again (the exact hazard this pin retires).
    pub fn pin_int_const(&mut self, term: TermId, value: num_rational::BigRational) {
        use super::super::delta::BigDeltaRational;
        let var = self.intern(term);
        // Marked before the idempotence return: the mark outlives the bounds
        // (a popped pin is re-pinned by the next atom that mentions the
        // column), and the re-homing sweep reads it for every bound.
        self.pinned_terms.insert(term);
        let exact = BigDeltaRational::real_only(value);
        let already_pinned = self
            .simplex
            .get_lower(var)
            .is_some_and(|b| b.value.cmp_big(&exact) == core::cmp::Ordering::Equal)
            && self
                .simplex
                .get_upper(var)
                .is_some_and(|b| b.value.cmp_big(&exact) == core::cmp::Ordering::Equal);
        if already_pinned {
            return;
        }
        let id = self.add_reason(term);
        self.simplex
            .set_lower_exact(var, exact.clone(), smallvec::smallvec![id]);
        self.simplex
            .set_upper_exact(var, exact, smallvec::smallvec![id]);
    }

    /// Whether every variable of `lhs` is a known-integer variable and every
    /// coefficient integral, so the linear form takes only integer values.
    /// Terms are interned first (idempotent) so the check never fails on a
    /// not-yet-interned term.
    pub(crate) fn lhs_is_integral(&mut self, lhs: &[(TermId, Rational64)]) -> bool {
        for (term, coef) in lhs {
            if coef.denom() != &1 {
                return false;
            }
            let var = self.intern(*term);
            if !self.int_vars.contains(&var) {
                return false;
            }
        }
        true
    }

    /// Whether `expr` is integer-valued in every model: integer constant,
    /// integer coefficients and every referenced variable known-integer.
    /// Used to decide whether a fresh row slack is an integer variable.
    pub(crate) fn is_integral_form(&self, expr: &LinExpr) -> bool {
        expr.constant.denom() == &1
            && expr
                .terms
                .iter()
                .all(|(v, c)| c.denom() == &1 && self.int_vars.contains(v))
    }

    /// Whether an interned row's slack may be integer-marked given HOW the
    /// intern produced it.  [`RowInternMode::Exact`] keeps the requested
    /// linear function (GCD canonicalization and basic-variable
    /// substitution are function-preserving, and the GCD division of an
    /// integral form stays integral), so an integral requested form makes
    /// the slack integer-valued.  [`RowInternMode::Rescaled`] defines the
    /// slack as `form / λ` for a positive width factor: the zero-bound
    /// constraints are unchanged, but integrality is NOT transferred –
    /// `3·2^62 + 1` rescaled by `1/52` takes value `1/52`.  The slack is
    /// integer-valued exactly when the RESCALED row is itself an integral
    /// form, which is checked directly here (the row is fresh: nothing
    /// pivots between the intern and this call).
    ///
    /// Why this matters: `gomory_cut` sources cuts from integer-marked
    /// tableau basics and `lia_branch_and_bound` splits
    /// `x ≤ ⌊x̄⌋ ∨ x ≥ ⌈x̄⌉` on them – both reason from `slack ∈ ℤ`, so a
    /// rescaled slack wrongly marked integer fabricates divisibility
    /// constraints (a Gomory cut over `(1 - s)/52` asserted `1 - s ≡ 0
    /// (mod 52)` with the axiom's own reason and refuted a `sat` goal:
    /// the arithmetic arc's item-54 false `unsat`).
    pub(crate) fn intern_keeps_integrality(&self, mode: RowInternMode, slack: VarId) -> bool {
        match mode {
            RowInternMode::Exact => true,
            RowInternMode::Rescaled => match self.simplex.defining_row(slack) {
                Some(row) => self.is_integral_form(row.as_ref()),
                None => false,
            },
        }
    }

    /// Add a reason and return its ID
    pub(crate) fn add_reason(&mut self, term: TermId) -> u32 {
        let id = self.reason_counter;
        self.reason_counter += 1;
        self.reasons.push(term);
        id
    }

    /// Normalize a linear expression
    ///
    /// Normalization performs:
    /// 1. Coefficient reduction: divide by GCD of all coefficients
    /// 2. Sorting: order terms by variable ID for canonical form
    /// 3. Sign normalization: ensure first coefficient (after sorting) is positive
    ///
    /// IMPORTANT: Step 3 is only safe for symmetric constraints (equalities).
    /// For inequalities (Le/Ge), sign normalization flips the direction and must
    /// NOT be applied.  Call `normalize_expr_no_sign` for those cases instead.
    pub(crate) fn normalize_expr(&self, expr: &mut LinExpr) {
        if expr.terms.is_empty() {
            return;
        }

        // Canonical integer rescaling (positive factor, both modes): keeps
        // large-constant assertions (e.g. every coefficient a multiple of
        // 10⁹) out of exact-rational pivot overflow.  Previously integer-mode
        // only, which left real-mode rows raw – the scaled `gap` LRA twins
        // overflowed `i64` pivots and bailed to `Unknown` (obligation fuzzer
        // finding 5; see `canonicalize_lin_form` for the soundness notes).
        super::super::simplex::canonicalize_lin_form(&mut expr.terms, &mut expr.constant);

        // Ensure first coefficient is positive – CHECKED: at an `i64::MIN`
        // coefficient or constant the negation does not fit; skipping the
        // flip keeps the same linear function (only the canonical form is
        // lost) and matches `row_key`'s identically-guarded flip.
        if let Some((_, c)) = expr.terms.first()
            && c.is_negative()
        {
            Self::try_flip_terms(&mut expr.terms, &mut expr.constant);
        }

        // Sort terms by variable ID for canonical form
        expr.terms.sort_by_key(|(v, _)| *v);
    }

    /// Normalize for inequalities: GCD reduction and sorting only.
    ///
    /// Sign normalization is deliberately omitted because negating an inequality
    /// expression reverses its direction (e.g., fa - fb <= 0 becomes fb - fa <= 0,
    /// which represents the opposite constraint fa >= fb).
    pub(crate) fn normalize_ineq_expr(&self, expr: &mut LinExpr) {
        if expr.terms.is_empty() {
            return;
        }

        // Canonical integer rescaling (positive factor, both modes) – same
        // rationale as `normalize_expr`, sign-preserving by construction.
        super::super::simplex::canonicalize_lin_form(&mut expr.terms, &mut expr.constant);

        // Sort terms by variable ID – safe because sorting doesn't change the sign
        // of the overall expression for inequalities (we don't negate afterwards).
        // NOTE: Sorting alone is also problematic because it reorders terms but the
        // sign is determined by all terms together.  We keep the sort for consistent
        // canonical form but do NOT apply the sign-flip step.
        expr.terms.sort_by_key(|(v, _)| *v);
    }

    /// The EXACT-intern arm shared by every `assert_*` entry whose `-rhs`
    /// does not fit `Rational64` (`rhs = i64::MIN`): the row `lhs - rhs`
    /// is built exactly in `BigRational` and interned through the shared
    /// rescale-or-capture discipline (`Simplex::intern_row_big_reported`) –
    /// a positive rescale into width keeps the FULL narrow machinery, a
    /// row beyond any scaling is captured exactly in the wide store with
    /// its zero-bound constraint intact.  The slack's `SlackForm` records
    /// the exact path so the stranded-bound sweep re-interns through it
    /// (the narrow re-intern's `-rhs` would wrap to a DIFFERENT row – the
    /// pre-fix release hazard this replaces).  This retires the former
    /// sticky-decline guard: the constraint is now represented wherever
    /// width allows and captured exactly otherwise, so no verdict is owed
    /// to a silent drop.
    pub(crate) fn intern_exact_row(
        &mut self,
        lhs: &[(TermId, Rational64)],
        rhs: Rational64,
        dir: SlackDir,
        reason: TermId,
    ) -> VarId {
        let mut big = super::super::simplex::BigLinExpr {
            constant: num_rational::BigRational::new(
                -num_bigint::BigInt::from(*rhs.numer()),
                num_bigint::BigInt::from(*rhs.denom()),
            ),
            terms: Vec::new(),
        };
        // The integrality of the REQUESTED form (mirrors
        // `is_integral_form` over the exact row): every coefficient
        // integral, every referenced variable integer-valued, and the
        // constant (`-rhs`) integral.
        let mut integral_requested = big.constant.denom() == &num_bigint::BigInt::from(1);
        for &(term, coef) in lhs {
            if coef.is_zero() {
                continue;
            }
            let var = self.intern(term);
            if coef.denom() != &1 || !self.int_vars.contains(&var) {
                integral_requested = false;
            }
            let cb = num_rational::BigRational::new(
                num_bigint::BigInt::from(*coef.numer()),
                num_bigint::BigInt::from(*coef.denom()),
            );
            match big.terms.iter_mut().find(|(v, _)| *v == var) {
                Some(slot) => slot.1 += cb,
                None => big.terms.push((var, cb)),
            }
        }
        let reason_id = self.add_reason(reason);
        let (slack, mode) = self.simplex.intern_row_big_reported(big);
        if integral_requested && self.intern_keeps_integrality(mode, slack) {
            self.int_vars.insert(slack);
        }
        self.slack_forms.insert(
            slack,
            SlackForm {
                lhs: lhs.to_vec(),
                rhs,
                dir,
                reason,
                exact: true,
            },
        );
        let _ = reason_id;
        slack
    }

    /// Record the propagation bound implied by a GENUINE `term = value`
    /// equality (a plain variable directly equated to a numeric constant),
    /// for use by cheap bound propagation.  SOUND: the bound is a direct,
    /// unconditional consequence of the asserted equality whose `reason` term
    /// is supplied – no EUF chain is involved, so the single-atom reason is
    /// sufficient.  Callers MUST verify the equality is genuine
    /// (`Var = IntConst/RealConst`) before calling.
    pub fn note_fixed_var(&mut self, term: TermId, value: Rational64, reason: TermId) {
        let var = self.intern(term);
        // Keep the reason REGISTERED (conflict explanations cite reason
        // ids; the tracker entry cites the immortal TERM, but `reasons`
        // consumers still expect the id to resolve).
        let reason_id = self.add_reason(reason);
        let _ = reason_id;
        let dr = DeltaRational::from_rational(value);
        self.prop_set_lower(var, dr, reason);
        self.prop_set_upper(var, dr, reason);
    }

    /// Collect the simplex variable ids of all interned (Int) terms, sorted for
    /// deterministic branching order.  Slack variables are excluded – we only
    /// branch on the original integer-sorted variables.
    pub(crate) fn interned_int_vars(&self) -> Vec<VarId> {
        // ONLY the variables actually known integer.  The name-and-body used
        // to disagree in mixed mode (the body returned every interned term
        // variable): branching on a `Real`-sorted variable with the integer
        // split `v \le k ∨ v \ge k+1` deletes the fractional values and
        // refutes real solutions that exist – e.g. `y:Real \u2208 (0,1)` has
        // no integer point, so the search would return a spurious `unsat`.
        // In pure LIA the filter is a no-op (every interned term is marked at
        // `intern`), so the trajectory there is unchanged.
        let mut vars: Vec<VarId> = self
            .var_to_term
            .iter()
            .filter_map(|term| self.term_to_var.get(term).copied())
            .filter(|&v| self.int_vars.contains(&v))
            .collect();
        vars.sort_unstable();
        vars.dedup();
        vars
    }
}
