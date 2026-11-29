//! `Simplex`: the pivot half of the implementation, split out of the parent
//! module so that file holds the struct, the configuration and construction only
//! (issue #64).

use super::*;

impl Simplex {
    /// Bland's-rule entering choice: the smallest-indexed eligible non-basic
    /// variable in the leaving variable's row (termination-guaranteed).
    pub(crate) fn find_bland_pivot_col(&self, basic_var: VarId, bound: &Bound) -> Option<VarId> {
        let terms = self.row_term_signs(basic_var)?;
        let mut best_var: Option<VarId> = None;
        for (var, sgn) in terms.iter() {
            if *sgn == 0 {
                continue;
            }
            let eligible = match bound.kind {
                BoundType::Lower => {
                    (*sgn > 0 && self.can_increase(*var)) || (*sgn < 0 && self.can_decrease(*var))
                }
                BoundType::Upper => {
                    (*sgn < 0 && self.can_increase(*var)) || (*sgn > 0 && self.can_decrease(*var))
                }
                _ => false,
            };
            if eligible && best_var.is_none_or(|cur| *var < cur) {
                best_var = Some(*var);
            }
        }
        best_var
    }

    /// Dual Simplex: Restore primal feasibility while maintaining dual feasibility
    ///
    /// The dual simplex algorithm is particularly efficient when:
    /// - After adding cuts in branch-and-bound (cuts make primal infeasible but dual stays feasible)
    /// - When resolving from a previously optimal basis after bound changes
    /// - For incremental solving where the problem structure changes slightly
    ///
    /// Unlike primal simplex which maintains primal feasibility and seeks optimality,
    /// dual simplex maintains dual feasibility (optimal reduced costs) and seeks primal feasibility.
    ///
    /// This is often faster than primal simplex after adding cutting planes because:
    /// - The dual remains feasible after most cuts
    /// - Only a few pivots are needed to restore primal feasibility
    /// - Warm-starting from the previous optimal basis is very effective
    ///
    /// Reference:
    /// - Dantzig, "Linear Programming and Extensions" (1963), Chapter 7
    /// - Bixby, "Implementing the Simplex Method" (2002)
    /// - Modern MIP solvers (CPLEX, Gurobi) use dual simplex as the primary LP solver
    pub fn dual_simplex(&mut self) -> Result<(), Vec<u32>> {
        self.resource_limit = false;
        self.update_assignment();
        if self.resource_limit {
            return Ok(());
        }
        for _ in 0..self.max_pivots {
            let Some((leaving_var, bound)) = self.find_violating() else {
                return Ok(());
            };
            let entering = self.find_dual_pivot_col(leaving_var, &bound);
            match entering {
                Some(entering_var) => {
                    if !self.pivot(
                        leaving_var,
                        entering_var,
                        SnapBound::from_violated(bound.kind),
                    ) {
                        return Ok(());
                    }
                }
                None => {
                    return Err(self.explain_conflict(leaving_var, &bound));
                }
            }
        }
        self.resource_limit = true;
        Ok(())
    }

    /// Find entering variable for dual simplex (maintains dual feasibility)
    ///
    /// Given a leaving variable (basic var violating bounds), find a non-basic variable
    /// to enter the basis such that:
    /// 1. The pivot reduces the bound violation
    /// 2. Dual feasibility is maintained (reduced costs stay optimal)
    ///
    /// For leaving variable x_i with row: x_i = c + sum(a_j * x_j)
    ///
    /// If x_i < lower_i (too small):
    /// - Need to increase x_i
    /// - Choose x_j with a_j > 0 (increases x_i) and can increase
    /// - Or x_j with a_j < 0 (decreases moves x_i up) and can decrease
    ///
    /// If x_i > upper_i (too large):
    /// - Need to decrease x_i
    /// - Choose x_j with a_j < 0 (increases x_j decreases x_i) and can increase
    /// - Or x_j with a_j > 0 (decreases x_j decreases x_i) and can decrease
    ///
    /// Among eligible variables, choose the one that maintains dual feasibility.
    /// This typically means choosing the variable with the smallest ratio of:
    /// (change in objective) / (change in constraint violation)
    ///
    /// For now, we use a simple rule: choose the first eligible variable (Bland's rule for dual)
    pub(crate) fn find_dual_pivot_col(&self, leaving_var: VarId, bound: &Bound) -> Option<VarId> {
        let terms = self.row_term_signs(leaving_var)?;
        let mut best_var = None;
        for (var, sgn) in terms.iter() {
            if *sgn == 0 {
                continue;
            }
            let can_increase = self.can_increase(*var);
            let can_decrease = self.can_decrease(*var);
            let is_eligible = match bound.kind {
                BoundType::Lower => (*sgn > 0 && can_increase) || (*sgn < 0 && can_decrease),
                BoundType::Upper => (*sgn < 0 && can_increase) || (*sgn > 0 && can_decrease),
                _ => false,
            };
            if is_eligible {
                best_var = match best_var {
                    None => Some(*var),
                    Some(current) if *var < current => Some(*var),
                    Some(current) => Some(current),
                };
            }
        }
        best_var
    }

    pub(crate) fn find_violating(&mut self) -> Option<(VarId, Bound)> {
        if self.basic_list.len() != self.tableau.len() {
            self.basic_list_rebuild();
        }
        // Deferred clone: track the winning (var, side) and materialize the
        // `Bound` exactly once, at return.  The winner is the smallest
        // violating var id, which depends only on the violator set – not on
        // iteration order – so the selection (and the returned bound) is
        // identical to the historical eager-clone loop, without cloning a
        // `Bound` (value + reason list) per violating row on the way there.
        // A `None` from the final lookup is impossible (the winner's side
        // was just read as `Some`), but is answered honestly rather than
        // fabricated.
        let mut winner: Option<(VarId, bool)> = None;
        for &var in &self.basic_list {
            let idx = var as usize;
            let val = self.assignment[idx];
            let is_lower = if let Some(lo) = &self.lower[idx]
                && lo.value.cmp_narrow(&val) == core::cmp::Ordering::Greater
            {
                true
            } else if let Some(hi) = &self.upper[idx]
                && hi.value.cmp_narrow(&val) == core::cmp::Ordering::Less
            {
                false
            } else {
                continue;
            };
            if winner.as_ref().is_none_or(|(v, _)| var < *v) {
                winner = Some((var, is_lower));
            }
        }
        let (var, is_lower) = winner?;
        let bound = if is_lower {
            self.lower[var as usize].as_ref()
        } else {
            self.upper[var as usize].as_ref()
        };
        bound.map(|b| (var, b.clone()))
    }

    pub(crate) fn find_pivot_col(&self, basic_var: VarId, bound: &Bound) -> Option<VarId> {
        let terms = self.row_term_signs(basic_var)?;
        // (non-free dependents, column length, variable) – smaller is better.
        // z3's order (`find_beneficial_entering_tableau_rows`, the rule the
        // doc on `row_term_signs` states).  The column length was tried
        // first: a chain `x_0 < x_1 < … < x_n` then pivots `x_{k+1}` in
        // before `x_k` and its rows stay short – the `Real` chain fell from
        // 228 G to 5.8 G instructions at n = 1,000 – but the `Int` chain
        // kept its cubic term and a relation-join cell of the suite lost its
        // `sat` to a budget one trajectory earlier than it found it, so the
        // order stays z3's and the measurement is in the study (issue #73).
        let mut best: Option<(usize, usize, VarId)> = None;
        for (var, sgn) in terms.iter() {
            if *sgn == 0 {
                continue;
            }
            let is_eligible = match bound.kind {
                BoundType::Lower => {
                    (*sgn > 0 && self.can_increase(*var)) || (*sgn < 0 && self.can_decrease(*var))
                }
                BoundType::Upper => {
                    (*sgn < 0 && self.can_increase(*var)) || (*sgn > 0 && self.can_decrease(*var))
                }
                _ => false,
            };
            if !is_eligible {
                continue;
            }
            let non_free_deps = self.num_nonfree_basic_dependents(*var, best.map(|b| b.0));
            let col_len = self.columns.get(var).map_or(0usize, |c| c.len());
            let better =
                best.is_none_or(|(bd, bl, bv)| (non_free_deps, col_len, *var) < (bd, bl, bv));
            if better {
                best = Some((non_free_deps, col_len, *var));
            }
        }
        best.map(|(_, _, v)| v)
    }

    /// Number of *non-free* basic variables (capped at `cap + 1`) whose
    /// tableau rows reference `var` – Z3's
    /// `get_num_of_not_free_basic_dependent_vars`.  "Non-free" = carries at
    /// least one finite bound; a free basic dependent absorbs any value
    /// change without becoming infeasible, so it does not count against the
    /// candidate.
    pub(crate) fn num_nonfree_basic_dependents(&self, var: VarId, cap: Option<usize>) -> usize {
        let Some(col) = self.columns.get(&var) else {
            return 0;
        };
        let limit = cap.map_or(usize::MAX, |c| c.saturating_add(1));
        let mut count = 0usize;
        for &row in col.iter() {
            let idx = row as usize;
            if idx < self.lower.len() && (self.lower[idx].is_some() || self.upper[idx].is_some()) {
                count += 1;
                if count >= limit {
                    break;
                }
            }
        }
        count
    }

    /// Check if a variable can be increased
    ///
    /// Wide-point aware: a variable parked in the wide point store has a
    /// stale-by-design `assignment` entry (it rests at a bound beyond
    /// `Rational64` width), so the eligibility comparison must read its
    /// EXACT point.  Reading the stale entry answered the wrong question in
    /// both directions – "cannot increase" declined a repairable state
    /// (the wide-repair NOCOL class), and "can increase" pivoted a
    /// variable already resting at its bound.
    #[inline]
    pub(crate) fn can_increase(&self, var: VarId) -> bool {
        let idx = var as usize;
        match &self.upper[idx] {
            Some(hi) => {
                if let Some(w) = self.wide_points.get(&var) {
                    hi.value.cmp_big(w) == core::cmp::Ordering::Greater
                } else {
                    hi.value.cmp_narrow(&self.assignment[idx]) == core::cmp::Ordering::Greater
                }
            }
            None => true,
        }
    }

    /// Check if a variable can be decreased (wide-point aware; see
    /// [`Self::can_increase`]).
    #[inline]
    pub(crate) fn can_decrease(&self, var: VarId) -> bool {
        let idx = var as usize;
        match &self.lower[idx] {
            Some(lo) => {
                if let Some(w) = self.wide_points.get(&var) {
                    lo.value.cmp_big(w) == core::cmp::Ordering::Less
                } else {
                    lo.value.cmp_narrow(&self.assignment[idx]) == core::cmp::Ordering::Less
                }
            }
            None => true,
        }
    }

    /// Perform a pivot operation.
    ///
    /// `Rational64` is `i64`-backed: repeated pivoting can grow numerators
    /// and denominators without bound (the classic fraction-free-elimination
    /// blowup), and `num-rational`'s arithmetic operators do not check for
    /// overflow -- they panic in debug builds and silently wrap to a wrong
    /// coefficient in release builds. To avoid both, every coefficient
    /// computed here goes through the `checked_*_r64` helpers, and the pivot
    /// is fully validated (via a `i128`-checked dry run) BEFORE any tableau
    /// state is mutated: an overflow anywhere aborts the pivot with no
    /// partial mutation, matching the pre-existing `resource_limit` "give up
    /// honestly" contract used for pivot-budget exhaustion. Returns `false`
    /// iff the pivot could not be completed (overflow, or a broken tableau
    /// invariant), in which case `resource_limit` is set so callers report
    /// `Unknown` rather than trusting a fabricated/partial result.
    ///
    /// Not `#[must_use]`: `simplex_opt.rs`'s optimization-direction pivot
    /// loop currently ignores the outcome (pre-existing behavior, out of
    /// this module's scope to change) and relies on the subsequent
    /// pivot-budget/optimality bookkeeping to notice a stalled search.
    pub(crate) fn pivot(&mut self, basic_var: VarId, nonbasic_var: VarId, snap: SnapBound) -> bool {
        // The `assignment_current` flag is the "this vector needs a full
        // re-derivation before it may be consumed" mark, and `check` is not
        // the only consumer: rows can be *added* while the flag is down (a
        // pop sets it, and the div/mod/abs axiom feed adds rows right after),
        // which leaves the new slack's entry at its `zero()` default –
        // `intern_row_cached` only computes it when the flag is up – and the
        // pivot-driven paths that run before the next `check`
        // (`propagate_bounds` / `tighten_bounds` / the SOI drivers) would
        // then read, propagate, and DECIDE on a stale value.  (This is not
        // hypothetical: the div/mod differential test hit exactly that,
        // `assignment[71] = 0` against a row evaluating to -3.)  Honoring
        // the flag here, at the single choke point every pivot passes
        // through, restores the contract for every caller at the cost of one
        // branch; `crash_basis` is the same re-derivation `check` performs
        // when it sees the flag, so no new invariant is introduced.
        if !self.assignment_current {
            self.crash_basis();
            if self.resource_limit {
                // The re-derivation overflowed (`update_assignment`'s checked
                // path): same contract as a mid-pivot overflow below – no
                // structural mutation happened, and the flag makes every
                // caller report `Unknown`.
                return false;
            }
        }

        #[cfg(feature = "profiling")]
        let _timer = ScopedTimer::new(ProfilingCategory::SimplexPivot);
        // The entering variable's defining row: checked fixed-width first
        // (the fast path), exact `BigRational` retry on any intermediate
        // overflow (intermediates of `-c/coef` legitimately overflow while
        // the finals fit – magnitudes and denominators cancel), and – the
        // dual-width entering side – an UNNARROWED exact row as the last
        // resort: a mixed-magnitude row (coefficients `1` and `2^63`)
        // makes the solved form's quotients irreducibly past `i64`, and
        // the entering variable's row then lives in the wide store with
        // every substitution through it exact. Only a division by zero
        // declines through `resource_limit`.
        //
        // A WIDE leaving basic takes the same route one level up: its
        // defining row lives in the wide store, so the solve runs exactly
        // over `BigRational` from the start (the wide-driven repair step –
        // without it, a violated wide row whose achievable range overlaps
        // its window could never be repaired).
        let mut leaving_row_is_wide = false;
        // PHASE 3: an integer-form leaving row's solved form is BORN
        // integer (see `born_entering_row`) – exact-and-narrow by
        // construction, zero gcds, and the entering row's canonical form
        // is never built on this path at all.  Lin/LinNoInt and wide
        // leaving rows keep the historical chain below.
        let (new_expr, entering_wide, born_int): (
            Option<LinExpr>,
            Option<BigLinExpr>,
            Option<IntRow>,
        ) = if let Some(TableRow::Int(leaving_row)) = self.tableau.get(&basic_var) {
            // Share the row: the historical `.cloned()` deep-copied every
            // non-Int leaving row's `LinExpr` just to pattern-match here.
            let leaving_int = Arc::clone(leaving_row);
            let Some(n_e) = leaving_int.numerator_of(nonbasic_var) else {
                self.resource_limit = true;
                return false;
            };
            (
                None,
                None,
                Some(born_entering_row(
                    &leaving_int,
                    n_e,
                    basic_var,
                    nonbasic_var,
                )),
            )
        } else if let Some(expr) = self.row_lin(basic_var) {
            let Some(coef) = expr
                .terms
                .iter()
                .find(|(v, _)| *v == nonbasic_var)
                .map(|(_, c)| *c)
            else {
                self.resource_limit = true;
                return false;
            };
            match Self::build_pivot_expr(&expr, coef, basic_var, nonbasic_var)
                .or_else(|| Self::build_pivot_expr_exact(&expr, coef, basic_var, nonbasic_var))
            {
                Some(e) => (Some(e), None, None),
                None => match Self::build_pivot_expr_big(&expr, coef, basic_var, nonbasic_var) {
                    Some(w) => (None, Some(w), None),
                    None => {
                        self.resource_limit = true;
                        return false;
                    }
                },
            }
        } else if let Some(wexpr) = self.wide_rows.get(&basic_var).cloned() {
            let Some(coef_b) = wexpr
                .terms
                .iter()
                .find(|(v, _)| *v == nonbasic_var)
                .map(|(_, c)| c.clone())
            else {
                self.resource_limit = true;
                return false;
            };
            if coef_b.is_zero() {
                self.resource_limit = true;
                return false;
            }
            let entering_big =
                Self::build_pivot_expr_big_wide(&wexpr, &coef_b, basic_var, nonbasic_var);
            // WIDE-LEAVING pivot: the leaving basic's `assignment` entry is
            // stale BY DESIGN (the wide store's value is only exact through
            // `eval_big_raw`), so the snap delta computed from it is NOT
            // the variable's true move – delta-propagating that delta into
            // the substituted rows' entries fabricates their values (the
            // delta-vs-reeval canary caught it live: `got` accumulated the
            // stale-based delta while the exact substitution had already
            // moved the true value).  Every row rewritten by THIS pivot
            // therefore takes the `was_wide` contract: the delta loop
            // skips it and the commit recomputes its entry from the new
            // row exactly – item 43's narrow-back discipline, applied to
            // the wide-LEAVING side.
            leaving_row_is_wide = true;
            match Self::narrow_big_lin(&entering_big) {
                Some(narrow) => (Some(narrow), None, None),
                None => (None, Some(entering_big), None),
            }
        } else {
            self.resource_limit = true;
            return false;
        };
        // The exact entering row in wide form – LAZY (Phase 3): only the
        // cold-tail consumers (the wide-row substitution branch and the
        // exact fallback below) ever need it; the fraction-free and born
        // paths never do.  Building it eagerly would pay per-term
        // `BigRational` reductions on every pivot for a fallback the hot
        // path no longer takes.
        //
        // The entering row's fraction-free encoding: the BORN row itself
        // on the Phase-3 path (no `int_row_from_lin` build at all), the
        // lcm build on the canonical path; `None` when wide or over the
        // [`INT_ROW_BUDGET`] width – then every row keeps its historical
        // per-term rational path this pivot.
        let mut entering_big_cell = entering_wide.clone();
        // The entering row's integer form, built at most once and only when
        // a row of the column asks for it: an all-integer pivot (every
        // difference-logic and unit-coefficient problem) never does, and the
        // eager build was one row per pivot for nothing (issue #73).
        let mut entering_int_cell: Option<Option<IntRow>> = None;
        // Whether the entering row carries a fraction at all – readable
        // without its integer form, whose `denom > 1` says exactly this.
        let entering_has_fraction = match (&born_int, &new_expr, &entering_wide) {
            (Some(born), _, _) => born.denom > 1,
            (None, Some(expr), None) => lin_has_fraction(expr),
            _ => true,
        };
        macro_rules! entering_int {
            () => {
                entering_int_cell
                    .get_or_insert_with(|| {
                        born_int.clone().or_else(|| {
                            if entering_wide.is_none() {
                                new_expr.as_ref().and_then(int_row_from_lin)
                            } else {
                                None
                            }
                        })
                    })
                    .as_ref()
            };
        }
        // Collect the rows that reference the entering column – in O(column)
        // via the column index rather than a full-tableau scan – and compute
        // their substituted content into `row_updates` WITHOUT mutating the
        // tableau: every coefficient goes through the checked rational
        // helpers, and an overflow anywhere aborts the pivot with NO partial
        // mutation (the transactional validate-then-commit contract callers
        // and the overflow regression test rely on).
        //
        let mut row_updates: Vec<(VarId, TableRow, bool)> = Vec::new();
        let mut wide_updates: Vec<(VarId, BigLinExpr)> = Vec::new();
        if let Some(col) = self.columns.get(&nonbasic_var).cloned() {
            for &var in col.iter() {
                if var == basic_var {
                    continue;
                }
                // WIDE rows are rewritten too – skipping them would leave a
                // stale exact row, which is unsound (the row's meaning must
                // track the substitution). Their coefficient of the entering
                // variable is exact, so the substitution runs exactly and
                // the result lands wherever representability allows.
                //
                // A wide-origin row's ASSIGNMENT entry is not maintained by
                // delta propagation (the wide store's value is only
                // re-derived by `update_assignment`'s wide pass, and an
                // unrepresentable value leaves the entry stale on purpose) –
                // so when the substitution NARROWS the row back into the
                // tableau, the commit must recompute the entry from the new
                // row instead of trusting it (`was_wide` below). Trusting it
                // was the wide-coefficient false-`unsat` of 2026-09-15: the
                // stale entry then received the snap deltas and drove a
                // phony violation through `explain_conflict`.
                if !self.tableau.contains_key(&var)
                    && let Some(wrow) = self.wide_rows.get(&var).cloned()
                    && let Some((_, sc_b)) = wrow
                        .terms
                        .iter()
                        .find(|(v, _)| *v == nonbasic_var)
                        .map(|(v, c)| (*v, c.clone()))
                {
                    let updated = Self::substitute_big_row(
                        &wrow,
                        &sc_b,
                        entering_big_cell
                            .get_or_insert_with(|| entering_big_from(&new_expr, &born_int)),
                        nonbasic_var,
                    );
                    match Self::narrow_big_lin(&updated) {
                        Some(narrow) => {
                            // Commit-time negative marker (the same build
                            // the cache paid): buildable -> retryable `Lin`,
                            // else `LinNoInt`.
                            let committed = if lin_int_form_fits(&narrow) {
                                TableRow::Lin(Arc::new(narrow))
                            } else {
                                TableRow::LinNoInt(Arc::new(narrow))
                            };
                            row_updates.push((var, committed, true));
                        }
                        None => wide_updates.push((var, updated)),
                    }
                    continue;
                }
                let Some(entry) = self.tableau.get(&var) else {
                    continue;
                };
                // FRACTION-FREE FAST PATH (the Bareiss layer, integer-tableau
                // native): a row already stored in its integer form
                // substitutes WITHOUT materializing – integer mul-sub +
                // one row-level gcd chain, and the RESULT commits as an
                // `Int` row (the canonical write-back deferred to the
                // first coefficient read; the churn mass re-substitutes
                // rows far more often than anything reads them, so the
                // deferral collapses the write-back floor).
                //
                // GATE – at least one side must carry a fraction: an
                // all-INTEGRAL substitution is already gcd-free on the
                // historical path (`try_add_term_mul`'s integer fast
                // path), where the fraction-free form's `i128` numerators
                // are pure tax (measured: the integral cells regressed
                // ~1.1x ungated).  An integral x integral substitution
                // stays integral, so the gate is stable across pivots.
                if let TableRow::Int(r_int) = &entry
                    && (r_int.denom > 1 || entering_has_fraction)
                    && let Some(e_int) = entering_int!()
                    && let Some(n_e) = r_int.numerator_of(nonbasic_var)
                    && let Some(new_int) = substitute_row_ff(r_int, n_e, e_int, nonbasic_var)
                {
                    row_updates.push((var, TableRow::Int(Arc::new(new_int)), leaving_row_is_wide));
                    continue;
                }
                // Canonical view for the paths below (a fresh Lin row, a
                // negative LinNoInt row, or a materialized Int row whose
                // ff declined).
                let row = match &entry {
                    TableRow::Lin(arc) | TableRow::LinNoInt(arc) => arc.clone(),
                    TableRow::Int(int_row) => Arc::new(materialize_lin(int_row)),
                };
                let Some(sc) = row
                    .terms
                    .iter()
                    .find(|(v, _)| *v == nonbasic_var)
                    .map(|(_, c)| *c)
                else {
                    continue;
                };
                // A buildable-but-unbuilt (Lin) row takes its one-shot ff
                // attempt through a freshly built integer form – the
                // build's cost replaces the write-back it saves, and a
                // success turns the row Int-native for every later pivot.
                if entering_wide.is_none()
                    && matches!(entry, TableRow::Lin(_))
                    // The gate before the build: with no fraction on
                    // either side the built row's only reader is this
                    // condition, and it declines – the build is not made.
                    && (lin_has_fraction(&row) || entering_has_fraction)
                    && let Some(e_int) = entering_int!()
                    && let Some(r_int) = int_row_from_lin(&row)
                    && let Some(n_e) = r_int.numerator_of(nonbasic_var)
                    && let Some(new_int) = substitute_row_ff(&r_int, n_e, e_int, nonbasic_var)
                {
                    row_updates.push((var, TableRow::Int(Arc::new(new_int)), leaving_row_is_wide));
                    continue;
                }
                // Same fast-then-exact discipline as the entering row: the
                // substitution's intermediates (`sc·const`, merged
                // coefficients) can exceed `i64` while every final of the
                // substituted row fits – cancellation across terms – so the
                // `BigRational` retry recovers the row and only a genuinely
                // wide row declines the pivot.
                // Fast-then-exact, and a genuinely wide result no longer
                // declines the pivot: the exact row lands in the wide store
                // (`wide_updates`) with its meaning intact – pivoting and
                // propagation skip it, its value is re-derived exactly.
                // Only the ENTERING row must be narrow (the pivot machinery
                // is `LinExpr`-shaped); a wide entering row is what
                // `resource_limit` remains for.
                let fast = match (&new_expr, entering_wide.is_some()) {
                    (Some(e), false) => Self::substitute_row_fast(&row, sc, e, nonbasic_var),
                    _ => None, // wide entering row: no narrow fast path
                };
                if let Some(fast) = fast {
                    // Commit-time negative marker: the same int-form build
                    // the cache paid, now deciding Lin (retryable) vs
                    // LinNoInt (the over-budget tail never rebuilds).
                    let committed = if lin_int_form_fits(&fast) {
                        TableRow::Lin(Arc::new(fast))
                    } else {
                        TableRow::LinNoInt(Arc::new(fast))
                    };
                    row_updates.push((var, committed, leaving_row_is_wide));
                } else {
                    let exact = Self::substitute_row_big(
                        &row,
                        sc,
                        entering_big_cell
                            .get_or_insert_with(|| entering_big_from(&new_expr, &born_int)),
                        nonbasic_var,
                    );
                    match Self::narrow_big_lin(&exact) {
                        Some(new_row) => {
                            let committed = if lin_int_form_fits(&new_row) {
                                TableRow::Lin(Arc::new(new_row))
                            } else {
                                TableRow::LinNoInt(Arc::new(new_row))
                            };
                            row_updates.push((var, committed, leaving_row_is_wide));
                        }
                        None => {
                            wide_updates.push((var, exact));
                        }
                    }
                }
            }
        }
        // Targeted assignment update.  After a pivot the *only* variable
        // whose value changes is `basic_var` (it leaves the basis and is
        // snapped to a bound); every other nonbasic keeps its value, so a
        // basic variable's assignment changes only if its (new) row references
        // `basic_var`.  Those are exactly the entering variable's new row
        // (`new_expr`) and the rows just rewritten by substitution
        // (`row_updates`).  Recomputing every basic – as the old full
        // `update_assignment()` did – was pure waste and the dominant cost:
        // ~40-52% of QF_UFLIA runtime was `Ratio::mul`/`reduce` driven by that
        // per-pivot full re-evaluation.
        let leaving = basic_var as usize;
        let mut snap_delta: Option<DeltaRational> = None;
        if leaving < self.assignment.len() {
            // Snap the now-nonbasic leaving var to the bound its DRIVER
            // chose (see `SnapBound` – the caller passes the semantics; the
            // historical behavior snapped lower-preferred unconditionally,
            // which overshoots every upper-bound repair and livelocked
            // mirrored rows on the `wisas_xs_8_13` bound set).
            let snapped = {
                let lo = self.lower.get(leaving).and_then(|o| o.as_ref());
                let hi = self.upper.get(leaving).and_then(|o| o.as_ref());
                match snap {
                    SnapBound::Lower => lo
                        .map(|b| b.value.clone())
                        .or_else(|| hi.map(|b| b.value.clone())),
                    SnapBound::Upper => hi
                        .map(|b| b.value.clone())
                        .or_else(|| lo.map(|b| b.value.clone())),
                    SnapBound::LowerPreferred => lo
                        .map(|b| b.value.clone())
                        .or_else(|| hi.map(|b| b.value.clone())),
                }
            };
            if let Some(v) = snapped {
                let old = self.assignment[leaving];
                // Exact snap: a WIDE target lands in the wide point store
                // (with the staleness flag – the delta loop below must not
                // propagate from a fabricated stand-in), a narrow target
                // is the historical fast path (checked snap delta).
                match v.narrow() {
                    Some(vn) => {
                        if vn != old {
                            // Checked: the snap delta feeds the delta
                            // propagation, and the subtraction itself can
                            // leave `i64` width on wide searches – refuse
                            // to wrap (a wrapped delta would corrupt every
                            // dependent assignment) and defer to the full
                            // re-derivation instead.
                            match checked_sub_delta(vn, old) {
                                Some(d) => snap_delta = Some(d),
                                None => self.assignment_current = false,
                            }
                        }
                        self.assignment[leaving] = vn;
                        self.wide_points.remove(&(leaving as VarId));
                    }
                    None => {
                        self.wide_points.insert(leaving as VarId, v.to_big());
                        self.assignment_current = false;
                    }
                }
            }
        }
        let entering = nonbasic_var as usize;
        if entering < self.assignment.len() {
            let entering_val = match (&new_expr, entering_wide.as_ref()) {
                (Some(e), _) => self.eval_expr(e),
                (None, Some(w)) => self.eval_big_expr(w),
                // The born-integer entering row: the integer evaluator
                // (zero-gcd fast path on integral assignments).
                (None, None) => born_int.as_ref().and_then(|b| self.eval_int_expr(b)),
            };
            match entering_val {
                Some(v) => self.assignment[entering] = v,
                None => self.assignment_current = false,
            }
        }
        // Update the edited rows' basic variables by DELTA propagation
        // instead of re-evaluating each row.  A substituted row is the same
        // linear function of the same original variables, so at the pre-snap
        // point its value is unchanged; the only input that moved is the
        // snapped `basic_var`, so `value += Δ · coef(basic_var in new_row)` –
        // one multiply-add per row – reproduces `eval_expr(new_row)` exactly
        // (exact rationals: no rounding) at a fraction of the pivots' cost
        // (the full re-evaluation was the top arithmetic consumer on dense
        // CAV/QF_LIA rows).
        if let Some(delta) = snap_delta {
            for (var, new_form, was_wide) in &row_updates {
                let vi = *var as usize;
                if vi >= self.assignment.len() {
                    continue;
                }
                if *was_wide {
                    // The entry this delta would update is NOT maintained
                    // for a wide-origin row (its value was only ever
                    // re-derived by the wide pass, and an unrepresentable
                    // one left it stale on purpose): the commit recomputes
                    // it from the new row instead. Propagating a delta from
                    // an untrusted base is how the wide-coefficient
                    // false-`unsat` fabricated its violation.
                    continue;
                }
                // A row referencing a WIDE-POINT non-basic propagates from
                // a stale entry for that term – the same fabrication the
                // `was_wide` skip guards, on the term side (caught live by
                // the delta-vs-reeval canary on the rehome regression:
                // `got` accumulated over the stale entry while `want`'s
                // exact evaluation read the point).  Skip the incremental
                // update; the commit's exact recomputation owns the entry.
                if !self.wide_points.is_empty()
                    && new_form.any_var(&|v| self.wide_points.contains_key(&v))
                {
                    self.assignment_current = false;
                    continue;
                }
                // The leaving basic's coefficient in the new row, read
                // from whichever form the row committed in (one gcd for
                // an Int row – the deferred write-back's only per-pivot
                // residual).
                let coef_opt = match new_form {
                    TableRow::Lin(row) | TableRow::LinNoInt(row) => row
                        .terms
                        .iter()
                        .find(|(v, _)| *v == basic_var)
                        .map(|(_, c)| *c),
                    TableRow::Int(row) => row
                        .numerator_of(basic_var)
                        .and_then(|n| checked_ratio_i128(n, row.denom as i128)),
                };
                if let Some(coef) = coef_opt {
                    // Checked delta arithmetic: a silent overflow here would
                    // corrupt every later decision built on this assignment.
                    if let Some(d) = checked_mul_delta(delta, coef)
                        && let Some(sum) = checked_add_delta(self.assignment[vi], d)
                    {
                        #[cfg(debug_assertions)]
                        {
                            let want = self.eval_expr(&new_form.lin_owned());
                            debug_assert!(
                                want.is_none_or(|w| w == sum),
                                "delta propagation mismatch: delta={delta:?} coef={coef:?} got={sum:?} want={want:?}"
                            );
                        }
                        // `NIXIE_DELTA_VERIFY` (the delta-vs-reeval canary
                        // the stamps debugging ran live): re-evaluate the
                        // substituted row exactly and reconcile – the exact
                        // evaluation always wins, so a reachable
                        // incremental/exact disagreement (item 85 in the
                        // wide-literal study: the stamps trajectory exposed
                        // one, off by exactly 1/2, before the three store
                        // defects were fixed) degrades into a corrected
                        // entry instead of a silently corrupted assignment.
                        // The re-evaluation is the cost the incremental path
                        // exists to avoid, hence opt-in.
                        if self.delta_verify
                            && let Some(want) = self.eval_expr(&new_form.lin_owned())
                            && want != sum
                        {
                            // The canary's AUDIBLE trip (item 85's proof
                            // obligation makes the evidence gatherable): a
                            // reachable incremental/exact disagreement.  The
                            // exact value still wins (the reconciliation is
                            // unchanged); the print is what a corpus sweep
                            // or a differential run watches for.
                            tracing::debug!(
                                "[delta-verify reconcile v{vi}: delta-said={sum:?} exact={want:?}]"
                            );
                            self.assignment[vi] = want;
                        } else {
                            self.assignment[vi] = sum;
                        }
                    } else {
                        // Overflow: refuse to guess a value.  Mark the
                        // assignment stale so the next `check()` re-derives
                        // everything from the tableau.
                        self.assignment_current = false;
                    }
                }
            }
        }

        // Column index maintenance: the leaving variable's row is gone, the
        // entering variable gained a row, the edited rows dropped their
        // reference to the entering variable and gained ones to the leaving
        // variable (plus any other term `new_expr` substituted in).
        if let Some(old_row) = self.tableau.get(&basic_var) {
            let old_terms: SmallVec<[VarId; 4]> = old_row.term_vars();
            for v in old_terms {
                // Exact column index + basic row ⇒ `v`'s column holds
                // `basic_var` exactly once; drop without the position scan.
                self.column_drop_known(v, basic_var);
            }
        }
        // A WIDE leaving basic's row leaves the wide store the same way a
        // narrow leaving row leaves the tableau (its terms' columns drop it
        // as row owner).
        if let Some(old_wide) = self.wide_rows.get(&basic_var).cloned() {
            for (v, _) in &old_wide.terms {
                self.column_drop_known(*v, basic_var);
            }
        }
        self.rows_ver = self.rows_ver.wrapping_add(1);
        self.tableau.remove(&basic_var);
        self.basic_list_remove(basic_var);
        // The leaving row's fraction-free encoding dies with the row (the
        // VarId is never a row owner again – ids are not recycled).
        self.rows_ver = self.rows_ver.wrapping_add(1);
        self.wide_rows.remove(&basic_var);
        match (new_expr, entering_wide, born_int) {
            (_, _, Some(born)) => {
                // The born-integer entering row: commits in its integer
                // form – the canonical row materializes lazily like any
                // other (Phase 3's last piece: the hot path never builds
                // the entering row's canonical form).  The row is inserted
                // first and its terms read from the `Arc` – no per-pivot
                // term-list copy.
                let entering_terms: SmallVec<[VarId; 4]> =
                    born.terms.iter().map(|(v, _)| *v).collect();
                self.rows_ver = self.rows_ver.wrapping_add(1);
                self.retire_wide_point(nonbasic_var);
                self.tableau
                    .insert(nonbasic_var, TableRow::Int(Arc::new(born)));
                self.basic_list_insert(nonbasic_var);
                for v in entering_terms {
                    self.column_push_known(v, nonbasic_var);
                }
            }
            (Some(new_expr), _, None) => {
                let entering_terms: SmallVec<[VarId; 4]> =
                    new_expr.terms.iter().map(|(v, _)| *v).collect();
                self.rows_ver = self.rows_ver.wrapping_add(1);
                // The entering variable is now BASIC with this defining row:
                // retire any wide point from a previous nonbasic life.
                self.retire_wide_point(nonbasic_var);
                let entering_arc = Arc::new(new_expr);
                self.tableau
                    .insert(nonbasic_var, TableRow::Lin(entering_arc));
                self.basic_list_insert(nonbasic_var);
                for v in entering_terms {
                    // The entering variable had no row before, so no column
                    // listed it as a row owner; push without the membership
                    // scan.  (Terms it references may already list OTHER
                    // rows – that is a different key, untouched here.)
                    self.column_push_known(v, nonbasic_var);
                }
            }
            (None, Some(wide), None) => {
                // The dual-width entering side: the entering variable's
                // row lives exactly in the wide store (pivoting and
                // propagation skip it; its value is re-derived exactly).
                self.rows_ver = self.rows_ver.wrapping_add(1);
                // Entering and wide-basic: same retirement (the wide point
                // would shadow this row in every exact read).
                let entering_terms: SmallVec<[VarId; 4]> =
                    wide.terms.iter().map(|(v, _)| *v).collect();
                self.rows_ver = self.rows_ver.wrapping_add(1);
                self.retire_wide_point(nonbasic_var);
                self.wide_rows.insert(nonbasic_var, wide);
                for v in entering_terms {
                    self.column_push_known(v, nonbasic_var);
                }
                self.assignment_current = false;
            }
            (None, None, None) => {}
        }
        // Commit the substituted rows and maintain their column entries.
        // Substitution merges `new_expr` into the old row term-by-term, and a
        // merge can CANCEL a coefficient to zero – so the new row's term set
        // must be diffed against the old one in full, not just the entering
        // column removed (a stale `columns[v]` entry for a cancelled term made
        // `on_nonbasic_bound_change` skip real dependents and let later edits
        // miss rows entirely: corrupted tableau, wrong answers).
        for (var, new_form, was_wide) in row_updates {
            // Diff-based column maintenance: the column index is exact, so a
            // term present in both rows needs no touch, a dropped term needs
            // removal, and an added term is guaranteed absent from the column
            // (direct push – `column_add`'s membership scan over dense
            // columns was a top profiler entry here). The row's PREVIOUS
            // content lives in the tableau or – for a row that just narrowed
            // back – in the wide store; diff against whichever holds it.
            // Diff without materializing either side's variable list:
            // the old content is borrowed (tableau or wide store), the new
            // row is scanned directly, and only the (usually tiny/empty)
            // dropped/added results are collected – same membership tests,
            // same iteration orders, same column mutations as the
            // materialized diff.
            let old_terms: Option<SmallVec<[VarId; 4]>> = match self.tableau.get(&var) {
                Some(old_row) => Some(old_row.term_vars()),
                None => self
                    .wide_rows
                    .get(&var)
                    .map(|w| w.terms.iter().map(|(v, _)| *v).collect()),
            };
            let (dropped, added): (SmallVec<[VarId; 4]>, SmallVec<[VarId; 4]>) = match old_terms {
                Some(old_terms) => {
                    let new_vars = new_form.term_vars();
                    let mut dropped = SmallVec::new();
                    for v in old_terms.iter() {
                        if !new_vars.contains(v) {
                            dropped.push(*v);
                        }
                    }
                    let mut added = SmallVec::new();
                    for v in new_vars.iter() {
                        if !old_terms.contains(v) {
                            added.push(*v);
                        }
                    }
                    (dropped, added)
                }
                None => (SmallVec::new(), SmallVec::new()),
            };
            for v in dropped {
                self.column_drop_known(v, var);
            }
            for v in added {
                // Exactness invariant: `v` was not in this row, so the column
                // cannot list `var` under `v` yet.
                self.column_push_known(v, var);
            }
            self.rows_ver = self.rows_ver.wrapping_add(1);
            self.tableau.insert(var, new_form);
            self.basic_list_insert(var);
            // A row that narrowed back from the wide store leaves it (the
            // tableau entry is now authoritative) – and its ASSIGNMENT
            // entry is recomputed from the new row: the wide store never
            // maintained it through delta propagation (an unrepresentable
            // value leaves it stale on purpose), so the narrow store must
            // not inherit it. An unrepresentable recomputation defers
            // through the staleness flag (`crash_basis` owns the honest
            // decline).
            if was_wide {
                let vi = var as usize;
                // Materialize memoized (the row was just inserted).
                let row = self.row_lin(var);
                if vi < self.assignment.len()
                    && let Some(row) = row
                {
                    match self.eval_expr(row.as_ref()) {
                        Some(v) => {
                            self.assignment[vi] = v;
                        }
                        None => self.assignment_current = false,
                    }
                }
            }
            self.rows_ver = self.rows_ver.wrapping_add(1);
            self.wide_rows.remove(&var);
        }
        // Commit wide updates: same diff-based column maintenance against
        // the previous content (either store), and the assignment goes
        // stale – a wide row's basic value may depend on the snapped
        // leaving variable, and its exact update is the wide pass of the
        // next full re-derivation (`update_assignment`).
        if !wide_updates.is_empty() {
            self.assignment_current = false;
        }
        for (var, new_wide) in wide_updates {
            // Same borrow-based diff as the narrow commit loop above: no
            // materialized variable lists, identical membership tests and
            // mutation orders.
            let old_terms: SmallVec<[VarId; 4]> = match self.tableau.get(&var) {
                Some(old_row) => old_row.term_vars(),
                None => self
                    .wide_rows
                    .get(&var)
                    .map(|w| w.terms.iter().map(|(v, _)| *v).collect())
                    .unwrap_or_default(),
            };
            let mut dropped: SmallVec<[VarId; 4]> = SmallVec::new();
            for v in old_terms.iter() {
                if !new_wide.terms.iter().any(|(nv, _)| nv == v) {
                    dropped.push(*v);
                }
            }
            let mut added: SmallVec<[VarId; 4]> = SmallVec::new();
            for (v, _) in &new_wide.terms {
                if !old_terms.contains(v) {
                    added.push(*v);
                }
            }
            for v in dropped {
                self.column_drop_known(v, var);
            }
            for v in added {
                self.column_push_known(v, var);
            }
            self.rows_ver = self.rows_ver.wrapping_add(1);
            self.tableau.remove(&var);
            self.basic_list_remove(var);
            // The row left the narrow tableau: its fraction-free encoding
            // must not survive where the row no longer lives.
            self.rows_ver = self.rows_ver.wrapping_add(1);
            self.wide_rows.insert(var, new_wide);
        }
        self.basic[basic_var as usize] = false;
        self.basic[nonbasic_var as usize] = true;
        #[cfg(debug_assertions)]
        self.debug_verify_columns();
        true
    }

    /// Verify `columns` is an exact index of the tableau (debug builds only:
    /// O(tableau·terms) per pivot).
    #[cfg(debug_assertions)]
    pub(crate) fn debug_verify_columns(&self) {
        for (var, row) in &self.tableau {
            for t in row.term_vars().iter() {
                debug_assert!(
                    self.columns.get(t).is_some_and(|c| c.contains(var)),
                    "columns[{t}] missing row {var} that references it"
                );
            }
        }
        // Slot consistency (dev oracle for the column_slots back-pointers):
        // every live entry's slot must name its exact position, and no slot
        // may name a dead position.  This is what makes a trusted slot safe
        // to swap_remove without re-scanning.
        for (t, col) in &self.columns {
            for (p, &r) in col.iter().enumerate() {
                debug_assert_eq!(
                    self.column_slots.get(&(*t, r)).copied(),
                    Some(p as u32),
                    "column_slots[{t},{r}] is {} but the entry sits at {p}",
                    self.column_slots
                        .get(&(*t, r))
                        .copied()
                        .map_or(-1, |v| v as i64)
                );
            }
        }
        for (&(t, r), &s) in &self.column_slots {
            let live = self
                .columns
                .get(&t)
                .and_then(|c| c.get(s as usize).copied())
                .is_some_and(|x| x == r);
            debug_assert!(live, "stale column_slots[{t},{r}]={s} names no live entry");
        }
        for (t, col) in &self.columns {
            for r in col.iter() {
                let references = self
                    .tableau
                    .get(r)
                    .is_some_and(|row| row.term_vars().contains(t))
                    || self
                        .wide_rows
                        .get(r)
                        .is_some_and(|w| w.terms.iter().any(|(v, _)| v == t));
                debug_assert!(
                    references,
                    "columns[{t}] lists row {r} which does not reference it"
                );
            }
        }
        for (var, w) in &self.wide_rows {
            for (t, _) in &w.terms {
                debug_assert!(
                    self.columns.get(t).is_some_and(|c| c.contains(var)),
                    "columns[{t}] missing wide row {var} that references it"
                );
            }
        }
    }

    /// Evaluate a tableau row at the current nonbasic assignment.
    ///
    /// Returns `None` if the row references a stale (out-of-range) variable,
    /// in which case the caller leaves that basic variable's assignment
    /// untouched – matching [`Simplex::update_assignment`]'s `has_stale_ref`
    /// skip, so targeted updates stay consistent with the full recompute.
    /// Fast (checked `i64`) build of the entering variable's defining row
    /// for the pivot `basic_var ← nonbasic_var`: the row of `basic_var`
    /// solved for `nonbasic_var`. `None` on any intermediate overflow –
    /// the caller retries exactly ([`Self::build_pivot_expr_exact`]).
    pub(crate) fn build_pivot_expr(
        expr: &LinExpr,
        coef: Rational64,
        basic_var: VarId,
        nonbasic_var: VarId,
    ) -> Option<LinExpr> {
        let inv_coef = checked_recip_r64(coef)?;
        let new_constant = checked_div_r64(checked_neg_r64(expr.constant)?, coef)?;
        let mut new_expr = LinExpr::new();
        new_expr.terms.push((basic_var, inv_coef));
        new_expr.constant = new_constant;
        if row_terms_merge_with_nothing(expr, basic_var) {
            // Nothing merges and nothing can overflow: every term is
            // appended, in order, as the scan below would have it.
            new_expr.terms.reserve(expr.terms.len());
            for (var, c) in &expr.terms {
                if *var != nonbasic_var {
                    let val = checked_div_r64(checked_neg_r64(*c)?, coef)?;
                    if !val.is_zero() {
                        new_expr.terms.push((*var, val));
                    }
                }
            }
            return Some(new_expr);
        }
        for (var, c) in &expr.terms {
            if *var != nonbasic_var {
                let val = checked_div_r64(checked_neg_r64(*c)?, coef)?;
                if !new_expr.try_add_term(*var, val) {
                    return None;
                }
            }
        }
        Some(new_expr)
    }

    /// Exact (`BigRational`) build of the entering variable's defining row
    /// (see [`Self::build_pivot_expr`]); `None` only when a FINAL
    /// coefficient or the constant genuinely does not fit `Rational64`.
    /// This is what recovers the wide-literal classes: intermediates of
    /// `−c/coef` legitimately overflow while the finals fit (magnitudes
    /// and denominators cancel).
    pub(crate) fn build_pivot_expr_exact(
        expr: &LinExpr,
        coef: Rational64,
        basic_var: VarId,
        nonbasic_var: VarId,
    ) -> Option<LinExpr> {
        if coef.is_zero() {
            return None; // division by zero: no exact result either
        }
        let coef_b = big_r64(&coef);
        let mut new_expr = LinExpr::new();
        new_expr
            .terms
            .push((basic_var, narrow_big_r64(&coef_b.recip())?));
        new_expr.constant = narrow_big_r64(&(-big_r64(&expr.constant) / &coef_b))?;
        if row_terms_merge_with_nothing(expr, basic_var) {
            // Nothing merges (so the defensive decline below stays
            // unreachable): every term is appended, in order.
            new_expr.terms.reserve(expr.terms.len());
            for (var, c) in &expr.terms {
                if *var != nonbasic_var {
                    let val = narrow_big_r64(&(-big_r64(c) / &coef_b))?;
                    if !val.is_zero() {
                        new_expr.terms.push((*var, val));
                    }
                }
            }
            return Some(new_expr);
        }
        for (var, c) in &expr.terms {
            if *var != nonbasic_var {
                let val = narrow_big_r64(&(-big_r64(c) / &coef_b))?;
                if !new_expr.try_add_term(*var, val) {
                    return None; // unreachable for narrowed inputs; defensive
                }
            }
        }
        Some(new_expr)
    }

    /// Exact entering row, UNNARROWED (`BigLinExpr`): the dual-width
    /// pivot's entering side. Used when even the exact build cannot narrow
    /// (a mixed-magnitude row: coefficients `1` and `2^63` make the solved
    /// form's quotients – `1/2^63` – irreducibly past `i64`); the entering
    /// variable's row then lives in the wide store, and every substitution
    /// through it runs exactly. Division by zero still declines.
    /// The WIDE-leaving pivot's entering row: solve the exact wide row
    /// `x_B = wexpr(x_N)` for `nonbasic_var` (its wide coefficient
    /// `coef_b`, nonzero) –
    /// `x_entering = (x_B - Σ_{k≠entering} a_k·x_k - c) / a_entering` –
    /// exactly, in `BigRational`.  This is the pivot-analogue through wide
    /// rows: the leaving variable exits the (wide) basis snapped to the
    /// bound its driver chose, the entering variable becomes the row's new
    /// basic (narrow when the solved form fits, wide otherwise), and every
    /// row referencing the entering column is substituted through the exact
    /// result by the ordinary pivot machinery.  Without it, a violated wide
    /// row whose achievable range OVERLAPS its bound window could never be
    /// repaired – the convergence wall that turned such states into honest
    /// `unknown` (the wide-LP endgame's named residual).
    pub(crate) fn build_pivot_expr_big_wide(
        wexpr: &BigLinExpr,
        coef_b: &num_rational::BigRational,
        basic_var: VarId,
        nonbasic_var: VarId,
    ) -> BigLinExpr {
        let mut terms: Vec<(VarId, num_rational::BigRational)> = Vec::new();
        terms.push((basic_var, coef_b.recip()));
        let constant = -wexpr.constant.clone() / coef_b;
        for (var, c) in &wexpr.terms {
            if *var != nonbasic_var {
                let val = -c / coef_b;
                match terms.iter_mut().find(|(tv, _)| tv == var) {
                    Some(slot) => slot.1 += val,
                    None => {
                        if !val.is_zero() {
                            terms.push((*var, val));
                        }
                    }
                }
            }
        }
        terms.retain(|(_, c): &(VarId, num_rational::BigRational)| !c.is_zero());
        BigLinExpr { terms, constant }
    }

    /// Enting-column eligibility for a WIDE violated basic: mirror of
    /// [`Self::find_pivot_col`]'s direction test over the exact wide row's
    /// coefficients (sign logic is width-independent).  Smallest eligible
    /// index wins (Bland-style, termination-friendly); `None` means every
    /// repair direction is blocked at its bound – the caller declines.
    pub(crate) fn find_wide_pivot_col(&self, wexpr: &BigLinExpr, bound: &Bound) -> Option<VarId> {
        let mut best: Option<VarId> = None;
        for (var, coef) in &wexpr.terms {
            let eligible = match bound.kind {
                BoundType::Lower => {
                    (coef.is_positive() && self.can_increase(*var))
                        || (coef.is_negative() && self.can_decrease(*var))
                }
                BoundType::Upper => {
                    (coef.is_negative() && self.can_increase(*var))
                        || (coef.is_positive() && self.can_decrease(*var))
                }
                _ => false,
            };
            if eligible && best.is_none_or(|cur| *var < cur) {
                best = Some(*var);
            }
        }
        best
    }

    pub(crate) fn build_pivot_expr_big(
        expr: &LinExpr,
        coef: Rational64,
        basic_var: VarId,
        nonbasic_var: VarId,
    ) -> Option<BigLinExpr> {
        if coef.is_zero() {
            return None;
        }
        let coef_b = big_r64(&coef);
        let mut terms: Vec<(VarId, num_rational::BigRational)> = Vec::new();
        terms.push((basic_var, coef_b.recip()));
        let constant = -big_r64(&expr.constant) / &coef_b;
        for (var, c) in &expr.terms {
            if *var != nonbasic_var {
                let val = -big_r64(c) / &coef_b;
                match terms.iter_mut().find(|(tv, _)| tv == var) {
                    Some(slot) => slot.1 += val,
                    None => {
                        if !val.is_zero() {
                            terms.push((*var, val));
                        }
                    }
                }
            }
        }
        terms.retain(|(_, c)| !c.is_zero());
        Some(BigLinExpr { terms, constant })
    }

    /// The minimal integral move deltas that make `x + α·δ` integral – Z3's
    /// `get_patching_deltas` (`src/math/lp/int_solver.cpp`): with `x =
    /// x₁/x₂` and `α = a₁/a₂` both reduced, a solution δ exists iff `x₂ ∣
    /// a₂`, and the solutions are exactly `δ ≡ δ₊ (mod a₂)` where `δ₊ =
    /// (−u·t·x₁) mod a₂` with `t = a₂/x₂` and `u·a₁ + v·x₂ = 1` the Bézout
    /// witness (`u = a₁⁻¹ mod x₂`).  Returns `(δ₊, δ₊ − a₂)`, one positive
    /// and one negative representative (`0 < δ₊ < a₂` always: `δ₊ = 0`
    /// would mean `x` itself is integral).
    pub(crate) fn patching_deltas(x: &Rational64, alpha: &Rational64) -> Option<(i64, i64)> {
        let (x1, x2) = (*x.numer(), *x.denom());
        let (a1, a2) = (*alpha.numer(), *alpha.denom());
        if x1 == 0 || a1 == 0 {
            return None;
        }
        if a2 % x2 != 0 {
            return None;
        }
        let t = a2 / x2;
        let u = mod_inverse_i64(a1, x2)?;
        // δ₊ = (−u·t·x₁) mod a₂.  Every factor fits `i64` and the product
        // fits `i128` (each factor < 2⁶³).
        let m = (-(u as i128) * (t as i128) * (x1 as i128)).rem_euclid(a2 as i128);
        if m == 0 || m >= i64::MAX as i128 {
            return None;
        }
        let dminus = m - a2 as i128;
        if dminus <= i64::MIN as i128 {
            return None;
        }
        Some((m as i64, dminus as i64))
    }

    /// Z3 `try_patch_column`: move nonbasic `j` by the integral `delta`
    /// when every variable it touches stays inside its bounds and no
    /// integral dependent becomes fractional.  A pure assignment update –
    /// no pivot, no tableau change.  `false` declines without side
    /// effects.
    pub(crate) fn try_patch_column(&mut self, v: VarId, j: VarId, delta: i64) -> bool {
        debug_assert_eq!(
            self.assignment.get(v as usize).map(|a| a.delta.is_zero()),
            Some(true)
        );
        let dr = Rational64::from_integer(delta);
        let ji = j as usize;
        let jv = match self.assignment.get(ji) {
            Some(a) => *a,
            None => return false,
        };
        // A variable parked in the wide point store has a stale assignment
        // entry: its exact point is not representable, so no bound check on
        // it can be trusted – decline (sound skip).
        if self.wide_points.contains_key(&j) {
            return false;
        }
        let new_j = DeltaRational {
            real: match checked_add_r64(jv.real, dr) {
                Some(r) => r,
                None => return false,
            },
            delta: jv.delta,
        };
        // An integral move can never repair a fractional `j` – the point
        // would stay fractional at a nonbasic integer column forever, so
        // such a move can never contribute to an integral point.  Require
        // `j` integral up front (Z3's nonbasics rest at integral bounds by
        // construction; nixie's may not, so the guard is explicit).
        if !jv.real.is_integer() || !jv.delta.is_zero() {
            return false;
        }
        if let Some(lo) = self.lower.get(ji).and_then(|b| b.as_ref())
            && lo.value.cmp_narrow(&new_j) == core::cmp::Ordering::Greater
        {
            return false;
        }
        if let Some(hi) = self.upper.get(ji).and_then(|b| b.as_ref())
            && hi.value.cmp_narrow(&new_j) == core::cmp::Ordering::Less
        {
            return false;
        }
        // Every dependent basic stays in bounds and keeps integrality.
        let Some(col) = self.columns.get(&j).cloned() else {
            return false;
        };
        let mut updates: Vec<(usize, DeltaRational)> = Vec::with_capacity(col.len());
        for owner in col.iter() {
            let oi = *owner as usize;
            // A wide-row owner's assignment entry is stale by design: its
            // window cannot be checked – decline the whole candidate
            // (sound: patching is an optimization).
            if self.wide_rows.contains_key(owner) {
                return false;
            }
            // ONE coefficient from the store's own form – an Int row
            // yields it with a single `checked_ratio_i128` (no
            // materialization: this scan runs per owner per candidate,
            // and a full Cow materialize here measured as real cost once
            // the churn left rows in integer form).
            let coef = match self.tableau.get(owner) {
                Some(TableRow::Lin(row)) | Some(TableRow::LinNoInt(row)) => {
                    row.terms.iter().find(|(vv, _)| *vv == j).map(|(_, c)| *c)
                }
                Some(TableRow::Int(row)) => row
                    .numerator_of(j)
                    .and_then(|n| checked_ratio_i128(n, row.denom as i128)),
                None => continue,
            };
            let Some(coef) = coef else {
                continue;
            };
            let old = match self.assignment.get(oi) {
                Some(a) => *a,
                None => return false,
            };
            let prod = match checked_mul_r64(coef, dr) {
                Some(p) => p,
                None => return false,
            };
            let new_val = DeltaRational {
                real: match checked_add_r64(old.real, prod) {
                    Some(r) => r,
                    None => return false,
                },
                delta: old.delta,
            };
            if let Some(lo) = self.lower.get(oi).and_then(|b| b.as_ref())
                && lo.value.cmp_narrow(&new_val) == core::cmp::Ordering::Greater
            {
                return false;
            }
            if let Some(hi) = self.upper.get(oi).and_then(|b| b.as_ref())
                && hi.value.cmp_narrow(&new_val) == core::cmp::Ordering::Less
            {
                return false;
            }
            // Z3: "do not waste resources on this case" – never break an
            // integral dependent.
            let old_int = old.real.is_integer() && old.delta.is_zero();
            let new_int = new_val.real.is_integer() && new_val.delta.is_zero();
            if old_int && !new_int {
                return false;
            }
            updates.push((oi, new_val));
        }
        // Commit: pure value moves, tableau untouched.
        self.assignment[ji] = new_j;
        for (oi, nv) in updates {
            self.assignment[oi] = nv;
        }
        true
    }

    /// Z3 `patch_basic_column`: make fractional integer basic `v` integral
    /// by moving one nonbasic integer column with a fractional row
    /// coefficient.  Row orientation here is `v = const + Σ coef·x`, so
    /// moving `j` by `δ` moves `v` by `coef_j·δ`; the patching deltas solve
    /// `frac(v) + frac(coef_j)·δ ≡ 0 (mod 1)`.
    pub(crate) fn patch_basic_column(&mut self, v: VarId, is_int: &dyn Fn(VarId) -> bool) {
        // A wide-basic's narrow row does not exist (its defining row lives
        // in the wide store) and its assignment entry is stale – nothing
        // here may be patched soundly.  Skip (the exact-value acceptance
        // read in `patch_int_columns` covers it).
        if self.wide_rows.contains_key(&v) {
            return;
        }
        let Some(row) = self.row_lin(v) else {
            return;
        };
        let Some(val) = self.assignment.get(v as usize).copied() else {
            return;
        };
        // A nonzero delta component can never become integral by a
        // (real-integral) patch move – skip.
        if !val.delta.is_zero() {
            return;
        }
        if val.real.is_integer() {
            return;
        }
        // Checked: the fractional-part subtraction itself can overflow at
        // wide magnitudes – decline (sound skip) instead of panicking in
        // debug / wrapping in release.
        let Some(r) = checked_sub_r64(val.real, val.real.floor()) else {
            return;
        };
        for (j, coef) in row.terms.iter().copied() {
            if !is_int(j) || coef.is_integer() {
                continue;
            }
            let Some(alpha) = checked_sub_r64(coef, coef.floor()) else {
                continue;
            };
            let Some((dp, dm)) = Self::patching_deltas(&r, &alpha) else {
                continue;
            };
            if self.try_patch_column(v, j, dp) || self.try_patch_column(v, j, dm) {
                return;
            }
        }
    }

    /// Z3 `int_solver::patch_basic_columns` – the cheap integrality move
    /// that runs BEFORE any cut or branch: for every fractional integer
    /// basic, try to move a nonbasic integer column so the basic lands on
    /// an integer, with every touched variable staying inside its bounds
    /// and no integral dependent broken.  Pure assignment updates – no
    /// pivots, no tableau changes, no rows added.  Returns `true` when no
    /// integer basic is fractional afterwards (the assignment is then an
    /// honest integral point: LP feasibility is preserved by the bound
    /// checks, integrality by construction).
    pub(crate) fn patch_int_columns(&mut self, is_int: &dyn Fn(VarId) -> bool) -> bool {
        // Z3's `has_inf_int` covers EVERY integer column, basic or not –
        // so must both the feasibility pre-read and the success read here.
        // A fractional NONBASIC integer column is unfixable by integral
        // moves (and moving it only poisons the point further), so the
        // pass declines immediately when one exists.  Every value read is
        // EXACT (`point_value_exact`): a wide-basic's or wide-point's raw
        // assignment entry is stale, and reading it fabricates
        // integrality – the false-`sat` class `find_fractional_int_var`'s
        // own comment documents (`(= (+ (* 27670116100584327436 v2) ...)
        // -5)` answered `sat` on a fabricated `v1 = 0`).
        let int_cols: Vec<VarId> = (0..self.assignment.len())
            .map(|i| i as VarId)
            .filter(|v| is_int(*v))
            .collect();
        let mut frac: Vec<VarId> = Vec::new();
        for v in &int_cols {
            match self.point_value_exact(*v) {
                Some(exact) => {
                    let integral = exact.real.is_integer() && exact.delta.is_zero();
                    if !integral {
                        if self.is_basic(*v as usize) {
                            frac.push(*v);
                        } else {
                            // A fractional NONBASIC is unfixable by
                            // integral moves: the pass cannot succeed.
                            return false;
                        }
                    }
                }
                // No exact value at all: nothing may be accepted.
                None => return false,
            }
        }
        // Roll back the value moves when the pass does not reach an
        // all-integral point: a partial patch is sound (every move keeps
        // its touched variables inside their bounds) but it PERTURBS the
        // point the cut/branch machinery then works from, and on the
        // knife-edge wide-value instances that perturbation measurably
        // degrades the downstream search (the wide-point publication
        // regressions: the exact-model pins flipped sat -> unknown).  The
        // pass is all-or-nothing: complete patches pay, partial ones
        // restore the assignment and leave the caller's trajectory
        // untouched.
        let snapshot = self.assignment.clone();
        for v in &frac {
            self.patch_basic_column(*v, is_int);
        }
        // Success = every integer variable (basic or nonbasic) carries an
        // integral, delta-free value – Z3's `!has_inf_int`.
        // Success = every integer variable (basic or nonbasic) carries an
        // EXACT integral, delta-free value – Z3's `!has_inf_int`, with the
        // same wide-aware exact read the precheck used.
        let done = int_cols.iter().all(|v| {
            self.point_value_exact(*v)
                .is_some_and(|exact| exact.real.is_integer() && exact.delta.is_zero())
        });
        if !done {
            self.assignment = snapshot;
        }
        done
    }

    /// Census-only: `var`'s value when it is FIXED (a δ-free singleton bound
    /// pair), else `None`.
    #[cfg(feature = "std")]
    pub fn debug_fixed_value(&self, var: VarId) -> Option<num_rational::BigRational> {
        let idx = var as usize;
        let lo = self.lower.get(idx).and_then(Option::as_ref)?;
        let hi = self.upper.get(idx).and_then(Option::as_ref)?;
        if !lo.value.delta_big().is_zero() || !hi.value.delta_big().is_zero() {
            return None;
        }
        if lo.value.cmp_value(&hi.value) != core::cmp::Ordering::Equal {
            return None;
        }
        Some(lo.value.real_big())
    }

    /// Maximum pivot count configured for this instance.
    #[inline]
    pub(crate) fn max_pivots(&self) -> usize {
        self.max_pivots
    }
}

/// Whether no term of `expr` merges with another or with `basic_var` when
/// appended to a row that holds `basic_var` alone: the terms are pairwise
/// distinct and none is `basic_var` (a tableau row never names its own basic
/// variable).  A short row is not worth the check: the scan it saves (the
/// square of the length, in cheap compares) is shorter than the set it
/// builds until the row has some dozens of terms.
fn row_terms_merge_with_nothing(expr: &LinExpr, basic_var: VarId) -> bool {
    if expr.terms.len() < 64 {
        return false;
    }
    let mut seen: FxHashSet<VarId> = FxHashSet::default();
    expr.terms
        .iter()
        .all(|(var, _)| *var != basic_var && seen.insert(*var))
}
