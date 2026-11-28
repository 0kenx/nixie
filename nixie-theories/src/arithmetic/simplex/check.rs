//! `Simplex`: the check half of the implementation, split out of the parent
//! module so that file holds the struct, the configuration and construction only
//! (issue #64).

use super::*;

impl Simplex {
    /// Check if bounds are consistent and restore primal feasibility.
    pub fn check(&mut self) -> Result<(), Vec<u32>> {
        #[cfg(feature = "std")]
        diag::inc_check();
        self.resource_limit = false;
        for i in 0..self.assignment.len() {
            if let (Some(lo), Some(hi)) = (&self.lower[i], &self.upper[i])
                && lo.value.cmp_value(&hi.value) == core::cmp::Ordering::Greater
            {
                // Emit ALL antecedents of both crossing bounds, not just their
                // primary reasons: a propagated bound is implied by every
                // reason that fed its derivation, and dropping them yields an
                // incomplete (unsound) conflict explanation.
                let mut conflict: Vec<u32> = Vec::new();
                for r in lo.all_reasons().chain(hi.all_reasons()) {
                    if !conflict.contains(&r) {
                        conflict.push(r);
                    }
                }
                return Err(conflict);
            }
        }
        // Skip the O(tableau) `crash_basis` re-derivation when the assignment
        // is already current (maintained incrementally by `add_le` on basic
        // slacks and left untouched by basic-bound changes).  Non-basic bound
        // changes and `pop` clear the flag, falling back to the full path.
        if !self.assignment_current {
            self.crash_basis();
        }
        if self.resource_limit {
            // `update_assignment` overflowed during the re-derivation: the
            // assignment vector is not trustworthy, so no feasibility verdict
            // may rest on it.  `Ok(())` + the flag is the documented
            // resource-limit signal the theory solver turns into `Unknown`.
            return Ok(());
        }
        let verdict = if self.soi_enabled {
            self.make_feasible_soi()
        } else {
            self.make_feasible()
        };
        // Convergence point for wide rows: the narrow search is done, so an
        // exactly-classified VIOLATION now is final (no pivot can repair a
        // wide row) – the honest `resource_limit`. A within-bounds row is
        // satisfied regardless of whether its value could be stored.
        // Convergence point for wide rows: the narrow search is done, so a
        // wide row's exact classification is final. A violation is a
        // REFUTATION when the row's value is FORCED – every variable it
        // references sits at a singleton bound (lo == hi), so the basic's
        // value is determined and out of bounds under the current
        // assertions; the conflict explains through those bounds' reasons.
        // Otherwise (some variable free to move) no pivot can repair a
        // wide row – the honest `resource_limit` decline.
        if verdict.is_ok() && (self.wide_pending || !self.wide_rows.is_empty()) {
            // Convergence classification with the WIDE-DRIVEN REPAIR STEP:
            // a violated wide row whose achievable range OVERLAPS its bound
            // window is repairable in principle – the old behavior declined
            // the whole check (`resource_limit`, honest `unknown`) because
            // no pivot could reach it (wide rows were unpivable).  The
            // pivot's wide-leaving branch now solves the wide row exactly
            // for an eligible entering column (the DdM repair step, exact
            // arithmetic), so the overlap case attempts a bounded sequence
            // of repairs before any decline.  Each repair re-feasibilizes
            // the narrow rows the substitution touched and re-classifies;
            // the budget bounds the loop, and an undecidable row or a
            // repair with no eligible column still declines honestly.
            const MAX_WIDE_REPAIRS: usize = 32;
            let mut repairs: usize = 0;
            loop {
                let mut declined = false;
                let mut repaired = false;
                for (var, wexpr) in self.wide_rows.clone() {
                    let idx = var as usize;
                    let bounded = self.lower.get(idx).is_some_and(|b| b.is_some())
                        || self.upper.get(idx).is_some_and(|b| b.is_some());
                    if !bounded {
                        continue;
                    }
                    match self.wide_row_violated(&wexpr, idx) {
                        Some(true) => {
                            // Interval refutation: the row's achievable
                            // value range under the variables' bounds,
                            // computed exactly (delta-aware), versus the
                            // basic's bounds – disjoint means no assignment
                            // of the bounded variables can satisfy the row:
                            // a genuine Farkas conflict explained through
                            // the determining bounds' reasons.
                            if let Some(conflict) = self.wide_row_refuted_by_bounds(&wexpr, idx) {
                                return Err(conflict);
                            }
                            // Overlapping range: repairable.  Attempt one
                            // wide pivot (snapping the leaving basic to
                            // the bound it violates), then re-feasibilize
                            // and re-classify.
                            if repairs >= MAX_WIDE_REPAIRS {
                                declined = true;
                                break;
                            }
                            // The violated side must be read from the EXACT
                            // evaluation, never the stored entry: a wide
                            // basic's entry is stale BY DESIGN whenever its
                            // exact value does not narrow (the wide pass only
                            // stores narrowing values), so the entry-based
                            // inference picked the wrong side on exactly
                            // those rows – every repair then searched the
                            // reversed direction, found no eligible column,
                            // and declined a repairable row.
                            let bound_kind = match self.eval_big_raw(&wexpr) {
                                Some((real, delta)) => {
                                    let above_upper =
                                        self.upper.get(idx).and_then(|o| o.as_ref()).is_some_and(
                                            |hi| {
                                                let b_real = hi.value.real_big();
                                                match real.cmp(&b_real) {
                                                    core::cmp::Ordering::Equal => {
                                                        delta > hi.value.delta_big()
                                                    }
                                                    core::cmp::Ordering::Greater => true,
                                                    core::cmp::Ordering::Less => false,
                                                }
                                            },
                                        );
                                    if above_upper {
                                        BoundType::Upper
                                    } else {
                                        BoundType::Lower
                                    }
                                }
                                None => {
                                    // Undecidable evaluation: the classification's
                                    // `None` arm below owns this row.
                                    BoundType::Lower
                                }
                            };
                            let Some(entering) = self.find_wide_pivot_col(
                                &wexpr,
                                &Bound {
                                    kind: bound_kind,
                                    value: BoundValue::Narrow(DeltaRational::zero()),
                                    reason: 0,
                                    aux_reasons: smallvec::SmallVec::new(),
                                },
                            ) else {
                                // No eligible entering column: every
                                // repair direction is blocked at its
                                // bound – not a state this classification
                                // can repair; decline honestly.

                                declined = true;
                                break;
                            };
                            repairs += 1;
                            if !self.pivot(var, entering, SnapBound::from_violated(bound_kind)) {
                                return verdict;
                            }
                            repaired = true;
                            break;
                        }
                        Some(false) => {}
                        None => {
                            // Undecidable (stale reference): nothing here
                            // can certify the row, so no verdict may rest
                            // on it.
                            declined = true;
                            break;
                        }
                    }
                }
                if declined || !repaired {
                    if declined {
                        self.resource_limit = true;
                    }
                    break;
                }
                // The substitution touched narrow rows: re-feasibilize
                // before the next classification round.
                if !self.assignment_current {
                    self.crash_basis();
                    if self.resource_limit {
                        break;
                    }
                }
                match self.make_feasible() {
                    Ok(()) => {
                        if self.resource_limit {
                            break;
                        }
                    }
                    Err(conflict) => return Err(conflict),
                }
            }
        }
        // Full-state definitional invariant (debug builds): at the true
        // convergence point – feasible narrow search done, wide rows
        // classified (repaired or certified) – every row must reference
        // only nonbasic variables, and every basic's value (stored entry
        // for narrow rows, exact evaluation for wide ones) must sit inside
        // its bound window.  These properties are what the
        // core-completeness argument rests on (rows are definitions;
        // constraints live only in bounds with reasons – see the
        // provenance analysis in the study), so a violation here is a
        // latent wrong-verdict site, named loudly.
        #[cfg(debug_assertions)]
        if verdict.is_ok()
            && !self.resource_limit
            && let Some(viol) = self.debug_verify_invariant()
        {
            debug_assert!(
                false,
                "definitional invariant broken at convergence: {viol}"
            );
        }
        verdict
    }

    /// Crash basis initialization for faster convergence
    ///
    /// This heuristic initializes the basis to a "good" starting point instead of
    /// starting with all slack variables. It assigns variables to their bounds
    /// based on a heuristic that tries to minimize infeasibilities.
    ///
    /// Benefits:
    /// - Reduces number of pivots needed in Phase I
    /// - Speeds up incremental solving
    /// - Particularly effective when many variables have tight bounds
    ///
    /// Reference: Koberstein's crash procedure for MIP solvers
    ///
    /// The snap applies ONLY to non-basics without a current position of
    /// their own (fresh variables, popped or loosened bounds, transients):
    /// a non-basic already resting at one of its current bounds keeps its
    /// value ([`Self::nonbasic_rests_at_bound`]) – moving it would relocate
    /// the search point the writers placed it at.
    pub(crate) fn crash_basis(&mut self) {
        #[cfg(feature = "std")]
        let _t = diag::Timer::new(&diag::CRASH_NS);
        #[cfg(feature = "std")]
        diag::inc_crash();
        for i in 0..self.assignment.len() {
            if i < self.basic.len() && self.basic[i] {
                continue;
            }
            if self.nonbasic_rests_at_bound(i) {
                continue;
            }
            // A WIDE bound snaps the non-basic into the wide point store
            // (exact value, stale `assignment` entry – the row pass below
            // re-derives dependents exactly); a narrow bound is the
            // historical fast path.
            let snap = self.lower[i]
                .as_ref()
                .map(|lo| lo.value.clone())
                .or_else(|| self.upper[i].as_ref().map(|hi| hi.value.clone()));
            match snap {
                Some(value) => {
                    self.snap_point_to(i, &value);
                }
                None => {
                    self.assignment[i] = DeltaRational::zero();
                    self.wide_points.remove(&(i as VarId));
                }
            }
        }
        self.update_assignment();
        // The flag may only say "current" through a FULL successful
        // derivation: `update_assignment` breaks early on an exact-retry
        // overflow, leaving later rows' assignments stale. Forcing the flag
        // true at the guard sites (as they used to) let `check`'s
        // entry-time `resource_limit = false` clear the only other
        // witness, and later pivots consumed the stale vector – the delta
        // formula inherited the stale base and (release) a phony violation
        // drove an invalid conflict: a false `unsat` (the f1 differential
        // class, root-caused 2026-09-15; reproducer under
        // agent/memory/studies/assets/2026-09-15/).
        self.assignment_current = !self.resource_limit;
    }

    /// Pivot to make the solution feasible
    pub(crate) fn make_feasible(&mut self) -> Result<(), Vec<u32>> {
        // Precondition: the assignment is already consistent with the current
        // basis and bounds.  [`Simplex::check`] always runs [`crash_basis`]
        // (which snaps nonbasics to their bounds and calls `update_assignment`)
        // immediately before this, and `make_feasible` is private with no other
        // caller – so recomputing again here was a redundant full pass on every
        // theory check.
        //
        // Degeneration control (Z3 `lp_primal_core_solver`,
        // `one_iteration_tableau_rows`): when the same leaving variable has
        // left the basis more than `BLAND_MODE_THRESHOLD` times in this
        // feasibility pass, switch the entering-variable rule to Bland's for
        // the rest of the pass.  Bland's rule guarantees termination, so the
        // pass can never pivot forever on a degenerate vertex.
        const BLAND_MODE_THRESHOLD: u32 = 1000;
        let mut left_basis_count: FxHashMap<VarId, u32> = FxHashMap::default();
        let mut bland_mode = false;
        for _ in 0..self.max_pivots {
            // A pivot can invalidate the assignment vector MID-LOOP (the
            // wide-updates commit and the narrow-back recompute deferral
            // both clear `assignment_current`); the next `find_violating`
            // must not consume the stale entries – a bogus violation here
            // drives `explain_conflict` to an invalid clause (the item-51
            // false `unsat`: a stale `0` on a row evaluating to `1`
            // refuted the division axiom alone). Same guard as every
            // other consumer; `crash_basis` re-derives and the loop
            // continues on a trustworthy vector.
            if !self.assignment_current {
                self.crash_basis();
                if self.resource_limit {
                    return Ok(());
                }
            }
            let Some((basic_var, bound)) = self.find_violating() else {
                return Ok(());
            };
            if !bland_mode {
                let repeats = left_basis_count.entry(basic_var).or_insert(0);
                *repeats += 1;
                if *repeats > BLAND_MODE_THRESHOLD {
                    bland_mode = true;
                }
            }
            let pivot_col = if bland_mode {
                self.find_bland_pivot_col(basic_var, &bound)
            } else {
                self.find_pivot_col(basic_var, &bound)
            };
            match pivot_col {
                Some(nonbasic_var) => {
                    #[cfg(feature = "std")]
                    diag::inc_pivot();
                    // The repair drives the violated basic back to the
                    // bound it violated (Dutertre–de Moura): the snap is
                    // that bound, not a free lower-preferred choice.
                    if !self.pivot(
                        basic_var,
                        nonbasic_var,
                        SnapBound::from_violated(bound.kind),
                    ) {
                        return Ok(());
                    }
                }
                None => {
                    return Err(self.explain_conflict(basic_var, &bound));
                }
            }
        }
        self.resource_limit = true;
        Ok(())
    }

    /// Collect every current infeasibility of the basic variables.
    pub(crate) fn collect_soi_errors(&self) -> Vec<SoiError> {
        let mut errors = Vec::new();
        for var in self.tableau.keys() {
            let idx = *var as usize;
            let val = self.assignment[idx];
            // A WIDE bound's target is not representable as a
            // `DeltaRational`: the SOI driver (a heuristic) skips that
            // error – the standard feasibility driver still sees the
            // violation through the exact comparisons in
            // `find_violating`.
            if let Some(lo) = &self.lower[idx]
                && lo.value.cmp_narrow(&val) == core::cmp::Ordering::Greater
                && let Some(target) = lo.value.narrow()
            {
                errors.push(SoiError {
                    var: *var,
                    sigma: 1,
                    target,
                });
            } else if let Some(hi) = &self.upper[idx]
                && hi.value.cmp_narrow(&val) == core::cmp::Ordering::Less
                && let Some(target) = hi.value.narrow()
            {
                errors.push(SoiError {
                    var: *var,
                    sigma: -1,
                    target,
                });
            }
        }
        errors
    }

    /// The sum-of-infeasibilities function as a linear form over the
    /// current non-basic variables:
    ///
    /// `S = sum_b sigma_b * (x_b - target_b)`, with each basic `x_b`
    /// substituted by its tableau row.  Returns the coefficient map
    /// (`c_j = sum_b sigma_b * a_bj`) and the current value `S_cur` (the
    /// total violation, `> 0` while any error exists at this vertex).
    ///
    /// Every arithmetic step is checked; `None` means an exact-arithmetic
    /// overflow, which the caller treats as a resource limit.
    pub(crate) fn build_soi(
        &self,
        errors: &[SoiError],
    ) -> Option<(FxHashMap<VarId, Rational64>, DeltaRational)> {
        let mut coefs: FxHashMap<VarId, Rational64> = FxHashMap::default();
        let mut s_cur = DeltaRational::zero();
        for e in errors {
            let idx = e.var as usize;
            // sigma_b * (x_b - target_b) at the current assignment.
            let neg_target = DeltaRational {
                real: checked_neg_r64(e.target.real)?,
                delta: checked_neg_r64(e.target.delta)?,
            };
            let viol = checked_add_delta(self.assignment[idx], neg_target)?;
            let viol = if e.sigma > 0 {
                viol
            } else {
                DeltaRational {
                    real: checked_neg_r64(viol.real)?,
                    delta: checked_neg_r64(viol.delta)?,
                }
            };
            s_cur = checked_add_delta(s_cur, viol)?;
            // Substitute x_b by its row.
            let row = self.row_lin_view(e.var)?;
            for &(j, a) in &row.terms {
                let contribution = if e.sigma > 0 { a } else { checked_neg_r64(a)? };
                let entry = coefs.entry(j).or_insert(Rational64::zero());
                *entry = checked_add_r64(*entry, contribution)?;
            }
        }
        coefs.retain(|_, c| !c.is_zero());
        Some((coefs, s_cur))
    }

    /// Choose the entering non-basic column for one SOI-decreasing step:
    /// a column `j` with `c_j > 0` improves by *decreasing* `x_j` (needs
    /// room below), `c_j < 0` by *increasing* it.  Heuristic mode takes the
    /// steepest `|c_j|`; Bland mode (after a degenerate streak) takes the
    /// smallest eligible id – with Bland entering AND leaving rules the
    /// step sequence cannot cycle.
    pub(crate) fn soi_entering(
        &self,
        coefs: &FxHashMap<VarId, Rational64>,
        bland: bool,
    ) -> Option<(VarId, i8)> {
        let mut best: Option<(Rational64, VarId, i8)> = None;
        for (&j, &c) in coefs {
            let idx = j as usize;
            let assign = self.assignment[idx];
            let (dir, eligible) = if c > Rational64::zero() {
                let room = self.lower[idx]
                    .as_ref()
                    .is_some_and(|lo| lo.value.cmp_narrow(&assign) == core::cmp::Ordering::Less);
                (-1, room)
            } else {
                let room = self.upper[idx]
                    .as_ref()
                    .is_some_and(|hi| hi.value.cmp_narrow(&assign) == core::cmp::Ordering::Greater);
                (1, room)
            };
            if !eligible {
                continue;
            }
            let abs_c = c.abs();
            let better = match best {
                None => true,
                Some((ba, bv, _)) if !bland => (abs_c, j) > (ba, bv) || (abs_c == ba && j < bv),
                Some((_, bv, _)) => j < bv,
            };
            if better {
                best = Some((abs_c, j, dir));
            }
        }
        best.map(|(_, j, dir)| (j, dir))
    }

    /// Distance the non-basic `col` can move in `dir` before hitting its own
    /// opposite bound (`None` if unbounded in that direction).
    pub(crate) fn soi_self_limit(&self, col: VarId, dir: i8) -> Option<DeltaRational> {
        let idx = col as usize;
        let assign = self.assignment[idx];
        if dir > 0 {
            let hi = self.upper[idx].as_ref()?;
            checked_sub_delta(hi.value.narrow()?, assign)
        } else {
            let lo = self.lower[idx].as_ref()?;
            checked_sub_delta(assign, lo.value.narrow()?)
        }
    }

    /// Ratio test: how far `col` may move in `dir` before some basic row
    /// variable hits a bound.  Returns the blocking distance, the row's
    /// basic variable, and the bound that block drives it to (the pivot's
    /// snap target) (`None` if no row blocks).
    pub(crate) fn soi_ratio(
        &self,
        col: VarId,
        dir: i8,
    ) -> Option<Option<(DeltaRational, VarId, SnapBound)>> {
        let mut best: Option<(DeltaRational, VarId, SnapBound)> = None;
        let rows = self.columns.get(&col)?.clone();
        for b in rows.iter() {
            let row = match self.row_lin_view(*b) {
                Some(r) => r,
                None => continue,
            };
            let a = match row.terms.iter().find(|(v, _)| *v == col) {
                Some((_, c)) => *c,
                None => continue,
            };
            if a.is_zero() {
                continue;
            }
            // x_b moves at rate a*dir per unit of x_j movement.
            let rate = if dir > 0 { a } else { checked_neg_r64(a)? };
            let idx = *b as usize;
            let assign = self.assignment[idx];
            let t = if rate > Rational64::zero() {
                let hi = match self.upper[idx].as_ref() {
                    Some(h) => h,
                    None => continue,
                };
                checked_sub_delta(hi.value.narrow()?, assign)?
            } else {
                let lo = match self.lower[idx].as_ref() {
                    Some(l) => l,
                    None => continue,
                };
                checked_sub_delta(assign, lo.value.narrow()?)?
            };
            // Divide by |rate| (both components), clamping the negative
            // dust of an already-violated row to zero.
            let inv = checked_recip_r64(rate.abs())?;
            let t = DeltaRational {
                real: checked_mul_r64(t.real, inv)?,
                delta: checked_mul_r64(t.delta, inv)?,
            };
            let t = if t.is_negative() {
                DeltaRational::zero()
            } else {
                t
            };
            // The blocking bound the rate drives this basic to (the
            // pivot's snap target): rate > 0 means the basic rises into its
            // upper, rate < 0 falls to its lower.
            let to_bound = if rate > Rational64::zero() {
                SnapBound::Upper
            } else {
                SnapBound::Lower
            };
            let better = best
                .as_ref()
                .is_none_or(|(bt, bv, _)| t < *bt || (t == *bt && *b < *bv));
            if better {
                best = Some((t, *b, to_bound));
            }
        }
        Some(best)
    }

    /// Move the non-basic `col` to its opposite bound in direction `dir`
    /// (distance `t`), delta-propagating every dependent basic assignment.
    /// `false` on exact-arithmetic overflow (no partial mutation: the
    /// assignment updates are staged).
    pub(crate) fn soi_bound_flip(&mut self, col: VarId, dir: i8) -> bool {
        let Some(t) = self.soi_self_limit(col, dir) else {
            return false;
        };
        let delta = if dir > 0 {
            t
        } else {
            match (checked_neg_r64(t.real), checked_neg_r64(t.delta)) {
                (Some(real), Some(delta)) => DeltaRational { real, delta },
                (None, _) | (_, None) => return false,
            }
        };
        // Staged updates: compute every new assignment first, commit only
        // if all of them are representable.
        let mut updates: Vec<(VarId, DeltaRational)> = Vec::new();
        let col_idx = col as usize;
        let new_col = match checked_add_delta(self.assignment[col_idx], delta) {
            Some(v) => v,
            None => return false,
        };
        updates.push((col, new_col));
        if let Some(rows) = self.columns.get(&col).cloned() {
            for b in rows.iter() {
                let a = match self
                    .row_lin_view(*b)
                    .and_then(|r| r.terms.iter().find(|(v, _)| *v == col).copied())
                {
                    Some((_, c)) => c,
                    // A dependent whose row lives in the WIDE store moves
                    // with this flip just the same; skipping it silently
                    // would leave the entry stale (see
                    // `on_nonbasic_bound_change`'s flag discipline). Decline
                    // the whole flip – the staged updates are discarded and
                    // the driver falls back.
                    None => return false,
                };
                let d = match checked_mul_delta(delta, a) {
                    Some(d) => d,
                    None => return false,
                };
                let idx = *b as usize;
                match checked_add_delta(self.assignment[idx], d) {
                    Some(v) => updates.push((*b, v)),
                    None => return false,
                }
            }
        }
        for (v, val) in updates {
            self.assignment[v as usize] = val;
        }
        true
    }

    /// Sum-of-infeasibilities feasibility driver (see
    /// `SimplexConfig::enable_soi`).  Drives the tableau toward feasibility
    /// by minimizing the global infeasibility sum with dual-like steps
    /// (steepest-`|c_j|` entering, min-ratio leaving, Bland after a
    /// degenerate streak, bound flips when no row blocks).
    ///
    /// **Fallback contract**: whenever the driver cannot improve – no
    /// eligible entering column, an unbounded-improvement anomaly, its own
    /// pivot budget, or any exact-arithmetic overflow – control passes to
    /// the standard one-violation driver ([`Self::make_feasible`]) from the
    /// current basis.  Every conflict therefore still comes from the
    /// existing exact explanation path; this driver introduces no new
    /// certificate surface.  Budget exhaustion *without* a fallback answer
    /// sets [`Self::resource_limit`] and returns `Ok(())` exactly like the
    /// standard driver.
    pub(crate) fn make_feasible_soi(&mut self) -> Result<(), Vec<u32>> {
        const SOI_BLAND_STREAK: u32 = 500;
        let mut bland = false;
        let mut degenerate_streak: u32 = 0;
        let mut prev_s: Option<DeltaRational> = None;
        for _ in 0..self.max_pivots {
            let errors = self.collect_soi_errors();
            if errors.is_empty() {
                return Ok(());
            }
            let Some((coefs, s_cur)) = self.build_soi(&errors) else {
                // Exact-arithmetic overflow building the SOI form: resource
                // limit, same convention as the standard driver.
                self.resource_limit = true;
                return Ok(());
            };
            if let Some(p) = prev_s
                && s_cur < p
            {
                degenerate_streak = 0;
            } else {
                degenerate_streak = degenerate_streak.saturating_add(1);
                if degenerate_streak > SOI_BLAND_STREAK {
                    bland = true;
                }
            }
            prev_s = Some(s_cur);

            let Some((col, dir)) = self.soi_entering(&coefs, bland) else {
                // SOI cannot improve from this vertex.  The standard driver
                // finishes the job (its conflict explanations are the
                // existing exact path).
                return self.make_feasible();
            };

            let t_self = self.soi_self_limit(col, dir);
            let t_row = self.soi_ratio(col, dir);
            let Some(t_row) = t_row else {
                // Overflow inside the ratio test: fall back.
                return self.make_feasible();
            };
            // Pivot on the blocking row when it stops the column first;
            // otherwise flip the column to its own opposite bound.
            let row_blocks_first = match (&t_row, &t_self) {
                (Some((t, _, _)), Some(ts)) => *t < *ts,
                (Some(_), None) => true,
                (None, Some(_)) => false,
                (None, None) => {
                    // Improvement unbounded over the box: not decidable
                    // here; let the standard driver take over.
                    return self.make_feasible();
                }
            };
            if row_blocks_first {
                // t_row is Some here by the match above.
                let Some((_, b, to_bound)) = t_row else {
                    return self.make_feasible();
                };
                #[cfg(feature = "std")]
                diag::inc_pivot();
                // The snap stays the HISTORICAL lower-preferred rule: this
                // driver's progress invariant (the violation-sum decrease it
                // measures per step) is calibrated to it – snapping to the
                // ratio's blocking bound instead spins the driver into its
                // budget on `soi_differential` seed 5.  The DdM repair-loop
                // snap (`SnapBound::from_violated`) is the standard
                // driver's semantics; this one keeps its own until the SOI
                // long-step analysis is redone against it.
                let _ = to_bound;
                if !self.pivot(b, col, SnapBound::LowerPreferred) {
                    // Overflow mid-pivot: `pivot` set `resource_limit` and
                    // mutated nothing (transactional contract).  Clear the
                    // flag and hand the (unchanged) state to the standard
                    // driver – it may still terminate via its own path
                    // before hitting the same overflow, and re-sets the
                    // flag if it cannot.
                    self.resource_limit = false;
                    return self.make_feasible();
                }
            } else if !self.soi_bound_flip(col, dir) {
                return self.make_feasible();
            }
        }
        self.resource_limit = true;
        Ok(())
    }

    /// Update variable assignments after pivot
    pub(crate) fn update_assignment(&mut self) {
        let num_vars = self.assignment.len();
        for i in 0..num_vars {
            if !self.basic[i] {
                // Position-preserving, exactly like `crash_basis`: a
                // non-basic already resting at one of its current bounds
                // keeps its value (`nonbasic_rests_at_bound`).  The
                // historical lower-preferred re-snap here silently
                // relocated every repair the search had parked at an
                // UPPER bound – this loop runs after EVERY wide-driven
                // re-derivation (via `crash_basis`), so each wide repair
                // was un-done one call deeper than the crash fix could
                // see: the persistent period-2 cycle of the
                // wide-repair-stall class.
                if self.nonbasic_rests_at_bound(i) {
                    continue;
                }
                let snap = self.lower[i]
                    .as_ref()
                    .map(|lo| lo.value.clone())
                    .or_else(|| self.upper[i].as_ref().map(|hi| hi.value.clone()));
                if let Some(value) = snap {
                    // Wide snap targets land in the exact point store
                    // (narrow stand-ins would fabricate); narrow targets
                    // are the historical fast path.
                    self.snap_point_to(i, &value);
                }
            }
        }
        // CHECKED row-value derivation: a product or sum that leaves
        // `Rational64` width (large coefficients against wide model values –
        // the QF_NIA/VeryMax family reaches this through `crash_basis`)
        // aborts the re-derivation and sets `resource_limit`, the existing
        // "give up honestly" channel: every consumer then reports `Unknown`
        // instead of trusting a wrapped value.  Unchecked, this PANICKED in
        // debug and silently WRAPPED in release – a corrupted assignment
        // vector the pivots would then reason over.
        let mut wide_migrations: Vec<VarId> = Vec::new();
        // Materialize first (the stale path's own cost – it always read
        // canonical rows), then iterate Arcs.
        let row_keys: Vec<VarId> = self.tableau.keys().copied().collect();
        'rows: for var in row_keys {
            let Some(expr) = self.row_lin(var) else {
                continue;
            };
            let var_idx = var as usize;
            if var_idx >= num_vars {
                continue;
            }
            // A term referencing a WIDE-POINT non-basic cannot run the
            // narrow pipeline at all: its stale `assignment` entry would
            // fabricate the row's value without any overflow to catch.
            // Straight to the exact path (narrow the final, else migrate).
            if expr
                .terms
                .iter()
                .any(|(v, _)| self.wide_points.contains_key(v))
            {
                match self.update_row_exact(&expr, num_vars) {
                    Some(val) => {
                        self.assignment[var_idx] = val;
                        continue 'rows;
                    }
                    None => {
                        wide_migrations.push(var);
                        continue 'rows;
                    }
                }
            }
            let mut real = expr.constant;
            let mut delta = Rational64::zero();
            let mut has_stale_ref = false;
            for (v, c) in &expr.terms {
                let v_idx = *v as usize;
                if v_idx >= num_vars {
                    has_stale_ref = true;
                    break;
                }
                let a = &self.assignment[v_idx];
                let prod = (checked_eval_mul(&a.real, c), checked_eval_mul(&a.delta, c));
                match prod {
                    (Some(pr), Some(pd)) => {
                        match (checked_eval_add(&real, &pr), checked_eval_add(&delta, &pd)) {
                            (Some(r2), Some(d2)) => {
                                real = r2;
                                delta = d2;
                            }
                            _ => {
                                // The i64 pipeline overflowed MID-SUM.  That
                                // does not mean the ROW's value is out of
                                // range: denominators cancel, and an
                                // intermediate can leave `i64` while the final
                                // fits.  Recompute THIS row exactly
                                // (`BigRational`, cold path) and narrow the
                                // final; only a final that still does not fit
                                // declines the derivation.
                                match self.update_row_exact(&expr, num_vars) {
                                    Some(val) => {
                                        self.assignment[var_idx] = val;
                                        continue 'rows;
                                    }
                                    None => {
                                        // The row's exact VALUE does not fit –
                                        // MIGRATE the row to the wide store
                                        // (item 28's capture, applied at
                                        // re-derivation): its meaning survives
                                        // exactly, the basic's value is
                                        // re-derived exactly each pass, and the
                                        // convergence classification owns the
                                        // verdict. Declining here (the old
                                        // behavior) made any trajectory that
                                        // visits such a point `unknown` – the
                                        // chain-under-narrow-dir2 deflection.
                                        wide_migrations.push(var);
                                        continue 'rows;
                                    }
                                }
                            }
                        }
                    }
                    _ => match self.update_row_exact(&expr, num_vars) {
                        Some(val) => {
                            self.assignment[var_idx] = val;
                            continue 'rows;
                        }
                        None => {
                            wide_migrations.push(var);
                            continue 'rows;
                        }
                    },
                }
            }
            if !has_stale_ref {
                self.assignment[var_idx] = DeltaRational { real, delta };
            }
        }
        // Migrations: rows whose exact value left `Rational64` move to the
        // wide store (column index already covers both; the slack keeps
        // its bounds; the basic becomes unpivable – the wide semantics).
        for var in wide_migrations {
            self.rows_ver = self.rows_ver.wrapping_add(1);
            if let Some(entry) = self.tableau.remove(&var) {
                self.basic_list_remove(var);
                // The narrow store's fraction-free encoding dies with the
                // narrow row (wide rows never take the integer path).
                let lin = entry.lin_owned();
                let big = BigLinExpr {
                    terms: lin.terms.iter().map(|(v, c)| (*v, big_r64(c))).collect(),
                    constant: big_r64(&lin.constant),
                };
                self.wide_rows.insert(var, big);
                let vi = var as usize;
                if vi < self.basic.len() {
                    // stays basic (wide semantics); flag pending so the
                    // convergence classification reads it.
                    let bounded = self.lower.get(var as usize).is_some_and(|b| b.is_some())
                        || self.upper.get(var as usize).is_some_and(|b| b.is_some());
                    if bounded {
                        self.wide_pending = true;
                    }
                }
            }
        }
        // Wide rows: re-derived EXACTLY every pass (their values can
        // overflow intermediate-wise while the final fits, so the checked
        // fast path is not even attempted – exact is the only path). An
        // unrepresentable value is TRANSIENT mid-search – the search may
        // well move to a point where it narrows (a satisfied constraint's
        // slack is often exactly 0) – so it never breaks this pass: an
        // UNBOUNDED wide slack's value is irrelevant (nothing reads it),
        // and a bounded one flags `wide_pending` for the convergence
        // points to classify exactly.
        self.wide_pending = false;
        for (var, wexpr) in &self.wide_rows {
            let var_idx = *var as usize;
            if var_idx >= num_vars {
                continue;
            }
            match self.eval_big_expr(wexpr) {
                Some(val) => self.assignment[var_idx] = val,
                None => {
                    let bounded = self.lower.get(var_idx).is_some_and(|b| b.is_some())
                        || self.upper.get(var_idx).is_some_and(|b| b.is_some());
                    if bounded {
                        self.wide_pending = true;
                    }
                }
            }
        }
    }

    /// Exact (`BigRational`) fallback for one row's assignment value when
    /// the `i64` pipeline overflowed mid-derivation.  `None` = the row's
    /// final value itself does not fit `Rational64` (the honest give-up).
    pub(crate) fn update_row_exact(
        &self,
        expr: &LinExpr,
        num_vars: usize,
    ) -> Option<DeltaRational> {
        let big = |r: &Rational64| -> num_rational::BigRational {
            num_rational::BigRational::new(
                num_bigint::BigInt::from(*r.numer()),
                num_bigint::BigInt::from(*r.denom()),
            )
        };
        let narrow = |r: &num_rational::BigRational| -> Option<Rational64> {
            Some(Rational64::new(
                num_traits::ToPrimitive::to_i64(r.numer())?,
                num_traits::ToPrimitive::to_i64(r.denom())?,
            ))
        };
        let mut real = big(&expr.constant);
        let mut delta = num_rational::BigRational::zero();
        for (v, c) in &expr.terms {
            let v_idx = *v as usize;
            if v_idx >= num_vars {
                return None; // stale ref: no exact value either
            }
            // Wide-point terms contribute their EXACT value (the stale
            // narrow entry is not a stand-in).
            let (ar, ad) = match self.wide_points.get(v) {
                Some(w) => (w.real.clone(), w.delta.clone()),
                None => {
                    let a = &self.assignment[v_idx];
                    (big(&a.real), big(&a.delta))
                }
            };
            let cb = big(c);
            real += ar * &cb;
            delta += ad * &cb;
        }
        Some(DeltaRational {
            real: narrow(&real)?,
            delta: narrow(&delta)?,
        })
    }

    /// Shared store/crossing decision for one derived (exact) bound: test
    /// the crossing on the EXACT pair, weaken only for storage.
    pub(crate) fn slice6_consider(
        &mut self,
        var: VarId,
        lower: bool,
        value: BigDeltaRational,
        reasons: SmallVec<[u32; 4]>,
        is_int: bool,
        out: &mut Slice6Out,
    ) {
        let BigDeltaRational { real, delta } = value;
        let (propagated, pending) = (&mut out.propagated, &mut out.pending);
        let idx = var as usize;
        if idx >= self.assignment.len() || reasons.is_empty() {
            return;
        }
        let opposite = if lower {
            self.upper.get(idx).and_then(Option::as_ref)
        } else {
            self.lower.get(idx).and_then(Option::as_ref)
        };
        if let Some(opp) = opposite
            && self.cmp_bound_big(&real, &delta, &opp.value)
                == if lower {
                    core::cmp::Ordering::Greater
                } else {
                    core::cmp::Ordering::Less
                }
        {
            let mut conflict: Vec<u32> = Vec::new();
            for r in reasons.iter().copied().chain(opp.all_reasons()) {
                if !conflict.contains(&r) {
                    conflict.push(r);
                }
            }
            // First-writer-wins: every plant site is a GENUINE crossing of
            // the current bound state (sound to export whichever fires), so
            // keeping the FIRST makes the exported conflict a deterministic
            // function of the input state – invariant under the derivation
            // stamps' skipping (a last-writer-wins slot made the winner
            // depend on which unchanged-input rows re-derived, coupling the
            // conflict choice to the caching and breaking trajectory
            // identity; measured: the rehome original's store sequence
            // diverged at 21 354 exactly here).
            pending.get_or_insert(conflict);
            return;
        }
        // STORAGE: the exact value, narrowed when it fits and WIDE when it
        // does not – the i64-fit requirement that used to discard (or, for
        // integer variables, `weaken_int_bound`-decline) derived bounds
        // beyond width is gone with the widened bound store.  For an
        // INTEGER variable the integral tightening (`ceil` for lower /
        // `floor` for upper, shifted by the infinitesimal's sign) is the
        // EXACT integer consequence of the derived bound, applied in
        // `BigRational` so branch-scale bounds store exactly.
        let value = {
            let v = if is_int {
                Self::tighten_int_bound_exact(&real, &delta, lower)
            } else {
                BigDeltaRational { real, delta }
            };
            match v.narrow() {
                Some(n) => BoundValue::Narrow(n),
                None => return, // BISECT: old drop behavior
            }
        };
        let is_tighter = if lower {
            match &self.lower[idx] {
                None => true,
                Some(existing) => value.cmp_value(&existing.value) == core::cmp::Ordering::Greater,
            }
        } else {
            match &self.upper[idx] {
                None => true,
                Some(existing) => value.cmp_value(&existing.value) == core::cmp::Ordering::Less,
            }
        };
        if is_tighter {
            propagated.push(PropagatedBound {
                var,
                is_lower: lower,
                value,
                reasons,
            });
        }
    }

    /// Whether the current state is a FEASIBLE basic solution: re-derives
    /// the assignment first when it is stale (pops invalidate nothing but
    /// leave basic values from the popped scope's pivots), then asks
    /// `find_violating`.  Consumers that read variable values without a
    /// fresh `check` – the branch-and-bound leaf and integral-dive paths,
    /// before snapshotting a model – must gate on this: a stale or
    /// mid-flight state can hold basic values outside their bound windows,
    /// and snapshotting it publishes a model that violates asserted atoms
    /// (the QF_ANIA/sum10 invalid-model class).
    pub fn state_feasible(&mut self) -> bool {
        if !self.assignment_current {
            self.crash_basis();
            if self.resource_limit {
                // Overflowed re-derivation: no model may be snapshotted.
                return false;
            }
        }
        if self.find_violating().is_some() {
            return false;
        }
        // A model snapshot must also satisfy every bounded wide row: the
        // exact classification is the only witness for a row whose value
        // could not be stored.
        if self.wide_pending
            && self.wide_rows.iter().any(|(var, wexpr)| {
                let idx = *var as usize;
                let bounded = self.lower.get(idx).is_some_and(|b| b.is_some())
                    || self.upper.get(idx).is_some_and(|b| b.is_some());
                bounded && self.wide_row_violated(wexpr, idx).is_some_and(|v| v)
            })
        {
            return false;
        }
        true
    }

    /// Whether any row of the narrow tableau is marked (the debug check
    /// behind the scan skip: a skipped pass finds this clear by construction).
    pub(crate) fn s6_any_tableau_row_marked(&self) -> bool {
        self.tableau
            .keys()
            .any(|var| self.s6_mark.get(*var as usize).is_some_and(|&m| m))
    }

    /// Count one scan event, here and in the process-wide census.
    #[inline]
    pub(crate) fn s6_count(&mut self, kind: S6ScanKind, n: u64) {
        self.s6_census[kind as usize] += n;
        s6_scan_trace_add(kind, n);
    }

    /// This tableau's slice-6 candidate-scan census, in [`S6ScanKind`]
    /// order: passes run, passes that walked the narrow tableau, and the
    /// tableau rows the skipped walks would have visited.  Resets never.
    #[must_use]
    pub fn s6_scan_census(&self) -> [u64; S6ScanKind::KindCount as usize] {
        self.s6_census
    }

    /// Mark every narrow row whose slice-6 derivation stamp reads `var`'s
    /// bound version: its own row when `var` is basic, and the rows of the
    /// basics in its column. A superset by construction of the rows whose
    /// stamp the bump can change (the column index is the exact set of
    /// narrow rows referencing `var`).
    pub(crate) fn s6_mark_rows_of(&mut self, var: VarId) {
        let any_marked = &mut self.s6_any_marked;
        let mut mark = |basic: VarId, marked: &mut Vec<bool>| {
            let bi = basic as usize;
            if bi >= marked.len() {
                marked.resize(bi + 1, false);
            }
            marked[bi] = true;
            *any_marked = true;
        };
        if self.tableau.contains_key(&var) {
            mark(var, &mut self.s6_mark);
        }
        if let Some(rows) = self.columns.get(&var).cloned() {
            for &basic in rows.iter() {
                mark(basic, &mut self.s6_mark);
            }
        }
    }

    /// Mark every row a bound change on `var` can change: `var`'s own row
    /// when it is basic, and the rows of the basics whose rows reference it.
    pub(crate) fn aprop_mark_rows_of(&mut self, var: VarId) {
        let mark = |basic: VarId, marked: &mut Vec<bool>, dirty: &mut Vec<VarId>| {
            let bi = basic as usize;
            if bi >= marked.len() {
                marked.resize(bi + 1, false);
            }
            if !marked[bi] {
                marked[bi] = true;
                dirty.push(basic);
            }
        };
        if self.is_basic(var as usize) {
            mark(var, &mut self.aprop_row_marked, &mut self.aprop_dirty_rows);
        }
        if let Some(rows) = self.columns.get(&var).cloned() {
            for &basic in rows.iter() {
                mark(
                    basic,
                    &mut self.aprop_row_marked,
                    &mut self.aprop_dirty_rows,
                );
            }
        }
    }

    /// Pop the next stale row's basic (empty once the set is drained).
    pub fn take_dirty_row(&mut self) -> Option<VarId> {
        let basic = self.aprop_dirty_rows.pop()?;
        self.aprop_row_marked[basic as usize] = false;
        Some(basic)
    }
}
