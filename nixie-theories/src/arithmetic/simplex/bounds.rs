//! `Simplex`: the bounds half of the implementation, split out of the parent
//! module so that file holds the struct, the configuration and construction only
//! (issue #64).

use super::*;

impl Simplex {
    /// Snap the non-basic variable at `idx` into its (possibly just changed)
    /// bound window and propagate the resulting value delta through every
    /// row that references it, keeping basic assignments consistent with the
    /// tableau.  O(column of `idx`).
    ///
    /// This is the Dutertre–de Moura incremental assignment update for a
    /// non-basic bound change; it replaces the previous "mark the whole
    /// assignment stale and re-derive the tableau on the next `check`"
    /// behaviour, which cost O(tableau·terms) on every pop/assert.
    pub(crate) fn on_nonbasic_bound_change(&mut self, idx: usize) {
        if idx >= self.assignment.len() || self.is_basic(idx) {
            return;
        }
        // Same discipline as `pivot`: delta-propagating from a stale vector
        // compounds the staleness into every dependent.  Re-derive first.
        if !self.assignment_current {
            self.crash_basis();
            if self.resource_limit {
                // The re-derivation overflowed: propagating deltas from a
                // partially wrapped vector would fabricate consequences.
                // `crash_basis` left `assignment_current` false – the flag
                // stays honest for the next consumer.
                return;
            }
        }
        let var = idx as VarId;
        // A BASIC variable's value is DERIVED from its row – snapping it
        // into the new window would desync the entry from the row (the
        // row still evaluates to the old point), and the pivot delta
        // algebra trusts that consistency (the delta-vs-reeval canary
        // caught the desync the moment exact-int branch bounds made the
        // derived bounds tight enough to exercise it).  The honest
        // semantics for a basic outside its new window is a VIOLATION:
        // `find_violating` reads the bounds directly and the repair pivot
        // drives the entry back in.  `pop`'s re-snap and `crash_basis`
        // already skip basics for exactly this reason.
        if idx < self.basic.len() && self.basic[idx] {
            return;
        }
        let old = self.assignment[idx];
        let mut new = old;
        // Exact comparisons: a WIDE bound (beyond `Rational64` width)
        // still orders against the narrow point, and a snap into it lands
        // in the wide point store (`snap_point_to`), leaving `assignment`
        // stale for the exact re-derivation – never a fabricated narrow
        // stand-in.
        let mut snapped_wide = false;
        let lo_v = self.lower[idx].as_ref().and_then(|lo| {
            (lo.value.cmp_narrow(&new) == core::cmp::Ordering::Greater).then(|| lo.value.clone())
        });
        if let Some(v) = lo_v {
            match self.snap_point_to(idx, &v) {
                Some(nv) => new = nv,
                None => snapped_wide = true,
            }
        }
        if !snapped_wide {
            let hi_v = self.upper[idx].as_ref().and_then(|hi| {
                (hi.value.cmp_narrow(&new) == core::cmp::Ordering::Less).then(|| hi.value.clone())
            });
            if let Some(v) = hi_v {
                match self.snap_point_to(idx, &v) {
                    Some(nv) => new = nv,
                    None => snapped_wide = true,
                }
            }
        }
        if snapped_wide {
            // The exact point is recorded; only the dependents' incremental
            // updates are skipped (the staleness flag set by
            // `snap_point_to` drives the full exact re-derivation).
            return;
        }
        if new == old {
            return;
        }
        self.set_assignment(idx, new);
        // Checked snap delta: the subtraction itself can leave `i64` width
        // (a non-basic jumping from a deep negative bound to a deep
        // positive one), and a wrapped delta would corrupt every dependent
        // it propagates to – the same contract as the pivot's snap delta.
        // Defer to the full re-derivation instead of guessing.
        let Some(delta) = checked_sub_delta(new, old) else {
            // The snapped non-basic value itself is exact (it is a bound
            // value); only the dependents' updates are skipped, so the
            // staleness flag – never `resource_limit`, which `crash_basis`
            // alone may set through a failed full derivation.
            self.assignment_current = false;
            return;
        };
        // Deep-copy the column list: updating assignments mutates nothing in
        // `columns`, but the borrow checker needs the split.
        let dependents: SmallVec<[VarId; 4]> = self
            .columns
            .get(&var)
            .map(|c| (**c).clone())
            .unwrap_or_default();
        for b in dependents {
            let bi = b as usize;
            if bi >= self.assignment.len() {
                continue;
            }
            // Checked delta propagation with an exact (`BigRational`) retry
            // and a narrowed final – the item-14 pattern: `Δ · c` and the
            // accumulating sum legitimately leave `i64` width on
            // wide-coefficient rows while the row's final value fits
            // (magnitudes cancel), so the retry keeps the incremental
            // update sound AND complete everywhere the final narrows.
            // Only a final that does not fit defers, through the staleness
            // flag (`crash_basis` owns the honest `resource_limit`
            // verdict). Unchecked, the multiply PANICKED in debug and
            // silently WRAPPED in release – a corrupted dependent every
            // later decision trusted (the debug-panic sweep fired exactly
            // here via `note_bound_change` once bound derivation reached
            // wide-coefficient rows).
            //
            // A dependent whose row lives in the WIDE store (or a stale
            // column entry pointing at no row) must NOT be silently
            // skipped: its basic's value moves with this non-basic's snap
            // just the same, and the wide store's value is only re-derived
            // by `update_assignment`'s wide pass. Skipping without the
            // staleness flag left the entry stale by exactly `Δ · coef`
            // (the 2026-09-15 wide-coefficient false-`unsat`: the stale
            // entry survived the row's later narrow-back into the tableau
            // – the substitution preserves the row's function, not the
            // entry's value – and the phony violation drove an invalid
            // conflict). Flag the vector and let the next guard re-derive.
            let updated = self.row_lin(b).map(|row| {
                row.terms
                    .iter()
                    .find(|(v, _)| *v == var)
                    .map(|(_, c)| *c)
                    .and_then(|coef| {
                        checked_mul_delta(delta, coef)
                            .and_then(|d| checked_add_delta(self.assignment[bi], d))
                            .or_else(|| self.eval_expr(&row))
                    })
            });
            match updated {
                Some(Some(v)) => self.set_assignment(bi, v),
                Some(None) => self.assignment_current = false,
                None => self.assignment_current = false,
            }
        }
    }

    /// Whether the most recent feasibility run (`check` / `dual_simplex`) gave up
    /// after exhausting the pivot budget without a definitive answer.
    ///
    /// If this returns `true`, the last `Ok(())` is a *resource limit*, not a
    /// proof of feasibility, and any satisfiability decision built on top of the
    /// simplex must be reported as `Unknown`.
    #[inline]
    #[must_use]
    pub fn resource_limit_reached(&self) -> bool {
        self.resource_limit
    }

    /// Get the current value of a variable (returns the real part)
    #[inline]
    #[must_use]
    pub fn value(&self, var: VarId) -> Rational64 {
        self.assignment
            .get(var as usize)
            .map(|d| d.real)
            .unwrap_or_default()
    }

    /// Get the current delta-rational value of a variable
    #[inline]
    #[must_use]
    pub fn delta_value(&self, var: VarId) -> DeltaRational {
        self.assignment
            .get(var as usize)
            .copied()
            .unwrap_or_default()
    }

    /// The HONEST delta-rational value of `var`, wide-store aware.
    ///
    /// A variable whose defining row lives in the wide store (the
    /// dual-width pivot) has a trustworthy `assignment` entry only while
    /// its exact value NARROWS: `update_assignment` stores exactly what
    /// fits and leaves a stale entry otherwise (the `wide_pending`
    /// classification's input).  Reading the raw entry then FABRICATES a
    /// value – the false-`sat` class of 2026-09-15: an `Int` variable
    /// wide-basic at an unrepresentable fractional optimum read as
    /// integral `0`, and branch-and-bound accepted it as a model.  This
    /// read re-derives wide basics EXACTLY from their row; `None` = no
    /// honest narrow value exists (the caller must decline, never guess).
    #[must_use]
    pub fn delta_value_exact(&self, var: VarId) -> Option<DeltaRational> {
        // Row over point – see `point_value_exact`'s priority note.
        if let Some(wexpr) = self.wide_rows.get(&var) {
            return self.eval_big_expr(wexpr);
        }
        if let Some(w) = self.wide_points.get(&var) {
            return w.narrow();
        }
        Some(self.delta_value(var))
    }

    /// The point value of a variable whose every channel is NARROW – no
    /// defining wide row, no wide point – as the `DeltaRational` of its
    /// assignment entry; `None` for a variable on a wide channel or out of
    /// range, whose honest value is the exact read ([`Self::point_value_exact`]).
    ///
    /// This is the fast path for consumers that round or compare in `i64`
    /// and widen only the result (the #102 study: the LIA final check's
    /// `BigRational` widening of every integer variable at every check was
    /// 30 % of the growing script).  A `None` says "take the exact path",
    /// never "no value": the two reads agree wherever both exist, so a
    /// consumer that widens what this returns computes what the exact read
    /// would have.
    #[inline]
    #[must_use]
    pub fn narrow_point_value(&self, var: VarId) -> Option<DeltaRational> {
        if self.wide_rows.contains_key(&var) || self.wide_points.contains_key(&var) {
            return None;
        }
        self.assignment.get(var as usize).copied()
    }

    /// Whether `var`'s point value is integral and carries no infinitesimal
    /// (Z3's `has_inf_int` test): read narrowly where every channel is
    /// narrow ([`Self::narrow_point_value`]), exactly otherwise; `None` when
    /// there is no exact value at all, where nothing may be accepted.  The
    /// two reads agree wherever both exist (the remainder test is the
    /// reduced form's `is_integer`).
    #[inline]
    #[must_use]
    pub(crate) fn point_is_integral_exact(&self, var: VarId) -> Option<bool> {
        match self.narrow_point_value(var) {
            Some(narrow) => {
                Some(narrow.delta.is_zero() && *narrow.real.numer() % *narrow.real.denom() == 0)
            }
            None => self
                .point_value_exact(var)
                .map(|exact| exact.real.is_integer() && exact.delta.is_zero()),
        }
    }

    /// The EXACT point value of `var` (a `BigDeltaRational`): the wide
    /// point store's entry when one exists, the wide row's exact evaluation
    /// for a wide basic, else the (exact) narrow assignment widened.  This
    /// is the honest read for consumers that must not fabricate – equality
    /// derivation, model publication – where [`Self::delta_value_exact`]'s
    /// narrowed form does not exist.
    #[must_use]
    pub fn point_value_exact(&self, var: VarId) -> Option<BigDeltaRational> {
        // A variable with a DEFINING WIDE ROW is basic: its value is the
        // row's live evaluation.  A wide point parked from a previous
        // nonbasic life is a leftover – reading it first would shadow the
        // row with a frozen stale value that drifts apart as the search
        // moves the row's terms (the item-95 defect: the J5 cert-false
        // class's mechanism).  The row wins; a lone point (a genuine
        // nonbasic at a wide bound) is unchanged.
        if let Some(wexpr) = self.wide_rows.get(&var) {
            let (real, delta) = self.eval_big_raw(wexpr)?;
            return Some(BigDeltaRational { real, delta });
        }
        if let Some(w) = self.wide_points.get(&var) {
            return Some(w.clone());
        }
        self.assignment
            .get(var as usize)
            .map(BigDeltaRational::from_narrow)
    }

    /// Assign `var`'s POINT value from a bound value, exactly.  A narrow
    /// target lands in `assignment` (any wide point is retired); a wide
    /// target lands in the wide point store with `assignment` left holding
    /// the stale representative and the staleness flag DOWN (narrow
    /// consumers re-derive through the existing guard; exact consumers read
    /// the point).  Returns the narrow value written, when one was.
    pub(crate) fn snap_point_to(
        &mut self,
        idx: usize,
        value: &BoundValue,
    ) -> Option<DeltaRational> {
        match value.narrow() {
            Some(v) => {
                self.set_assignment(idx, v);
                self.wide_points.remove(&(idx as VarId));
                Some(v)
            }
            None => {
                self.wide_points.insert(idx as VarId, value.to_big());
                self.assignment_current = false;
                None
            }
        }
    }

    /// The EXACT value (`BigRational`) of a wide basic's defining row – the
    /// standard (real) part of `eval_big_raw`, which the wide pass already
    /// recomputes on every re-derivation.  `None` only on a stale reference
    /// (no row, or an unassigned column).  This is the wide-value
    /// PUBLICATION channel: a value that does not fit `Rational64` is still
    /// exactly known here, and a model that needs it is honest to print.
    pub fn wide_basic_value_exact(&self, var: VarId) -> Option<num_rational::BigRational> {
        let wexpr = self.wide_rows.get(&var)?;
        let (real, _delta) = self.eval_big_raw(wexpr)?;
        Some(real)
    }

    /// The EXACT delta-rational of a wide basic's defining row (both parts),
    /// for model publication's δ-instantiation; see
    /// [`Self::wide_basic_value_exact`].
    #[must_use]
    pub fn wide_basic_delta_exact(&self, var: VarId) -> Option<BigDeltaRational> {
        let wexpr = self.wide_rows.get(&var)?;
        let (real, delta) = self.eval_big_raw(wexpr)?;
        Some(BigDeltaRational { real, delta })
    }

    /// Branch bounds `(floor, ceil)` for a WIDE-basic variable, derived
    /// from its exact UN-NARROWED value: intermediates beyond `i64` still
    /// have small integer floors/ceils (`−9 − 41/2⁶³` branches at
    /// `−10 / −9`), so the search stays decidable where the narrowed
    /// value alone would force an honest decline.  `None` when the
    /// variable is not wide-basic, its row is not evaluable, or even the
    /// floor/ceil leave `i64` (no representable branch bound exists –
    /// the caller declines).
    #[must_use]
    pub fn wide_floor_ceil_big(&self, var: VarId) -> Option<(i64, i64)> {
        use num_traits::ToPrimitive as _;
        let (floor, ceil) = self.wide_floor_ceil_exact(var)?;
        Some((floor.to_i64()?, ceil.to_i64()?))
    }

    /// Branch bounds (`floor`, `ceil`) for a variable whose exact value is
    /// wide, as EXACT integral `BigRational`s – the widened branch channel:
    /// a branch bound beyond `i64` (the value's floor/ceil at `2^63`-scale)
    /// exists exactly here where `wide_floor_ceil_big` declined, so the
    /// branch-and-bound's `Underivable` arm disappears into an exact
    /// branch on the widened bound store.  `None` when the variable is
    /// not wide, its row is not evaluable, or the value has no floor/ceil
    /// (impossible for a rational – kept for exhaustiveness).
    #[must_use]
    pub fn wide_floor_ceil_exact(
        &self,
        var: VarId,
    ) -> Option<(num_rational::BigRational, num_rational::BigRational)> {
        let exact = self.point_value_exact(var)?;
        Some(Self::floor_ceil_big(&exact.real, &exact.delta))
    }

    /// Branch bounds of an exact delta-rational, mirroring
    /// `DeltaRational::floor`/`ceil`: an integral real part shifts by the
    /// infinitesimal's sign (`r − δ` floors to `r − 1`, `r + δ` ceils to
    /// `r + 1`); a fractional real part's bounds ignore the infinitesimal.
    /// The bounds are integral and never equal (a fractional real has
    /// `floor < ceil`; an integral real with a nonzero infinitesimal shifts
    /// one of them), so every branch is a genuine split.
    pub(crate) fn floor_ceil_big(
        real: &num_rational::BigRational,
        delta: &num_rational::BigRational,
    ) -> (num_rational::BigRational, num_rational::BigRational) {
        use num_rational::BigRational as BR;
        let (mut floor, mut ceil) = (real.floor(), real.ceil());
        if real.fract().is_zero() {
            if *delta < BR::zero() {
                floor -= BR::one();
            } else if *delta > BR::zero() {
                ceil += BR::one();
            }
        }
        (floor, ceil)
    }

    /// Iterate the wide store: `(basic variable, exact row)`.
    pub fn wide_rows_iter(&self) -> impl Iterator<Item = (VarId, &BigLinExpr)> {
        self.wide_rows.iter().map(|(v, e)| (*v, e))
    }

    /// Whether `var`'s defining row lives in the wide store.
    #[must_use]
    pub fn is_wide_basic(&self, var: VarId) -> bool {
        self.wide_rows.contains_key(&var)
    }

    /// Whether the assignment vector is current (the atom-row canary's
    /// freshness gate: a stale basic entry is not evidence of anything).
    pub fn assignment_is_current(&self) -> bool {
        self.assignment_current
    }

    /// Retire any wide POINT parked for `var`: the variable is gaining (or
    /// already has) a DEFINING ROW, and a leftover point from a previous
    /// nonbasic life would shadow the row in every exact read
    /// (`point_value_exact` consults the point store first) – a frozen
    /// stale value disagreeing with the live row's evaluation, drifting
    /// apart as the search moves the row's terms (the item-95 defect:
    /// a parked point 842 vs a row evaluating 864+ over its own reads;
    /// every snapshot, key-form evaluation, and model publication read
    /// the frozen point while the constraint machinery composed through
    /// the row – the J5 cert-false class's mechanism).
    pub(crate) fn retire_wide_point(&mut self, var: VarId) {
        if self.wide_points.remove(&var).is_some() {
            self.assignment_current = false;
        }
    }

    /// Whether `var` currently carries any bound (the atom-row canary's
    /// liveness gate).
    pub fn has_live_bound(&self, var: VarId) -> bool {
        let i = var as usize;
        self.lower.get(i).is_some_and(Option::is_some)
            || self.upper.get(i).is_some_and(Option::is_some)
    }

    /// Whether `var` rests at a WIDE POINT (a non-basic snapped to a bound
    /// beyond `Rational64` width – its `assignment` entry is stale by
    /// design, exactly a wide basic's is).  The honest-value guards in the
    /// theory layer must cover BOTH wide channels: a wide-point integer
    /// reading its raw entry published a fabricated `0` while its exact
    /// value sat at `-9.2×10¹⁸`.
    #[must_use]
    pub fn is_wide_point(&self, var: VarId) -> bool {
        self.wide_points.contains_key(&var)
    }

    /// Concrete positive rational to substitute for the infinitesimal `δ` when
    /// turning the delta-rational assignment into an ordinary rational model.
    ///
    /// A strict bound such as `x > 0` is stored as the delta-rational lower
    /// bound `(0, 1)` and the assignment then sits at `0 + δ`.  Reading back
    /// only the real part reports `x = 0`, which *violates* the very constraint
    /// that produced it.  The fix is the standard δ-instantiation of
    /// Dutertre & de Moura's "Simplex for DPLL(T)": pick the largest `δ₀ ∈ (0,1]`
    /// for which every bound still holds after substituting `δ := δ₀`.
    ///
    /// Each bound contributes a constraint of the form `dr + dd·δ ≥ 0` where
    /// `dr`/`dd` are the real/delta gaps between the assignment and the bound.
    /// Only `dd < 0` can be violated by a large δ, and feasibility of the
    /// delta-rational assignment guarantees `dr > 0` in that case, so the
    /// binding limit is `δ ≤ dr / (-dd)`.  Tableau rows are linear in δ and are
    /// preserved by any substitution, so bounds are the only source of
    /// constraints.
    ///
    /// Reference: Z3's `lp::lar_solver::get_model` delta adjustment.
    #[must_use]
    /// Whether any bound or point in the system is wide: the narrow
    /// instantiation below may not read those, so its callers must defer
    /// to [`Self::delta_instantiation_exact`] (the model-value channel
    /// handles it; a wrong `δ₀` here would publish a witness that violates
    /// the very strict bound that produced it).
    pub(crate) fn has_wide_bound_state(&self) -> bool {
        !self.wide_points.is_empty()
            || self
                .lower
                .iter()
                .flatten()
                .any(|b| matches!(b.value, BoundValue::Wide(_)))
            || self
                .upper
                .iter()
                .flatten()
                .any(|b| matches!(b.value, BoundValue::Wide(_)))
    }

    /// The narrow `δ₀`; `None` while any bound or point is wide (see
    /// `has_wide_bound_state`) – the exact variant owns those states.
    pub fn delta_instantiation(&self) -> Option<Rational64> {
        if self.has_wide_bound_state() {
            return None;
        }
        self.delta_instantiation_narrow()
    }

    /// The EXACT `δ₀` (a positive `BigRational`): the largest value in
    /// `(0, 1]` for which every bound still holds after substituting
    /// `δ := δ₀`, computed over the EXACT point values (wide points and
    /// wide rows included – no stale entries).  `None` when a binding
    /// constraint admits no positive instantiation (a stale or infeasible
    /// state: publishing any value would fabricate a witness, so the
    /// caller declines).
    #[must_use]
    pub fn delta_instantiation_exact(&self) -> Option<num_rational::BigRational> {
        use num_rational::BigRational as BR;
        let mut delta = BR::from(num_bigint::BigInt::from(1));
        for idx in 0..self.assignment.len() {
            let assigned = self.point_value_exact(idx as VarId)?;
            if let Some(bound) = self.lower.get(idx).and_then(Option::as_ref) {
                // assigned >= lower  =>  (a.real - l.real) + (a.delta - l.delta)·δ >= 0
                let dr = &assigned.real - &bound.value.real_big();
                let dd = &assigned.delta - &bound.value.delta_big();
                if dd.is_negative() {
                    if !dr.is_positive() {
                        return None;
                    }
                    let limit = dr / -dd;
                    if limit < delta {
                        delta = limit;
                    }
                }
            }
            if let Some(bound) = self.upper.get(idx).and_then(Option::as_ref) {
                // assigned <= upper  =>  (u.real - a.real) + (u.delta - a.delta)·δ >= 0
                let dr = bound.value.real_big() - &assigned.real;
                let dd = bound.value.delta_big() - &assigned.delta;
                if dd.is_negative() {
                    if !dr.is_positive() {
                        return None;
                    }
                    let limit = dr / -dd;
                    if limit < delta {
                        delta = limit;
                    }
                }
            }
        }
        if !delta.is_positive() {
            return None;
        }
        Some(delta)
    }

    /// The narrow `δ₀` over an all-narrow system (the
    /// [`Self::delta_instantiation`] wrapper guarantees no wide bounds or
    /// points exist when this runs; a wide read here would be a contract
    /// violation, so it declines rather than skips).
    pub(crate) fn delta_instantiation_narrow(&self) -> Option<Rational64> {
        // Smallest representable positive rational, used as a conservative
        // fallback when an exact ratio overflows `Rational64`.
        let tiny = Rational64::new(1, i64::MAX);
        let mut delta = Rational64::one();
        let mut tighten = |dr: Rational64, dd: Rational64| {
            // Constraint `dr + dd·δ >= 0`.  Non-negative `dd` can never be
            // violated by a positive δ, and a non-positive `dr` means the
            // delta-rational assignment already violates this bound (the state
            // is infeasible) – nothing to instantiate.
            if !dd.is_negative() || !dr.is_positive() {
                return;
            }
            let limit = checked_neg_r64(dd).and_then(|neg_dd| checked_div_r64(dr, neg_dd));
            match limit {
                Some(cand) => {
                    if cand < delta {
                        delta = cand;
                    }
                }
                // Ratio not representable: clamp to the smallest positive value
                // rather than risk keeping a δ that breaks the bound.
                None => {
                    if tiny < delta {
                        delta = tiny;
                    }
                }
            }
        };
        for (idx, assigned) in self.assignment.iter().enumerate() {
            if let Some(bound) = self.lower.get(idx).and_then(Option::as_ref) {
                // assignment >= lower  =>  (a.real - l.real) + (a.delta - l.delta)·δ >= 0
                let bval = bound.value.narrow()?;
                if let (Some(dr), Some(dd)) = (
                    checked_neg_r64(bval.real).and_then(|n| checked_add_r64(assigned.real, n)),
                    checked_neg_r64(bval.delta).and_then(|n| checked_add_r64(assigned.delta, n)),
                ) {
                    tighten(dr, dd);
                }
            }
            if let Some(bound) = self.upper.get(idx).and_then(Option::as_ref) {
                // assignment <= upper  =>  (u.real - a.real) + (u.delta - a.delta)·δ >= 0
                let bval = bound.value.narrow()?;
                if let (Some(dr), Some(dd)) = (
                    checked_neg_r64(assigned.real).and_then(|n| checked_add_r64(bval.real, n)),
                    checked_neg_r64(assigned.delta).and_then(|n| checked_add_r64(bval.delta, n)),
                ) {
                    tighten(dr, dd);
                }
            }
        }
        Some(delta)
    }

    /// Set a lower bound (x >= value).
    ///
    /// Monotone: a lower bound only ever *tightens*.  With interned rows,
    /// both polarities of an atom and every re-assertion set bounds on the
    /// SAME slack, so a weaker re-assertion (e.g. replaying `x >= 0` from a
    /// resync) must never relax the strict `x >= 0 + δ` a `x > 0` atom set
    /// earlier at a still-live scope – bounds are consequences of asserted
    /// literals, and keeping the tighter of the two can only exclude points
    /// some live atom forbids.  A no-op tightening records nothing, so the
    /// scope pop of the tighter bound still restores correctly (LIFO).
    pub fn set_lower(&mut self, var: VarId, value: Rational64, reason: u32) {
        self.set_lower_delta(
            var,
            DeltaRational::from_rational(value),
            smallvec::smallvec![reason],
        );
    }

    /// Set a lower bound directly from a `DeltaRational` (supports strict
    /// bounds carrying an infinitesimal `δ` component), pushing an undo
    /// record onto `self.trail` exactly like [`Self::set_lower`]. Used by
    /// [`Self::propagate_bounds`], whose derived bound values are already
    /// `DeltaRational` (propagation chains through strict inequalities).
    ///
    /// Takes the FULL set of contributing reasons: the first becomes the
    /// bound's primary `reason`, the remainder its `aux_reasons`, so that a
    /// propagated bound records every antecedent for later conflict
    /// explanation (see [`Bound::aux_reasons`]).
    pub(crate) fn set_lower_delta(
        &mut self,
        var: VarId,
        value: DeltaRational,
        reasons: SmallVec<[u32; 4]>,
    ) {
        self.set_lower_value(var, BoundValue::Narrow(value), reasons);
    }

    /// Set a lower bound from an EXACT (`BigRational`) delta-rational:
    /// the value narrows into the fast path when it fits and is stored
    /// exactly (as `BoundValue::Wide`) when it does not – branch bounds
    /// at `2^63`, strict bounds hanging off `i64::MIN`, and exact
    /// propagated bounds all enter through here, so the fixed-width wall
    /// they used to decline against (`FracVar::Underivable`, the
    /// `i64::MIN` corner) is gone from the BOUND channel.
    pub(crate) fn set_lower_value(
        &mut self,
        var: VarId,
        value: BoundValue,
        reasons: SmallVec<[u32; 4]>,
    ) {
        let idx = var as usize;
        // Tripwire (item 76's close-out), env-gated (`NIXIE_BOUND_TRIPWIRE=1`):
        // a WEAKENING write over a live bound silently drops the constraint
        // the old bound carried (the false-`sat` shape the item mapped).  The
        // assert form of this probe found two real sites (the rehome's and
        // `assert_eq`'s weak-side writes - both now guarded structurally)
        // and one BY-DESIGN site (the GCD witness's crossed window - now on
        // a fresh var).  It stays as an eprintln probe rather than a
        // debug_assert because the RAW `set_*` API's contract legitimately
        // includes loosening (pop-free test scaffolding exercises it); the
        // production writers are the guarded ones above.
        if tracing::enabled!(target: "nixie_theories::arith::bounds", tracing::Level::DEBUG)
            && let Some(old) = self.lower.get(idx).and_then(Option::as_ref)
            && value < old.value
        {
            tracing::debug!(
                target: "nixie_theories::arith::bounds",
                "[tripwire weaken-lo v{idx}: {value:?} over live {:?} r={}]",
                old.value,
                old.reason
            );
        }
        let Some((reason, aux_reasons)) = split_reasons(reasons) else {
            return;
        };
        self.ensure_var(idx);
        match &self.lower[idx] {
            None => self.trail.push(BoundUndo::LowerWasNone(var)),
            Some(old) => {
                let old = old.clone();
                self.trail.push(BoundUndo::LowerWasSome(var, old));
            }
        }
        self.lower[idx] = Some(Bound {
            kind: BoundType::Lower,
            value,
            reason,
            aux_reasons,
        });
        self.note_bound_change(idx);
        self.record_crossing(idx);
    }

    /// Set a lower bound EXACTLY (see `set_lower_value`); the value
    /// is narrowed when representable.
    pub fn set_lower_exact(
        &mut self,
        var: VarId,
        value: BigDeltaRational,
        reasons: SmallVec<[u32; 4]>,
    ) {
        self.set_lower_value(var, BoundValue::from_big(value), reasons);
    }

    /// Set an upper bound directly from a `DeltaRational`; see
    /// [`Self::set_lower_delta`].
    pub(crate) fn set_upper_delta(
        &mut self,
        var: VarId,
        value: DeltaRational,
        reasons: SmallVec<[u32; 4]>,
    ) {
        self.set_upper_value(var, BoundValue::Narrow(value), reasons);
    }

    /// Set an upper bound from a [`BoundValue`]; see `set_lower_value`.
    pub(crate) fn set_upper_value(
        &mut self,
        var: VarId,
        value: BoundValue,
        reasons: SmallVec<[u32; 4]>,
    ) {
        let idx = var as usize;
        // Tripwire: see `set_lower_delta` – a strengthening direction for
        // uppers means the NEW value is GREATER (looser) than the live one.
        if tracing::enabled!(target: "nixie_theories::arith::bounds", tracing::Level::DEBUG)
            && let Some(old) = self.upper.get(idx).and_then(Option::as_ref)
            && value > old.value
        {
            tracing::debug!(
                target: "nixie_theories::arith::bounds",
                "[tripwire weaken-hi v{idx}: {value:?} over live {:?} r={}]",
                old.value,
                old.reason
            );
        }
        let Some((reason, aux_reasons)) = split_reasons(reasons) else {
            return;
        };
        self.ensure_var(idx);
        match &self.upper[idx] {
            None => self.trail.push(BoundUndo::UpperWasNone(var)),
            Some(old) => {
                let old = old.clone();
                self.trail.push(BoundUndo::UpperWasSome(var, old));
            }
        }
        self.upper[idx] = Some(Bound {
            kind: BoundType::Upper,
            value,
            reason,
            aux_reasons,
        });
        self.note_bound_change(idx);
        self.record_crossing(idx);
    }

    /// Set an upper bound EXACTLY (see `set_lower_exact`).
    pub fn set_upper_exact(
        &mut self,
        var: VarId,
        value: BigDeltaRational,
        reasons: SmallVec<[u32; 4]>,
    ) {
        self.set_upper_value(var, BoundValue::from_big(value), reasons);
    }

    /// Set a strict lower bound (x > value), represented as x >= value + δ.
    pub fn set_strict_lower(&mut self, var: VarId, value: Rational64, reason: u32) {
        self.set_lower_delta(
            var,
            DeltaRational::new(value, Rational64::one()),
            smallvec::smallvec![reason],
        );
    }

    /// Set an upper bound (x <= value).  Monotone: see [`Self::set_lower`].
    pub fn set_upper(&mut self, var: VarId, value: Rational64, reason: u32) {
        self.set_upper_delta(
            var,
            DeltaRational::from_rational(value),
            smallvec::smallvec![reason],
        );
    }

    /// Set a strict upper bound (x < value), represented as x <= value - δ.
    pub fn set_strict_upper(&mut self, var: VarId, value: Rational64, reason: u32) {
        self.set_upper_delta(
            var,
            DeltaRational::new(value, -Rational64::one()),
            smallvec::smallvec![reason],
        );
    }

    /// O(variables) scan for any crossed bound pair; the pre-pending version
    /// of [`Self::bound_crossing_conflict`], kept for callers that want a
    /// full sweep (debug assertions, scratch scopes with no probe cadence).
    pub fn scan_bound_crossing_conflict(&self) -> Option<Vec<u32>> {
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
                return Some(conflict);
            }
        }
        None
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
    /// Is the non-basic `idx` already parked at one of its CURRENT bounds
    /// (or, wide-pointed, exactly at its wide bound)?
    ///
    /// `true` means [`Self::crash_basis`] must NOT move it: the value is a
    /// legal coordinate the search itself chose (a pivot's leaving snap, a
    /// guarded bound writer, a previous `snap_point_to`), and it stays
    /// trustworthy even while `assignment_current` is down – the flag's
    /// staleness is about BASIC entries (wide pivots defer their rows'
    /// re-derivation); a NON-basic's position is written by its own writers
    /// at the moment it is set.  Re-snapping a positioned non-basic to the
    /// preferred (lower) bound relocates the search point arbitrarily –
    /// in particular it moves a variable a wide repair just parked at its
    /// UPPER bound, un-doing the repair at the next re-derivation: the
    /// period-2 limit cycle of the wide-repair loop (the `simplex-tail-i129`
    /// class, where the feasible corner itself is `x204` at its upper
    /// bound and the re-snap erases it every round).  Z3's
    /// `lp_primal_core_solver` never re-preferences a positioned column.
    pub(crate) fn nonbasic_rests_at_bound(&self, idx: usize) -> bool {
        let var = idx as VarId;
        if let Some(point) = self.wide_points.get(&var) {
            let at_lo = self
                .lower
                .get(idx)
                .and_then(|o| o.as_ref())
                .is_some_and(|b| b.value.cmp_big(point) == core::cmp::Ordering::Equal);
            let at_hi = self
                .upper
                .get(idx)
                .and_then(|o| o.as_ref())
                .is_some_and(|b| b.value.cmp_big(point) == core::cmp::Ordering::Equal);
            return at_lo || at_hi;
        }
        let val = &self.assignment[idx];
        let at_lo = self
            .lower
            .get(idx)
            .and_then(|o| o.as_ref())
            .is_some_and(|b| b.value.cmp_narrow(val) == core::cmp::Ordering::Equal);
        let at_hi = self
            .upper
            .get(idx)
            .and_then(|o| o.as_ref())
            .is_some_and(|b| b.value.cmp_narrow(val) == core::cmp::Ordering::Equal);
        at_lo || at_hi
    }

    /// Classify a bounded wide row's bounds at the current assignment,
    /// exactly: `Some(true)` = VIOLATED (the model-snapshot and
    /// convergence gates decline), `Some(false)` = within bounds,
    /// `None` = undecidable now (stale reference).
    /// Interval refutation of a violated wide row: `basic = Σ cᵢxᵢ + k`
    /// with every `xᵢ` ranging over its (possibly one-sided) bounds. The
    /// achievable value range of the right-hand side is computed EXACTLY
    /// (per delta component; the lexicographic `(real, delta)` order makes
    /// interval endpoint arithmetic valid) and compared against the
    /// basic's bounds. A DISJOINT range means no assignment of the
    /// bounded variables can satisfy the row – a genuine conflict, its
    /// reasons every finite bound that determined the range plus the
    /// basic's own bounds. `None` when the ranges overlap (repairable in
    /// principle – the honest decline applies instead).
    pub(crate) fn wide_row_refuted_by_bounds(
        &self,
        expr: &BigLinExpr,
        idx: usize,
    ) -> Option<Vec<u32>> {
        use num_rational::BigRational as BR;
        // (real, delta) range endpoints; `None` = unbounded on that side.
        #[derive(Clone)]
        struct End(BR, BR);
        let lo_of = |vi: usize| -> Option<End> {
            self.lower
                .get(vi)
                .and_then(|b| b.as_ref())
                .map(|b| End(b.value.real_big(), b.value.delta_big()))
        };
        let hi_of = |vi: usize| -> Option<End> {
            self.upper
                .get(vi)
                .and_then(|b| b.as_ref())
                .map(|b| End(b.value.real_big(), b.value.delta_big()))
        };
        let mut min = End(BR::zero(), BR::zero());
        let mut max = End(BR::zero(), BR::zero());
        // An unbounded side makes THAT side's disjointness test vacuous
        // (−∞ is never above an upper; +∞ never below a lower) – it must
        // NOT bail the whole refutation: the OTHER side can still prove
        // it.  The old early `return None` on any unbounded endpoint
        // discarded valid refutations whenever the row had one free
        // column in the irrelevant direction (measured: `v2 = v1 + c`,
        // `v1 ≥ 0` unbounded above, `v2 ≤ 0` – the min side alone
        // refutes; the unbounded max side hid it and the check declined
        // an LP-infeasible goal to `unknown`).
        let mut min_unbounded = false;
        let mut max_unbounded = false;
        let mut reasons: Vec<u32> = Vec::new();
        let collect = |e: Option<&Bound>, reasons: &mut Vec<u32>| {
            if let Some(b) = e {
                for r in b.all_reasons() {
                    if !reasons.contains(&r) {
                        reasons.push(r);
                    }
                }
            }
        };
        let acc = |cur: &mut End, other: &End, sign: i8| {
            if sign > 0 {
                cur.0 += &other.0;
                cur.1 += &other.1;
            } else {
                cur.0 -= &other.0;
                cur.1 -= &other.1;
            }
        };
        let constant = End(expr.constant.clone(), BR::zero());
        acc(&mut min, &constant, 1);
        acc(&mut max, &constant, 1);
        for (v, c) in &expr.terms {
            let vi = *v as usize;
            collect(self.lower.get(vi).and_then(|b| b.as_ref()), &mut reasons);
            collect(self.upper.get(vi).and_then(|b| b.as_ref()), &mut reasons);
            let cb = End(c.clone(), BR::zero());
            // c > 0: min at lo, max at hi;  c < 0: min at hi, max at lo.
            let (min_src, max_src) = if *c > BR::zero() {
                (lo_of(vi), hi_of(vi))
            } else {
                (hi_of(vi), lo_of(vi))
            };
            // The endpoint choice already folds the signs: for c > 0 the
            // minimum sits at `lo` and the maximum at `hi`; for c < 0 they
            // swap.  The contribution is ALWAYS `+ c·endpoint` – the
            // pre-fix code SUBTRACTED it on the c < 0 arm (`min -= c·hi`),
            // which computes the wrong endpoint value by `2·c·hi` and so a
            // range WIDER than the truth: valid refutations were missed
            // (the row's true minimum already above its window read as
            // overlap), the repair step then found every direction
            // blocked at its bound (NOCOL), and the check declined an
            // LP-infeasible state to `unknown` – the S3 residual's
            // dominant mechanism (45 of the 110 survey members at
            // `bf9f5b71`).  Conservative in the safe direction only (the
            // widened range can only FAIL to refute), so nothing answered
            // wrongly – it only failed to answer.
            match min_src {
                Some(e) => {
                    acc(&mut min, &End(&cb.0 * &e.0, &cb.0 * &e.1), 1);
                }
                None => min_unbounded = true, // range reaches -∞ on this side
            }
            match max_src {
                Some(e) => {
                    acc(&mut max, &End(&cb.0 * &e.0, &cb.0 * &e.1), 1);
                }
                None => max_unbounded = true, // unbounded above
            }
        }
        // The basic's bounds; the violated direction decides disjointness.
        let blo = self.lower.get(idx).and_then(|b| b.as_ref());
        let bhi = self.upper.get(idx).and_then(|b| b.as_ref());
        collect(blo, &mut reasons);
        collect(bhi, &mut reasons);
        // Lexicographic (real, delta) comparison helper.
        let cmp_end = |a: &End, b: &End| -> core::cmp::Ordering {
            match a.0.cmp(&b.0) {
                core::cmp::Ordering::Equal => a.1.cmp(&b.1),
                ord => ord,
            }
        };
        if let Some(hi) = bhi
            && !min_unbounded
            && cmp_end(&min, &End(hi.value.real_big(), hi.value.delta_big()))
                == core::cmp::Ordering::Greater
        {
            // The row cannot go below its minimum, which already exceeds
            // the basic's upper bound.
            return Some(reasons);
        }
        if let Some(lo) = blo
            && !max_unbounded
            && cmp_end(&max, &End(lo.value.real_big(), lo.value.delta_big()))
                == core::cmp::Ordering::Less
        {
            return Some(reasons);
        }
        None // ranges overlap: not refuted by bounds alone
    }

    pub(crate) fn wide_row_violated(&self, expr: &BigLinExpr, idx: usize) -> Option<bool> {
        self.wide_row_violated_bound(expr, idx)
            .map(|viol| viol.is_some())
    }

    /// The violated bound of a wide basic, if any: `None` = the exact
    /// evaluation is undecidable (a stale reference – no verdict may rest
    /// on the row), `Some(None)` = the row is satisfied, `Some(Some(bound))`
    /// = the row violates `bound` (the bound carries its kind AND reasons,
    /// exactly like a narrow violation).
    pub(crate) fn wide_row_violated_bound(
        &self,
        expr: &BigLinExpr,
        idx: usize,
    ) -> Option<Option<Bound>> {
        let (real, delta) = self.eval_big_raw(expr)?;
        let cmp_bound = |b: &BoundValue| -> core::cmp::Ordering {
            // (real + delta·δ) vs bound – δ ordering only breaks real ties.
            match real.cmp(&b.real_big()) {
                core::cmp::Ordering::Equal => delta.cmp(&b.delta_big()),
                ord => ord,
            }
        };
        if let Some(lo) = self.lower.get(idx).and_then(|o| o.as_ref())
            && cmp_bound(&lo.value) == core::cmp::Ordering::Less
        {
            return Some(Some(lo.clone()));
        }
        if let Some(hi) = self.upper.get(idx).and_then(|o| o.as_ref())
            && cmp_bound(&hi.value) == core::cmp::Ordering::Greater
        {
            return Some(Some(hi.clone()));
        }
        Some(None)
    }

    /// Perform bound propagation through the tableau
    ///
    /// For each basic variable x_i = c + sum(a_j * x_j), we can derive bounds:
    /// - If all x_j have bounds, we can compute bounds for x_i
    /// - If x_i has a bound, we may derive bounds for x_j
    pub fn propagate_bounds(&mut self) {
        let _ = self.propagate_bounds_in(&FxHashSet::default());
    }

    /// Propagate implied bounds through the tableau (see the module docs
    /// and the `s6_*` candidate fields).  One slice-6 propagation pass
    /// over the narrow and wide rows (see the `tighten_tableau_bounds`
    /// caller for the fixpoint loop and the soundness gates).  Returns
    /// the number of bounds STORED this pass – the fixpoint signal.
    ///
    /// [`Self::propagate_bounds`] with the caller's INTEGER-variable set –
    /// slice 6: bounds derived through the WIDE store weaken to `ceil`/
    /// `floor` for STORAGE on integer basics only; real basics keep
    /// exact-or-decline. Crossings are tested on the EXACT value and
    /// planted through `pending_crossing` (never on a weakened form).
    pub fn propagate_bounds_in(&mut self, int_vars: &FxHashSet<VarId>) -> usize {
        self.propagated.clear();
        // Candidate set for this pass. The fixpoint caller re-runs a pass
        // while it stores something (up to 16 passes per check), and each
        // pass visited EVERY tableau row – paying, per visit, an
        // `Arc<LinExpr>` clone/drop pair, a derivation-input sum and a
        // stamp-map probe even when the input sum then said "unchanged".
        // What a row's derivations read: its content (`rows_ver`), the
        // crossing epoch (`cross_ver`), the bound versions of its basic and
        // of every row variable, and the integer-variable set size. So a
        // pass can derive something new for a row only if a GLOBAL input
        // changed since the previous pass (every row is a candidate then)
        // or one of those bound versions bumped – and every bump
        // (`note_bound_change`, the pop restore) marks exactly the rows that
        // read it (`s6_mark_rows_of`). Skipping a non-candidate is therefore
        // identical to the historical stamp-unchanged `continue`, and the
        // visit order (`tableau` order) – hence the store sequence – is the
        // historical one.
        let globals = (self.rows_ver, self.cross_ver, int_vars.len());
        let all = self.s6.all || self.s6.last_globals != Some(globals);
        self.s6.all = false;
        self.s6.last_globals = Some(globals);
        if all {
            self.s6.mark.clear();
        }
        // The scan below walks the whole `tableau` to FIND the marked rows,
        // and a pass that finds none stores nothing: with the global inputs
        // unchanged and no row marked since the previous pass consumed the
        // marks, its two candidate lists come out empty, so it is skipped.
        // (The flag is the disjunction of the marks every marking site set
        // since; a row cannot gain or lose tableau membership without a
        // `rows_ver` bump, which makes the next pass `all`.)  The wide-row
        // loop and the pending-crossing handling further down run either
        // way.  Measured on a tableau whose rows' inputs had settled
        // (paired instruction counts, 2026-11-26): the walked pass executed
        // 20 thousand instructions at 1,000 rows and 319 thousand at 16,000;
        // the skipped one executes 166 whatever the size.
        let scan_narrow = all || self.s6.any_marked;
        self.s6.any_marked = false;
        self.s6_count(S6ScanKind::Passes, 1);
        if !scan_narrow {
            debug_assert!(
                !self.s6_any_tableau_row_marked(),
                "a narrow row is marked but the scan flag is clear"
            );
            self.s6_count(S6ScanKind::RowsSkipped, self.tableau.len() as u64);
        } else {
            self.s6_count(S6ScanKind::Scans, 1);
        }
        let ndir2_all = self.knobs.s6_ndir2;
        let pinned_basic = |v: &VarId| -> bool {
            let i = *v as usize;
            match (
                self.lower.get(i).and_then(Option::as_ref),
                self.upper.get(i).and_then(Option::as_ref),
            ) {
                (Some(lo), Some(hi)) => lo.value == hi.value,
                _ => false,
            }
        };
        // Default ON since 2026-09-17, SCOPED to wide-row states (the
        // enablement rule: sound by construction – exact derivations
        // through fully-pinned rows, the corner-audited slice-6 machinery
        // – screened by the wide + mixed differentials at the new default,
        // 0 disagreements, and parity 176/177).  The scoping is the
        // screening result: run unconditionally, the per-final-check
        // derivation cost lands on every instance – an MBQI-heavy
        // `scope_rebase` test went 36 s → cap-timeout with the gate on
        // and no wide row in sight to benefit; scoped to wide states the
        // same test is bit-identical to the gate-off binary.  The gate's
        // wins (mixed-magnitude LRA unsat twin, chain-sat twin, f1) are
        // all wide-row states.  `NIXIE_S6_PINNED=0` disables.
        let pinned_dir2 = !self.wide_rows.is_empty() && self.knobs.s6_pinned;
        // One scan picks both candidate lists (same predicates as the
        // historical `narrow_keys` / `all_keys`), consuming the marks.
        let mut dir2_cands: Vec<VarId> = Vec::new();
        let mut dir1_cands: Vec<VarId> = Vec::new();
        if scan_narrow {
            for (&var, entry) in self.tableau.iter() {
                let marked = self.s6.mark.get(var as usize).is_some_and(|&m| m);
                if !all && !marked {
                    continue;
                }
                if let Some(m) = self.s6.mark.get_mut(var as usize) {
                    *m = false;
                }
                if entry.terms_len() <= 8 && (ndir2_all || (pinned_dir2 && pinned_basic(&var))) {
                    dir2_cands.push(var);
                }
                dir1_cands.push(var);
            }
        }
        // Materialize the candidates' `Int` rows in place first (the
        // historical `row_lin` did this for every visited row), so the
        // derivations below read borrowed canonical views – no `Arc`
        // traffic per visit.
        for &var in &dir1_cands {
            if matches!(self.tableau.get(&var), Some(TableRow::Int(_))) {
                self.row_lin(var);
            }
        }
        // The pass's mutable destinations, taken out so every derivation
        // runs behind `&self` (the row views borrow `tableau`).
        let mut out = Slice6Out {
            propagated: core::mem::take(&mut self.propagated),
            pending: core::mem::take(&mut self.pending_crossing),
        };

        // NARROW direction-2 over the short rows. A candidate IS a row whose
        // derivation inputs changed (the candidate argument above), so the
        // narrow loops derive unconditionally – the historical per-visit
        // input sum and compare are redundant with the marks.
        for &basic_var in &dir2_cands {
            let Some(expr) = self.row_lin_view(basic_var) else {
                continue;
            };
            let big_expr = BigLinExpr {
                terms: expr.terms.iter().map(|(v, c)| (*v, big_r64(c))).collect(),
                constant: big_r64(&expr.constant),
            };
            let targets: Vec<VarId> = big_expr.terms.iter().map(|(v, _)| *v).collect();
            for target in targets {
                if target as usize >= self.assignment.len() {
                    continue;
                }
                for lower in [true, false] {
                    let Some((real, delta, reasons)) =
                        self.derive_var_bound_big_parts(basic_var, &big_expr, target, lower)
                    else {
                        continue;
                    };
                    #[cfg(all(debug_assertions, feature = "std"))]
                    if tracing::enabled!(target: "nixie_theories::arith::slice6", tracing::Level::DEBUG)
                    {
                        self.audit_by_corners(
                            basic_var,
                            &big_expr,
                            Some(target),
                            lower,
                            &real,
                            &delta,
                        );
                    }
                    self.slice6_consider(
                        target,
                        lower,
                        BigDeltaRational { real, delta },
                        reasons,
                        int_vars.contains(&target),
                        &mut out,
                    );
                }
            }
        }

        // NARROW direction-1: every candidate row's basic bound (derived
        // unconditionally – same candidate argument).
        for &basic_var in &dir1_cands {
            let Some(expr) = self.row_lin_view(basic_var) else {
                continue;
            };
            if let Some(bound) = self.derive_basic_bound(basic_var, &expr) {
                out.propagated.push(bound);
            }
        }

        let wide: Vec<(VarId, BigLinExpr)> = self
            .wide_rows
            .iter()
            .map(|(v, e)| (*v, e.clone()))
            .collect();
        for (basic_var, wexpr) in &wide {
            let idx = *basic_var as usize;
            if idx >= self.assignment.len() {
                continue;
            }
            // The historical wide loop computed a derivation stamp here
            // but never compared it (an empty `if`, removed as dead code):
            // wide rows always re-derive, so the stamp sum is gone too.
            for lower in [true, false] {
                let Some((real, delta, reasons)) =
                    self.derive_bound_big_parts(&wexpr.constant, &wexpr.terms, lower)
                else {
                    continue;
                };
                #[cfg(all(debug_assertions, feature = "std"))]
                if tracing::enabled!(target: "nixie_theories::arith::slice6", tracing::Level::DEBUG)
                {
                    self.audit_by_corners(*basic_var, wexpr, None, lower, &real, &delta);
                }
                self.slice6_consider(
                    *basic_var,
                    lower,
                    BigDeltaRational { real, delta },
                    reasons,
                    int_vars.contains(basic_var),
                    &mut out,
                );
            }
            let targets: Vec<VarId> = wexpr.terms.iter().map(|(v, _)| *v).collect();
            for target in targets {
                if target as usize >= self.assignment.len() {
                    continue;
                }
                for lower in [true, false] {
                    let Some((real, delta, reasons)) =
                        self.derive_var_bound_big_parts(*basic_var, wexpr, target, lower)
                    else {
                        continue;
                    };
                    #[cfg(all(debug_assertions, feature = "std"))]
                    if tracing::enabled!(target: "nixie_theories::arith::slice6", tracing::Level::DEBUG)
                    {
                        self.audit_by_corners(
                            *basic_var,
                            wexpr,
                            Some(target),
                            lower,
                            &real,
                            &delta,
                        );
                    }
                    self.slice6_consider(
                        target,
                        lower,
                        BigDeltaRational { real, delta },
                        reasons,
                        int_vars.contains(&target),
                        &mut out,
                    );
                }
            }
        }
        self.propagated = out.propagated;
        self.pending_crossing = out.pending;

        let mut applied = 0usize;
        for prop in self.propagated.clone() {
            let idx = prop.var as usize;
            if idx >= self.lower.len() {
                continue;
            }
            if prop.reasons.is_empty() {
                continue;
            }
            if prop.is_lower {
                let should_update = match &self.lower[idx] {
                    None => true,
                    Some(existing) => {
                        prop.value.cmp_value(&existing.value) == core::cmp::Ordering::Greater
                    }
                };
                if should_update {
                    self.set_lower_value(prop.var, prop.value.clone(), prop.reasons.clone());
                    applied += 1;
                }
            } else {
                let should_update = match &self.upper[idx] {
                    None => true,
                    Some(existing) => {
                        prop.value.cmp_value(&existing.value) == core::cmp::Ordering::Less
                    }
                };
                if should_update {
                    self.set_upper_value(prop.var, prop.value.clone(), prop.reasons.clone());
                    applied += 1;
                }
            }
        }
        applied
    }

    /// The exact integral tightening of a derived bound for an INTEGER
    /// variable (the value `weaken_int_bound` computed, without the
    /// `Rational64`-fit requirement): `ceil` for a lower bound, `floor`
    /// for an upper (an integral real part shifts by the infinitesimal's
    /// sign), `delta = 0`.  CROSSING and tightness tests always run on the
    /// EXACT pre-tightened value; only STORAGE is tightened.
    pub(crate) fn tighten_int_bound_exact(
        real: &num_rational::BigRational,
        delta: &num_rational::BigRational,
        lower: bool,
    ) -> BigDeltaRational {
        let integral = real.fract().is_zero();
        let n: num_bigint::BigInt = if lower {
            let mut c = real.ceil().to_integer();
            if integral && delta > &num_rational::BigRational::zero() {
                c += 1;
            }
            c
        } else {
            let mut f = real.floor().to_integer();
            if integral && delta < &num_rational::BigRational::zero() {
                f -= 1;
            }
            f
        };
        BigDeltaRational::real_only(num_rational::BigRational::from(n))
    }

    /// Exact (`BigRational`) recomputation of one directional implied bound
    /// for `expr`: `lower == true` derives the LOWER sum (positive
    /// coefficients take lower bounds, negative take upper), `false` the
    /// upper.  `None` when the exact final still does not fit
    /// `Rational64` or a term's variable has no bound on the needed side.
    pub(crate) fn derive_bound_exact(&self, expr: &LinExpr, lower: bool) -> Option<DeltaRational> {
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
            let vi = *v as usize;
            let positive = *c > Rational64::zero();
            let want_lower = if lower { positive } else { !positive };
            let bound = if want_lower {
                &self.lower[vi]
            } else {
                &self.upper[vi]
            };
            let Some(b) = bound else { return None };
            let cb = big(c);
            real += b.value.real_big() * &cb;
            delta += b.value.delta_big() * &cb;
        }
        Some(DeltaRational {
            real: narrow(&real)?,
            delta: narrow(&delta)?,
        })
    }

    /// Exact (`BigRational`) interval derivation of one directional bound of
    /// `basic = Σ cⱼxⱼ + k` from the variables' current bounds – the
    /// wide-row propagation core. `lower = true` derives the infimum, `false`
    /// the supremum. Endpoints are chosen by LEX COMPARISON of each pair
    /// (mid-search states can carry genuinely contradictory atom sets whose
    /// bounds are INVERTED – a slot-name choice picks the wrong end).
    /// Branch-local bounds decline the derivation. The result carries every
    /// contributing bound's antecedents.
    pub(crate) fn derive_bound_big_parts(
        &self,
        constant: &num_rational::BigRational,
        terms: &[(VarId, num_rational::BigRational)],
        lower: bool,
    ) -> Option<(
        num_rational::BigRational,
        num_rational::BigRational,
        SmallVec<[u32; 4]>,
    )> {
        let num_vars = self.assignment.len();
        let mut real = constant.clone();
        let mut delta = num_rational::BigRational::zero();
        let mut reasons: SmallVec<[u32; 4]> = SmallVec::new();
        for (var, c) in terms {
            let vi = *var as usize;
            if vi >= num_vars {
                return None;
            }
            let positive = *c > num_rational::BigRational::zero();
            let want_min = if lower { positive } else { !positive };
            let lo = self.lower.get(vi).and_then(Option::as_ref);
            let hi = self.upper.get(vi).and_then(Option::as_ref);
            // A ONE-SIDED pair only serves its own direction: a lone lower
            // is the pair's minimum (fine for an infimum) but says nothing
            // about the supremum (it is +∞) – returning it for a sup
            // request FABRICATES the tightest possible bound (the strict
            // `>` false-`unsat` class: the atom slack's lone strict lower
            // used as a supremum endpoint derived a phony `−3−ε` upper).
            let bound = match (lo, hi) {
                (Some(a), Some(b)) => {
                    // A STRICTLY INVERTED pair (lower > upper) is a crossed
                    // window: the variable's bound set is contradictory
                    // under the current atoms, and the crossing channel
                    // owns that state (`record_crossing` exports the
                    // conflict).  Deriving through an EMPTY interval
                    // fabricates a bound whose endpoint is the pair's
                    // WRONG side (the `want_min == a_first` pick swaps
                    // min/max exactly when the pair is inverted) – a bound
                    // no antecedent implies.  Decline; the vacuous-truth
                    // case loses nothing (the crossing fires on its own).
                    if a.value > b.value {
                        return None;
                    }
                    // Pick by SIDE on every surviving (well-ordered or
                    // EQUAL) pair: `lo` IS the lower bound, `hi` IS the
                    // upper.  On an EQUAL pair - a pin whose sides can
                    // carry DIFFERENT reason sets (the atom's own assert
                    // on one side, a propagated bound on the other) - the
                    // `want_min == a_first` tie-break resolved to the
                    // OPPOSITE side, so a min derivation cited the
                    // UPPER's reasons and a max the LOWER's.  The VALUE
                    // choice is immaterial there; the REASON choice is
                    // load-bearing: a derived bound must cite the side
                    // that justifies it, or a later conflict names an
                    // atom that does not imply the bound it is blamed
                    // for (item 74's singleton-pair false `unsat`:
                    // `hi(v) = 0`, justified only by the upper pin's
                    // atom, was attributed to the lower pin's atom).
                    if want_min { a } else { b }
                }
                (Some(a), None) if want_min => a,
                (None, Some(b)) if !want_min => b,
                _ => return None,
            };
            if bound_is_branch_local(bound) {
                return None;
            }
            real += bound.value.real_big() * c;
            delta += bound.value.delta_big() * c;
            reasons.extend(bound.all_reasons());
        }
        Some((real, delta, reasons))
    }

    /// Direction-2 exact derivation: solve the row `basic = Σ cⱼxⱼ + k` for
    /// ONE non-basic `target` and derive ITS bound from the basic's bound
    /// and the other variables' bounds: `xᵢ = (basic − k − Σ_{j≠i} cⱼxⱼ)/cᵢ`.
    /// Without this, a row whose basic is a slack never constrains the
    /// variables it references (the atom-bound encoding hides pins behind
    /// `s = var` rows). Endpoints by LEX comparison (see
    /// [`Self::derive_bound_big_parts`]).
    pub(crate) fn derive_var_bound_big_parts(
        &self,
        basic: VarId,
        wexpr: &BigLinExpr,
        target: VarId,
        lower: bool,
    ) -> Option<(
        num_rational::BigRational,
        num_rational::BigRational,
        SmallVec<[u32; 4]>,
    )> {
        let num_vars = self.assignment.len();
        let bi = basic as usize;
        if bi >= num_vars {
            return None;
        }
        let coef_i = wexpr
            .terms
            .iter()
            .find(|(v, _)| *v == target)
            .map(|(_, c)| c)?;
        if coef_i.is_zero() {
            return None;
        }
        let positive = *coef_i > num_rational::BigRational::zero();
        let want_inf = lower == positive;
        // The endpoint that MINIMIZES a term `s·x`: the pair's lex-min when
        // `s > 0`, its lex-max when `s < 0` (the opposite for the supremum).
        let endpoint = |s_positive: bool, vi: usize| -> Option<&Bound> {
            let lo = self.lower.get(vi).and_then(Option::as_ref);
            let hi = self.upper.get(vi).and_then(Option::as_ref);
            let want_min = if want_inf { s_positive } else { !s_positive };
            match (lo, hi) {
                (Some(a), Some(b)) => {
                    // Crossed window: decline (see the direction-1
                    // selection for the full argument) – the crossing
                    // channel owns the contradictory state.
                    if a.value > b.value {
                        return None;
                    }
                    // Pick by SIDE on every surviving (well-ordered or
                    // EQUAL) pair: `lo` IS the lower bound, `hi` IS the
                    // upper.  On an EQUAL pair - a pin whose sides can
                    // carry DIFFERENT reason sets (the atom's own assert
                    // on one side, a propagated bound on the other) - the
                    // `want_min == a_first` tie-break resolved to the
                    // OPPOSITE side, so a min derivation cited the
                    // UPPER's reasons and a max the LOWER's.  The VALUE
                    // choice is immaterial there; the REASON choice is
                    // load-bearing: a derived bound must cite the side
                    // that justifies it, or a later conflict names an
                    // atom that does not imply the bound it is blamed
                    // for (item 74's singleton-pair false `unsat`:
                    // `hi(v) = 0`, justified only by the upper pin's
                    // atom, was attributed to the lower pin's atom).
                    Some(if want_min { a } else { b })
                }
                // One-sided pairs serve their own direction only (see the
                // direction-1 `bound` selection): a lone lower is never a
                // supremum endpoint.
                (Some(a), None) if want_min => Some(a),
                (None, Some(b)) if !want_min => Some(b),
                _ => None,
            }
        };
        let mut real = -&wexpr.constant;
        let mut delta = num_rational::BigRational::zero();
        let mut reasons: SmallVec<[u32; 4]> = SmallVec::new();
        let b = endpoint(true, bi)?;
        if bound_is_branch_local(b) {
            return None;
        }
        real += b.value.real_big();
        delta += b.value.delta_big();
        reasons.extend(b.all_reasons());
        for (var, c) in &wexpr.terms {
            if *var == target {
                continue;
            }
            let vi = *var as usize;
            if vi >= num_vars {
                return None;
            }
            let s_positive = *c < num_rational::BigRational::zero(); // term is −c·x
            let b = endpoint(s_positive, vi)?;
            if bound_is_branch_local(b) {
                return None;
            }
            let neg_c = -c;
            real += b.value.real_big() * &neg_c;
            delta += b.value.delta_big() * &neg_c;
            reasons.extend(b.all_reasons());
        }
        real /= coef_i;
        delta /= coef_i;
        Some((real, delta, reasons))
    }

    /// Lexicographic `(real, delta)` comparison of an exact big bound
    /// against a stored [`DeltaRational`] – crossing/tightness tests use
    /// this so a widened representation never erases a unit-interval
    /// crossing.
    pub(crate) fn cmp_bound_big(
        &self,
        real: &num_rational::BigRational,
        delta: &num_rational::BigRational,
        stored: &BoundValue,
    ) -> core::cmp::Ordering {
        use core::cmp::Ordering;
        let r = real.cmp(&stored.real_big());
        if r != Ordering::Equal {
            return r;
        }
        delta.cmp(&stored.delta_big())
    }

    /// Corner-enumeration auditor for one derivation (debug, env-gated by
    /// the caller): a linear function's extrema over a box are at its
    /// corners, so recomputing the directional bound by full corner
    /// enumeration is an INDEPENDENT check of the endpoint arithmetic.
    /// Compares against the corner EXTREMUM of the derived values directly
    /// (min for lower, max for upper – no divisor-sign flip: the corner
    /// values are already the target's achievable values).
    #[cfg(all(debug_assertions, feature = "std"))]
    pub(crate) fn audit_by_corners(
        &self,
        basic: VarId,
        wexpr: &BigLinExpr,
        target: Option<VarId>,
        lower: bool,
        got: &num_rational::BigRational,
        got_delta: &num_rational::BigRational,
    ) {
        use num_rational::BigRational as BR;
        const MAX_CORNER_VARS: usize = 8;
        let num_vars = self.assignment.len();
        let bi = basic as usize;
        if bi >= num_vars {
            return;
        }
        // The operands whose corners matter: the basic's pair and each
        // non-target term's pair; every one must be two-sided.
        let mut others: Vec<(VarId, &Bound, &Bound)> = Vec::new();
        for (v, _) in &wexpr.terms {
            if Some(*v) == target {
                continue;
            }
            let vi = *v as usize;
            if vi >= num_vars {
                return;
            }
            match (
                self.lower.get(vi).and_then(Option::as_ref),
                self.upper.get(vi).and_then(Option::as_ref),
            ) {
                (Some(lo), Some(hi)) => others.push((*v, lo, hi)),
                _ => return,
            }
        }
        let (Some(b_lo), Some(b_hi)) = (
            self.lower.get(bi).and_then(Option::as_ref),
            self.upper.get(bi).and_then(Option::as_ref),
        ) else {
            return;
        };
        if others.len() > MAX_CORNER_VARS {
            return;
        }
        let coef_i = wexpr
            .terms
            .iter()
            .find(|(v, _)| Some(*v) == target)
            .map(|(_, c)| c.clone())
            .unwrap_or_else(BR::one);
        if coef_i.is_zero() {
            return;
        }
        let lex_cmp = |(r1, d1): &(BR, BR), (r2, d2): &(BR, BR)| -> core::cmp::Ordering {
            use core::cmp::Ordering;
            match r1.cmp(r2) {
                Ordering::Equal => d1.cmp(d2),
                o => o,
            }
        };
        let mut extreme: Option<(BR, BR)> = None;
        let mut choose = vec![0u8; others.len()];
        loop {
            for b_bnd in [b_lo, b_hi] {
                let mut r = b_bnd.value.real_big();
                let mut d = b_bnd.value.delta_big();
                if target.is_none() {
                    // Direction 1: the basic's own bound from the terms.
                    r = wexpr.constant.clone();
                    d = BR::zero();
                    for (i, (_, lo, hi)) in others.iter().enumerate() {
                        let x = if choose[i] == 0 { lo } else { hi };
                        let c = wexpr
                            .terms
                            .iter()
                            .find(|(v, _)| v == &others[i].0)
                            .map(|(_, c)| c.clone())
                            .unwrap_or_default();
                        r += x.value.real_big() * &c;
                        d += x.value.delta_big() * &c;
                    }
                } else {
                    // Direction 2: x = (b − k − Σ cⱼxⱼ)/cᵢ.
                    r -= &wexpr.constant;
                    for (i, (_, lo, hi)) in others.iter().enumerate() {
                        let x = if choose[i] == 0 { lo } else { hi };
                        let c = wexpr
                            .terms
                            .iter()
                            .find(|(v, _)| v == &others[i].0)
                            .map(|(_, c)| c.clone())
                            .unwrap_or_default();
                        r -= x.value.real_big() * &c;
                        d -= x.value.delta_big() * &c;
                    }
                    r /= &coef_i;
                    d /= &coef_i;
                }
                let take = match extreme.as_ref() {
                    None => true,
                    Some(w) if lower => {
                        lex_cmp(&(r.clone(), d.clone()), w) == core::cmp::Ordering::Less
                    }
                    Some(w) => lex_cmp(&(r.clone(), d.clone()), w) == core::cmp::Ordering::Greater,
                };
                if take {
                    extreme = Some((r, d));
                }
            }
            let mut i = 0;
            while i < others.len() && choose[i] == 1 {
                choose[i] = 0;
                i += 1;
            }
            if i == others.len() {
                break;
            }
            choose[i] = 1;
        }
        let Some((want_r, want_d)) = extreme else {
            return;
        };
        if got != &want_r || got_delta != &want_d {
            tracing::debug!(
                "S6AUDIT MISMATCH basic={basic} target={target:?} lower={lower}: got=({got:?},{got_delta:?}) corners=({want_r:?},{want_d:?})"
            );
        }
        debug_assert!(
            got == &want_r && got_delta == &want_d,
            "derivation disagrees with corner enumeration"
        );
    }

    /// Checked accumulate `sum += value * coef` for the delta-propagation
    /// sums: `None` on `Rational64` overflow, which declines the derivation
    /// (propagation is an optimization; a wrapped bound would fabricate a
    /// consequence the row does not entail – the same class the
    /// `update_assignment` fix closes on the assignment side).
    pub(crate) fn delta_acc(
        sum: &mut DeltaRational,
        value: &DeltaRational,
        coef: &Rational64,
    ) -> Option<()> {
        let pr = checked_eval_mul(&value.real, coef)?;
        let pd = checked_eval_mul(&value.delta, coef)?;
        sum.real = checked_eval_add(&sum.real, &pr)?;
        sum.delta = checked_eval_add(&sum.delta, &pd)?;
        Some(())
    }

    /// Derive bounds for a basic variable from bounds on non-basic variables
    ///
    /// For basic variable x_i = c + sum(a_j * x_j):
    /// - Lower bound: sum of (a_j * lower(x_j) if a_j > 0, a_j * upper(x_j) if a_j < 0)
    /// - Upper bound: sum of (a_j * upper(x_j) if a_j > 0, a_j * lower(x_j) if a_j < 0)
    pub(crate) fn derive_basic_bound(
        &self,
        basic_var: VarId,
        expr: &LinExpr,
    ) -> Option<PropagatedBound> {
        // Both directional walks share one discipline: checked accumulation,
        // and on overflow ONE exact (`BigRational`) retry of the WHOLE
        // directional sum. After that retry the arithmetic is COMPLETE –
        // the walk keeps iterating only to collect every term's bound
        // REASONS (an incomplete reason set would surface as an unsound
        // conflict explanation one derivation later); adding further
        // per-term contributions on top of the full recomputation would
        // DOUBLE-COUNT the post-overflow terms. That double-count was the
        // wide-chain false `unsat` of 2026-09-15/16: the exact retry
        // returned the correct full sum, the walk then re-added the
        // remaining terms, and the corrupted bound refuted a satisfiable
        // chain (caught by the model audit – every stored bound must hold
        // at a known-feasible point; see the slice-6 study).
        let idx = basic_var as usize;
        let mut lower_sum = DeltaRational::from_rational(expr.constant);
        let mut lower_reasons: SmallVec<[u32; 4]> = SmallVec::new();
        let mut can_derive_lower = true;
        let mut lower_done = false;
        for (var, coef) in &expr.terms {
            let var_idx = *var as usize;
            let bound = if *coef > Rational64::zero() {
                self.lower.get(var_idx).and_then(Option::as_ref)
            } else {
                self.upper.get(var_idx).and_then(Option::as_ref)
            };
            let Some(b) = bound else {
                can_derive_lower = false;
                break;
            };
            // Carry EVERY antecedent of this bound (primary + auxiliary),
            // not just its primary reason: when `b` is itself a propagated
            // bound derived from several reasons, dropping its
            // `aux_reasons` here would yield an incomplete conflict
            // explanation one derivation step later. `split_reasons`
            // deduplicates downstream.
            lower_reasons.extend(b.all_reasons());
            if lower_done {
                continue;
            }
            // A WIDE source bound cannot run the narrow accumulation:
            // straight to the exact retry (which reads bound values
            // exactly) rather than declining the derivation.
            let fell_exact = match b.value.narrow() {
                Some(bn) => Self::delta_acc(&mut lower_sum, &bn, coef).is_none(),
                None => true,
            };
            if fell_exact {
                lower_sum = self.derive_bound_exact(expr, true)?;
                lower_done = true;
            }
        }
        if can_derive_lower {
            let is_tighter = match &self.lower[idx] {
                None => true,
                Some(existing) => {
                    BoundValue::Narrow(lower_sum).cmp_value(&existing.value)
                        == core::cmp::Ordering::Greater
                }
            };
            if is_tighter {
                return Some(PropagatedBound {
                    var: basic_var,
                    is_lower: true,
                    value: BoundValue::Narrow(lower_sum),
                    reasons: lower_reasons,
                });
            }
        }
        let mut upper_sum = DeltaRational::from_rational(expr.constant);
        let mut upper_reasons: SmallVec<[u32; 4]> = SmallVec::new();
        let mut can_derive_upper = true;
        let mut upper_done = false;
        for (var, coef) in &expr.terms {
            let var_idx = *var as usize;
            let bound = if *coef > Rational64::zero() {
                self.upper.get(var_idx).and_then(Option::as_ref)
            } else {
                self.lower.get(var_idx).and_then(Option::as_ref)
            };
            let Some(b) = bound else {
                can_derive_upper = false;
                break;
            };
            upper_reasons.extend(b.all_reasons());
            if upper_done {
                continue;
            }
            let fell_exact = match b.value.narrow() {
                Some(bn) => Self::delta_acc(&mut upper_sum, &bn, coef).is_none(),
                None => true,
            };
            if fell_exact {
                upper_sum = self.derive_bound_exact(expr, false)?;
                upper_done = true;
            }
        }
        if can_derive_upper {
            let is_tighter = match &self.upper[idx] {
                None => true,
                Some(existing) => {
                    BoundValue::Narrow(upper_sum).cmp_value(&existing.value)
                        == core::cmp::Ordering::Less
                }
            };
            if is_tighter {
                return Some(PropagatedBound {
                    var: basic_var,
                    is_lower: false,
                    value: BoundValue::Narrow(upper_sum),
                    reasons: upper_reasons,
                });
            }
        }
        None
    }

    /// Tighten bounds on a variable if possible
    /// Returns true if bounds were tightened
    ///
    /// Like [`Self::propagate_bounds`] (see its doc comment for the full
    /// rationale), this routes writes through the undo trail via
    /// `set_lower_delta`/`set_upper_delta` rather than writing
    /// `self.lower`/`self.upper` directly, and skips applying a derived
    /// bound with no recorded reason rather than fabricating one.
    pub fn tighten_bounds(&mut self, var: VarId) -> bool {
        let idx = var as usize;
        let mut changed = false;
        if let Some(expr) = self.row_lin(var)
            && let Some(prop) = self.derive_basic_bound(var, &expr)
            && !prop.reasons.is_empty()
        {
            if prop.is_lower {
                let should_update = match &self.lower[idx] {
                    None => true,
                    Some(existing) => {
                        prop.value.cmp_value(&existing.value) == core::cmp::Ordering::Greater
                    }
                };
                if should_update {
                    self.set_lower_value(var, prop.value.clone(), prop.reasons.clone());
                    changed = true;
                }
            } else {
                let should_update = match &self.upper[idx] {
                    None => true,
                    Some(existing) => {
                        prop.value.cmp_value(&existing.value) == core::cmp::Ordering::Less
                    }
                };
                if should_update {
                    self.set_upper_value(var, prop.value.clone(), prop.reasons.clone());
                    changed = true;
                }
            }
        }
        changed
    }

    /// Number of allocated variable slots (original + slack).
    #[inline]
    pub(crate) fn assignment_len(&self) -> usize {
        self.assignment.len()
    }

    /// Real-part of the assignment at index `idx`.
    #[inline]
    pub(crate) fn assignment_real_at(&self, idx: usize) -> Rational64 {
        self.assignment[idx].real
    }

    /// Full `DeltaRational` assignment at index `idx`.
    #[inline]
    pub(crate) fn assignment_at(&self, idx: usize) -> Rational64 {
        self.assignment[idx].real
    }

    pub(crate) fn note_bound_change(&mut self, idx: usize) {
        if idx >= self.bound_ver.len() {
            self.bound_ver.resize(idx + 1, 0);
        }
        self.bound_ver[idx] = self.bound_ver[idx].wrapping_add(1);
        self.s6_mark_rows_of(idx as VarId);
        if self.aprop_track {
            self.aprop_mark_rows_of(idx as VarId);
        }
        self.mark_violation_rows_of(idx as VarId);
        self.mark_bound_check(idx as VarId);
        self.on_nonbasic_bound_change(idx);
    }

    /// Start maintaining the touched-row set (idempotent). Rows go stale
    /// only through bound writes from this point on, so enable before the
    /// first assertion of a search.
    pub fn set_aprop_tracking(&mut self, on: bool) {
        self.aprop_track = on;
    }

    /// Real part of the upper bound for variable at `idx`, if any.
    #[inline]
    pub(crate) fn upper_real_at(&self, idx: usize) -> Option<Rational64> {
        self.upper
            .get(idx)
            .and_then(|b| b.as_ref().and_then(|b| b.value.narrow().map(|v| v.real)))
    }

    /// Real part of the lower bound for variable at `idx`, if any.
    #[inline]
    pub(crate) fn lower_real_at(&self, idx: usize) -> Option<Rational64> {
        self.lower
            .get(idx)
            .and_then(|b| b.as_ref().and_then(|b| b.value.narrow().map(|v| v.real)))
    }

    /// Full narrow `DeltaRational` upper bound for variable at `idx`, if
    /// any (a wide bound has no narrow form and reads as absent – the
    /// exact reads are [`Self::point_value_exact`] and the bound's
    /// [`BoundValue`] accessors).
    #[inline]
    pub(crate) fn upper_delta_at(&self, idx: usize) -> Option<DeltaRational> {
        self.upper
            .get(idx)
            .and_then(|b| b.as_ref().and_then(|b| b.value.narrow()))
    }

    /// Full narrow `DeltaRational` lower bound for variable at `idx`, if
    /// any; see [`Self::upper_delta_at`].
    #[inline]
    pub(crate) fn lower_delta_at(&self, idx: usize) -> Option<DeltaRational> {
        self.lower
            .get(idx)
            .and_then(|b| b.as_ref().and_then(|b| b.value.narrow()))
    }

    /// Overwrite the assignment at `idx` with `val`.
    #[inline]
    pub(crate) fn set_assignment_at(&mut self, idx: usize, val: DeltaRational) {
        self.set_assignment(idx, val);
    }
}
