//! `ArithSolver`: the value half of the implementation, split out of the parent
//! module so that file holds the struct, the configuration and construction only
//! (issue #64).

use super::*;

impl ArithSolver {
    /// The leaf's value of a REAL term variable the last check snapshotted
    /// (`leaf_reals`): `real + δ·δ₀` with the leaf's own narrow `δ₀`.
    /// `None` for a variable the snapshot does not cover.
    fn leaf_real(&self, var: VarId) -> Option<Rational64> {
        let dr = self.leaf_reals.get(var as usize).copied().flatten()?;
        if dr.delta.is_zero() {
            return Some(dr.real);
        }
        let dd = checked_mul_r64(dr.delta, self.leaf_d0?)?;
        checked_add_r64(dr.real, dd)
    }

    /// A concrete δ₀ the current point tolerates (every live strict bound
    /// satisfied under `real + δ₀·delta`), or `None` – the certificate's
    /// instantiation (see the solver's `certify_delta0`).
    #[must_use]
    pub fn delta_instantiation_exact(&self) -> Option<num_rational::BigRational> {
        self.simplex.delta_instantiation_exact()
    }

    /// The delta-AWARE term read for the model certificate: the leaf
    /// snapshot first (already concrete – `delta = 0`), then the honest
    /// delta read (the same guards as [`Self::value`]), with NO integrality
    /// rounding (the caller instantiates or rounds as its semantics need).
    ///
    /// This is the channel the certificate's strict-comparison class needs:
    /// [`Self::value`] drops the delta part, so a real resting exactly ON a
    /// strict bound (`x > 4` with the point `(4, +1)`) reads as the boundary
    /// `4` and the comparison softens – with the delta in hand the
    /// certificate instantiates a concrete witness (`4 + δ₀`) and decides.
    #[must_use]
    pub fn delta_value_term(&self, term: TermId) -> Option<super::super::delta::DeltaRational> {
        let &var = self.term_to_var.get(&term)?;
        if self.simplex.is_wide_basic(var) && self.simplex.delta_value_exact(var).is_none() {
            return None;
        }
        if let Some(v) = self.lia_model.get(&var) {
            use num_traits::ToPrimitive as _;
            let real = Rational64::new_raw(v.numer().to_i64()?, v.denom().to_i64()?);
            return Some(super::super::delta::DeltaRational::from_rational(real));
        }
        if let Some(v) = self.leaf_real(var) {
            return Some(super::super::delta::DeltaRational::from_rational(v));
        }
        if self.simplex.is_wide_point(var) {
            self.simplex.delta_value_exact(var)
        } else {
            Some(self.simplex.delta_value(var))
        }
    }

    /// Get the current value of a variable.
    ///
    /// For integer arithmetic (LIA), this properly rounds values that have
    /// infinitesimal components from strict inequalities: if the value is
    /// `r + δ` (positive delta), returns `ceil(r)` for integers; if it is
    /// `r - δ` (negative delta), returns `floor(r)`.
    #[must_use]
    pub fn value(&self, term: TermId) -> Option<Rational64> {
        let &var = self.term_to_var.get(&term)?;
        // No fabricated values for wide basics whose exact value does not
        // narrow: the raw `assignment` entry is stale there, and returning
        // it would publish a witness that violates the variable's own
        // defining row (the Sat gates upstream make this unreachable in
        // practice; this read stays honest regardless – `None` is "no
        // value", never a guess).
        if self.simplex.is_wide_basic(var) && self.simplex.delta_value_exact(var).is_none() {
            return None;
        }
        // The leaf SNAPSHOT wins for BOTH sorts (integers rounded, reals
        // δ-instantiated at the leaf – see `snapshot_lia_model`'s real
        // pass): the branch scopes pop after the snapshot, restoring a
        // point that may re-violate strict bounds the leaf satisfied, and
        // the live reads then decline or report the pre-dive point.
        if let Some(v) = self.lia_model.get(&var) {
            use num_traits::ToPrimitive as _;
            return Some(Rational64::new_raw(
                v.numer().to_i64()?,
                v.denom().to_i64()?,
            ));
        }
        // The HONEST narrow read: BOTH wide channels leave the raw entry
        // stale by design – a wide basic's row (the guard above) AND a
        // wide POINT (a non-basic resting at a bound beyond `Rational64`,
        // typically a branch-and-bound bound at 2^63 scale).  Reading the
        // raw entry for a wide point published a fabricated `0` for an
        // integer resting at -9.2e18: the model carried it, the evaluator
        // refuted it (`Genuine`), and the blocking loop degraded a
        // decidable `sat` to `unknown`.  A point whose exact value does
        // not narrow declines to the exact channel (`value_exact`),
        // never a guess.
        let honest = if self.simplex.is_wide_point(var) {
            self.simplex.delta_value_exact(var)
        } else {
            Some(self.simplex.delta_value(var))
        };
        // Per-VARIABLE integrality, not per-mode: in mixed mode a
        // `Real`-sorted term sitting at a strict bound keeps its
        // delta-rational value, while an `Int`-sorted term rounds.
        if self.int_vars.contains(&var) {
            // Prefer the integral assignment found by branch-and-bound when
            // the last check() proved Sat – the raw LP optimum may be
            // fractional for Int variables.  The snapshot is EXACT
            // (`BigRational`, any width): the leaf's integral value
            // survives the branch scopes' pop, which restores the FRACTIONAL
            // pre-dive point the live reads would otherwise report (a
            // beyond-width leaf value used to be left to `value_exact` on
            // the assumption it would still be readable later – the popped
            // state declined it, the model builder defaulted the variable
            // to 0, and the evaluator refuted the candidate: the J5
            // 61-member class).  A value too wide for this channel hands
            // publication to the exact channel, never a guess.
            if let Some(v) = self.lia_model.get(&var) {
                use num_traits::ToPrimitive as _;
                return Some(Rational64::new_raw(
                    v.numer().to_i64()?,
                    v.denom().to_i64()?,
                ));
            }
            // Get the full delta-rational value (the HONEST read – a
            // wide point's raw entry is stale by design; see above)
            let dval = honest?;

            // For integer arithmetic, round based on delta:
            // - Positive delta means we have a strict lower bound (x > r)
            //   so round up to the next integer
            // - Negative delta means we have a strict upper bound (x < r)
            //   so round down to the previous integer
            // - Zero delta means exact value, round to nearest integer
            //
            // CHECKED: the ±1 shift at the walls (`r = i64::MAX` under a
            // positive delta, `i64::MIN` under a negative one) leaves
            // `i64` – the unchecked form wrapped (a fabricated witness at
            // the OPPOSITE end of the range).  `None` hands publication to
            // the exact channel (`value_exact`), which rounds in
            // `BigRational` and publishes the true integer.
            if dval.delta.is_positive() {
                // x > r implies x >= ceil(r) for integers
                // If r is already an integer, we need r + 1
                let real_val = dval.real;
                if real_val.is_integer() {
                    real_val
                        .to_integer()
                        .checked_add(1)
                        .map(Rational64::from_integer)
                } else {
                    Some(Rational64::from_integer(real_val.ceil().to_integer()))
                }
            } else if dval.delta.is_negative() {
                // x < r implies x <= floor(r) for integers
                // If r is already an integer, we need r - 1
                let real_val = dval.real;
                if real_val.is_integer() {
                    real_val
                        .to_integer()
                        .checked_sub(1)
                        .map(Rational64::from_integer)
                } else {
                    Some(Rational64::from_integer(real_val.floor().to_integer()))
                }
            } else {
                // No strict bound, just return the value
                // Round to nearest integer for consistency
                Some(dval.real)
            }
        } else {
            // A real the last check snapshotted: the leaf's narrow point.
            if let Some(v) = self.leaf_real(var) {
                return Some(v);
            }
            // For reals, the raw real part is NOT a model: a variable
            // sitting at a strict bound is stored as `r ± δ`, so returning
            // `r` alone reports a witness that violates the very constraint
            // that created it (e.g. `x > 0` would report `x = 0`).
            // Substitute a concrete positive δ₀ that keeps every bound
            // satisfied (see `Simplex::delta_instantiation`).
            //
            // CHECKED (the wide-LP build): the instantiation sum can leave
            // `i64` width – e.g. a variable resting on the strict bound
            // `-2^63 - δ` instantiates to `-2^63 - δ₀`, beyond `i64::MIN`.
            // The unchecked form PANICKED in debug and WRAPPED in release
            // (a dishonest witness at +2^63 that the model certifier then
            // rejected, degrading the verdict to `unknown`).  `None` hands
            // publication to the exact channel (`value_exact`), which
            // instantiates in `BigRational` and publishes the true value.
            let dval = honest?;
            if dval.delta.is_zero() {
                Some(dval.real)
            } else {
                let d0 = self.simplex.delta_instantiation()?;
                let dd = checked_mul_r64(dval.delta, d0)?;
                checked_add_r64(dval.real, dd)
            }
        }
    }

    /// The EXACT (`BigRational`) value of a term's variable – the
    /// publication channel for wide values.
    ///
    /// A wide basic whose exact value does not fit `Rational64` (and
    /// therefore `value`'s honest `None`) still has it exactly, from the
    /// wide store's own re-derivation.  Int-sorted terms publish only
    /// INTEGRAL exact values (a fractional one means the branch-and-bound
    /// has not resolved them – publishing would fabricate integrality).
    pub fn value_exact(&self, term: TermId) -> Option<num_rational::BigRational> {
        let &var = self.term_to_var.get(&term)?;
        // The branch-and-bound snapshot wins for integer variables: it is
        // the INTEGRAL leaf value, exact at any width, and it survives the
        // branch scopes' pop (the live exact read below would see the
        // fractional pre-dive point – see `value`'s snapshot note).
        if let Some(v) = self.lia_model.get(&var) {
            return Some(v.clone());
        }
        if let Some(v) = self.leaf_real(var) {
            return Some(super::lia::big_from_narrow(&v));
        }
        // The exact read covers BOTH wide channels: a wide basic's defining
        // row and a wide point value (a non-basic snapped to a wide
        // bound).  The δ-instantiation for a value carrying an
        // infinitesimal substitutes the EXACT `δ₀`
        // (`delta_instantiation_exact` – the narrow one declines on wide
        // states), so a published witness satisfies its strict bounds at
        // any width.
        let exact = self.simplex.point_value_exact(var)?;
        if self.int_vars.contains(&var) {
            // Integer rounding over the exact parts (the `value` rounding
            // applied in `BigRational` – the ±1 shift at the walls is
            // representable here), and only INTEGRAL results publish (a
            // fractional exact means branch-and-bound has not resolved
            // the variable – publishing would fabricate integrality).
            let rounded = if exact.delta.is_positive() {
                if exact.real.fract().is_zero() {
                    exact.real.clone()
                        + num_rational::BigRational::from(num_bigint::BigInt::from(1))
                } else {
                    exact.real.ceil()
                }
            } else if exact.delta.is_negative() {
                if exact.real.fract().is_zero() {
                    exact.real.clone()
                        - num_rational::BigRational::from(num_bigint::BigInt::from(1))
                } else {
                    exact.real.floor()
                }
            } else {
                exact.real.clone()
            };
            if rounded.fract().is_zero() {
                Some(rounded)
            } else {
                None
            }
        } else {
            if exact.delta.is_zero() {
                return Some(exact.real);
            }
            let d0 = self.simplex.delta_instantiation_exact()?;
            Some(exact.real + exact.delta * d0)
        }
    }
}
