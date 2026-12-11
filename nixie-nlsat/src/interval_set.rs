//! Interval sets for NLSAT.
//!
//! This module provides interval set representation for tracking feasible
//! regions in the NLSAT solver. An interval set is a union of disjoint
//! intervals, used to represent the possible values for a variable.
//!
//! Reference: Z3's `nlsat/nlsat_interval_set.cpp`

use nixie_math::interval::{Bound, Interval};
use num_rational::BigRational;
use num_traits::{One, Zero};
use std::fmt;

/// Kind of polynomial constraint.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
#[cfg(test)]
pub(crate) enum ConstraintKind {
    /// Equality: p = 0
    Eq,
    /// Less than: p < 0
    Lt,
    /// Greater than: p > 0
    Gt,
    /// Less or equal: p <= 0
    Le,
    /// Greater or equal: p >= 0
    Ge,
    /// Not equal: p != 0
    Ne,
}

/// An interval set is a union of disjoint intervals.
#[derive(Clone, Debug)]
pub struct IntervalSet {
    /// Disjoint intervals in sorted order (by lower bound).
    intervals: Vec<Interval>,
}

impl IntervalSet {
    /// Create an empty interval set.
    #[inline]
    pub fn empty() -> Self {
        Self {
            intervals: Vec::new(),
        }
    }

    /// Create the full interval set (-∞, +∞).
    pub fn reals() -> Self {
        Self {
            intervals: vec![Interval::reals()],
        }
    }

    /// Create a singleton interval set containing just one point.
    pub fn point(a: BigRational) -> Self {
        Self {
            intervals: vec![Interval::point(a)],
        }
    }

    /// Alias for `point()`.
    #[inline]
    pub(crate) fn from_point(a: BigRational) -> Self {
        Self::point(a)
    }

    /// Create interval set for x < a: (-∞, a).
    pub fn lt(a: BigRational) -> Self {
        Self {
            intervals: vec![Interval::less_than(a)],
        }
    }

    /// Create interval set for x <= a: (-∞, a].
    pub fn le(a: BigRational) -> Self {
        Self {
            intervals: vec![Interval::at_most(a)],
        }
    }

    /// Create interval set for x > a: (a, +∞).
    pub fn gt(a: BigRational) -> Self {
        Self {
            intervals: vec![Interval::greater_than(a)],
        }
    }

    /// Create interval set for x >= a: [a, +∞).
    pub fn ge(a: BigRational) -> Self {
        Self {
            intervals: vec![Interval::at_least(a)],
        }
    }

    /// Create from a single interval.
    pub fn from_interval(interval: Interval) -> Self {
        if interval.is_empty() {
            Self::empty()
        } else {
            Self {
                intervals: vec![interval],
            }
        }
    }

    /// Create from multiple intervals (normalizes them).
    pub(crate) fn from_intervals(intervals: impl IntoIterator<Item = Interval>) -> Self {
        let mut set = Self::empty();
        for interval in intervals {
            set = set.union(&Self::from_interval(interval));
        }
        set
    }

    /// Check if the set is empty.
    #[inline]
    pub fn is_empty(&self) -> bool {
        self.intervals.is_empty()
    }

    /// Check if the set is the full real line.
    pub(crate) fn is_reals(&self) -> bool {
        self.intervals.len() == 1
            && self.intervals[0].lo.is_neg_inf()
            && self.intervals[0].hi.is_pos_inf()
    }

    /// Check if the set contains a single point.
    pub fn is_singleton(&self) -> bool {
        self.intervals.len() == 1 && self.intervals[0].is_point()
    }

    /// Get the number of intervals.
    #[inline]
    #[cfg(test)]
    pub(crate) fn num_intervals(&self) -> usize {
        self.intervals.len()
    }

    /// Get the intervals.
    #[inline]
    pub fn intervals(&self) -> &[Interval] {
        &self.intervals
    }

    /// Check if the set contains a value.
    pub fn contains(&self, x: &BigRational) -> bool {
        self.intervals.iter().any(|i| i.contains(x))
    }

    /// Check if the set contains zero.
    pub fn contains_zero(&self) -> bool {
        self.contains(&BigRational::zero())
    }

    /// Get the lower bound of the set.
    pub fn lower_bound(&self) -> Option<&Bound> {
        self.intervals.first().map(|i| &i.lo)
    }

    /// Get the upper bound of the set.
    pub fn upper_bound(&self) -> Option<&Bound> {
        self.intervals.last().map(|i| &i.hi)
    }

    /// Compute the union of two interval sets.
    pub fn union(&self, other: &IntervalSet) -> IntervalSet {
        if self.is_empty() {
            return other.clone();
        }
        if other.is_empty() {
            return self.clone();
        }

        // Merge the two sorted lists
        let mut result = Vec::with_capacity(self.intervals.len() + other.intervals.len());
        let mut i = 0;
        let mut j = 0;

        while i < self.intervals.len() && j < other.intervals.len() {
            if self.intervals[i].lo <= other.intervals[j].lo {
                result.push(self.intervals[i].clone());
                i += 1;
            } else {
                result.push(other.intervals[j].clone());
                j += 1;
            }
        }
        result.extend_from_slice(&self.intervals[i..]);
        result.extend_from_slice(&other.intervals[j..]);

        // Merge overlapping intervals
        let merged = merge_intervals(result);
        IntervalSet { intervals: merged }
    }

    /// Compute the intersection of two interval sets.
    pub fn intersect(&self, other: &IntervalSet) -> IntervalSet {
        if self.is_empty() || other.is_empty() {
            return IntervalSet::empty();
        }

        let mut result = Vec::new();
        let mut i = 0;
        let mut j = 0;

        while i < self.intervals.len() && j < other.intervals.len() {
            let intersection = self.intervals[i].intersect(&other.intervals[j]);
            if !intersection.is_empty() {
                result.push(intersection);
            }

            // Advance the iterator with the smaller upper bound
            if self.intervals[i].hi <= other.intervals[j].hi {
                i += 1;
            } else {
                j += 1;
            }
        }

        IntervalSet { intervals: result }
    }

    /// Compute the complement of the interval set.
    pub fn complement(&self) -> IntervalSet {
        if self.is_empty() {
            return IntervalSet::reals();
        }

        let mut result = Vec::new();
        let mut prev_hi = Bound::NegInf;
        let mut prev_hi_open = true;

        for interval in &self.intervals {
            // Add gap before this interval
            let gap_hi = interval.lo.clone();
            let gap_hi_open = !interval.lo_open;

            // Create gap from previous interval's end to this interval's start
            let gap = Interval {
                lo: prev_hi.clone(),
                hi: gap_hi,
                lo_open: !prev_hi_open,
                hi_open: gap_hi_open,
            };
            if !gap.is_empty() {
                result.push(gap);
            }

            prev_hi = interval.hi.clone();
            prev_hi_open = interval.hi_open;
        }

        // Add final gap to +∞
        if prev_hi < Bound::PosInf {
            result.push(Interval {
                lo: prev_hi,
                hi: Bound::PosInf,
                lo_open: !prev_hi_open,
                hi_open: true,
            });
        }

        IntervalSet { intervals: result }
    }

    /// Compute the difference: self - other.
    pub fn difference(&self, other: &IntervalSet) -> IntervalSet {
        self.intersect(&other.complement())
    }

    /// Get a sample point from the interval set (if non-empty).
    pub fn sample(&self) -> Option<BigRational> {
        self.sample_excluding(&[])
    }

    /// Sample a point from this set that is not in `tried`.
    ///
    /// Prefer small integers (critical for NIA branch-and-bound and for
    /// multivariate product equalities like `x*y = 12`, where the greedy
    /// default of `0` makes every subsequent cell empty). Bounded components
    /// are enumerated exhaustively up to a cap; unbounded ones try a growing
    /// ring of integer magnitudes, then fall back to midpoints.
    pub(crate) fn sample_excluding(&self, tried: &[BigRational]) -> Option<BigRational> {
        if self.is_empty() {
            return None;
        }

        let is_fresh = |v: &BigRational| !tried.iter().any(|t| t == v);

        // 1. Integers inside finite (bounded) components – complete for NIA boxes.
        const MAX_INT_ENUM: i64 = 512;
        for interval in &self.intervals {
            if let (Bound::Finite(lo), Bound::Finite(hi)) = (&interval.lo, &interval.hi) {
                let mut k = lo.ceil();
                let end = hi.floor();
                let mut steps = 0i64;
                while k <= end && steps < MAX_INT_ENUM {
                    if interval.contains(&k) && is_fresh(&k) {
                        return Some(k);
                    }
                    k += BigRational::one();
                    steps += 1;
                }
            }
        }

        // 2. Small integers in any component (covers rays and the full line).
        //    Prefer nonzero early: zero degenerates product constraints.
        if self.contains_zero() && is_fresh(&BigRational::zero()) && tried.is_empty() {
            // Only take 0 on the first attempt for a cell; after a failure the
            // caller will come back with tried=[0] and skip this arm.
        }
        for mag in 0i64..64 {
            for &sgn in &[1i64, -1i64] {
                if mag == 0 && sgn < 0 {
                    continue;
                }
                let v = BigRational::from_integer((sgn * mag).into());
                if self.contains(&v) && is_fresh(&v) {
                    // Defer 0 until after ±1..±3 when the set is the whole line
                    // or a large ray, so product cells get a non-degenerate start.
                    if v.is_zero() && tried.is_empty() && self.has_unbounded_component() {
                        continue;
                    }
                    return Some(v);
                }
            }
        }
        // 0 was deferred above for unbounded sets.
        if self.contains_zero() && is_fresh(&BigRational::zero()) {
            return Some(BigRational::zero());
        }

        // 3. Midpoints of finite components.
        for interval in &self.intervals {
            if let Some(mid) = interval.midpoint() {
                let floor = mid.floor();
                let ceil = mid.ceil();
                if interval.contains(&floor) && is_fresh(&floor) {
                    return Some(floor);
                }
                if interval.contains(&ceil) && is_fresh(&ceil) {
                    return Some(ceil);
                }
                if is_fresh(&mid) {
                    return Some(mid);
                }
            }
        }

        // 4. Unbounded endpoints: step off the finite side.
        for interval in &self.intervals {
            if interval.lo.is_neg_inf()
                && let Bound::Finite(hi) = &interval.hi
            {
                let val = hi.floor() - BigRational::one();
                if interval.contains(&val) && is_fresh(&val) {
                    return Some(val);
                }
            }
            if interval.hi.is_pos_inf()
                && let Bound::Finite(lo) = &interval.lo
            {
                let val = lo.ceil() + BigRational::one();
                if interval.contains(&val) && is_fresh(&val) {
                    return Some(val);
                }
            }
        }

        None
    }

    fn has_unbounded_component(&self) -> bool {
        self.intervals
            .iter()
            .any(|i| i.lo.is_neg_inf() || i.hi.is_pos_inf())
    }

    /// If this set is exactly one closed singleton `{v}`, return `v`.
    pub(crate) fn as_singleton(&self) -> Option<BigRational> {
        if self.intervals.len() != 1 {
            return None;
        }
        let i = &self.intervals[0];
        match (&i.lo, &i.hi) {
            (Bound::Finite(lo), Bound::Finite(hi)) if lo == hi && !i.lo_open && !i.hi_open => {
                Some(lo.clone())
            }
            _ => None,
        }
    }

    /// Get all finite endpoints in the interval set.
    pub fn endpoints(&self) -> Vec<BigRational> {
        let mut result = Vec::new();
        for interval in &self.intervals {
            if let Bound::Finite(lo) = &interval.lo {
                result.push(lo.clone());
            }
            if let Bound::Finite(hi) = &interval.hi
                && Some(hi) != interval.lo.as_finite()
            {
                result.push(hi.clone());
            }
        }
        result.sort();
        result.dedup();
        result
    }

    /// Intersect with the roots of a polynomial.
    ///
    /// Returns an interval set containing only the points in this set that are roots
    /// of the given polynomial. This is useful for constraint solving.
    #[cfg(test)]
    pub(crate) fn intersect_with_roots(&self, roots: &[BigRational]) -> IntervalSet {
        if self.is_empty() || roots.is_empty() {
            return IntervalSet::empty();
        }

        let mut result_intervals = Vec::new();

        for root in roots {
            if self.contains(root) {
                result_intervals.push(Interval::point(root.clone()));
            }
        }

        IntervalSet {
            intervals: result_intervals,
        }
    }

    /// Filter this interval set by a predicate on polynomial signs.
    ///
    /// Given the roots of a polynomial and the signs between roots,
    /// returns the subset of this interval set where the polynomial has the given sign.
    #[cfg(test)]
    pub(crate) fn filter_by_sign(
        &self,
        roots: &[BigRational],
        signs_between: &[i8],
        target_sign: i8,
    ) -> IntervalSet {
        // Create the sign-based interval set
        let sign_set = IntervalSet::sign_set(roots, signs_between, target_sign);

        // Intersect with our current set
        self.intersect(&sign_set)
    }

    /// Compute the interval set where a polynomial constraint is satisfied.
    ///
    /// Given:
    /// - roots: The roots of the polynomial
    /// - signs: The signs of the polynomial in intervals between roots
    /// - constraint: The kind of constraint (Eq, Lt, Gt)
    ///
    /// Returns the interval set satisfying the constraint.
    #[cfg(test)]
    pub(crate) fn from_constraint(
        roots: &[BigRational],
        signs_between: &[i8],
        constraint_kind: ConstraintKind,
    ) -> IntervalSet {
        match constraint_kind {
            ConstraintKind::Eq => {
                // p = 0: just the roots
                IntervalSet::sign_set(roots, signs_between, 0)
            }
            ConstraintKind::Lt => {
                // p < 0: negative regions
                IntervalSet::sign_set(roots, signs_between, -1)
            }
            ConstraintKind::Gt => {
                // p > 0: positive regions
                IntervalSet::sign_set(roots, signs_between, 1)
            }
            ConstraintKind::Le => {
                // p <= 0: negative regions + roots
                let neg = IntervalSet::sign_set(roots, signs_between, -1);
                let zero = IntervalSet::sign_set(roots, signs_between, 0);
                neg.union(&zero)
            }
            ConstraintKind::Ge => {
                // p >= 0: positive regions + roots
                let pos = IntervalSet::sign_set(roots, signs_between, 1);
                let zero = IntervalSet::sign_set(roots, signs_between, 0);
                pos.union(&zero)
            }
            ConstraintKind::Ne => {
                // p != 0: complement of roots
                let zero = IntervalSet::sign_set(roots, signs_between, 0);
                zero.complement()
            }
        }
    }

    /// Create the interval set where a polynomial has a given sign.
    /// sign: 1 for positive, -1 for negative, 0 for zero
    pub(crate) fn sign_set(
        roots: &[BigRational],
        signs_between: &[i8],
        target_sign: i8,
    ) -> IntervalSet {
        if roots.is_empty() {
            // No roots, constant sign
            if signs_between.len() == 1 && signs_between[0] == target_sign {
                return IntervalSet::reals();
            }
            return IntervalSet::empty();
        }

        let mut intervals = Vec::new();
        let n = roots.len();

        // Check region before first root
        if !signs_between.is_empty() && signs_between[0] == target_sign {
            intervals.push(Interval::less_than(roots[0].clone()));
        }

        // Check each root
        for (i, root) in roots.iter().enumerate() {
            if target_sign == 0 {
                intervals.push(Interval::point(root.clone()));
            }

            // Check region after this root
            if i + 1 < signs_between.len() && signs_between[i + 1] == target_sign {
                if i + 1 < n {
                    intervals.push(Interval::open(root.clone(), roots[i + 1].clone()));
                } else {
                    intervals.push(Interval::greater_than(root.clone()));
                }
            }
        }

        IntervalSet::from_intervals(intervals)
    }

    /// Restrict to integers (for integer arithmetic).
    /// Returns the interval set of integers within this set.
    ///
    /// For a closed lower bound `lo`, the smallest admissible integer is
    /// `ceil(lo)`. For an *open* lower bound, `ceil(lo)` is wrong whenever
    /// `lo` is itself an integer (it would return `lo`, which the open
    /// bound excludes), so the smallest admissible integer is instead
    /// `floor(lo) + 1` (equivalent to `ceil(lo)` when `lo` is non-integer,
    /// and always `> lo`). The mirror argument applies to the upper bound:
    /// closed uses `floor(hi)`, open uses `ceil(hi) - 1`.
    #[cfg(test)]
    pub(crate) fn restrict_to_integers(&self) -> IntervalSet {
        let mut result = Vec::new();

        let lo_bound_int = |lo: &BigRational, lo_open: bool| -> BigRational {
            if lo_open {
                lo.floor() + BigRational::one()
            } else {
                lo.ceil()
            }
        };
        let hi_bound_int = |hi: &BigRational, hi_open: bool| -> BigRational {
            if hi_open {
                hi.ceil() - BigRational::one()
            } else {
                hi.floor()
            }
        };

        for interval in &self.intervals {
            match (&interval.lo, &interval.hi) {
                (Bound::Finite(lo), Bound::Finite(hi)) => {
                    let lo_int = lo_bound_int(lo, interval.lo_open);
                    let hi_int = hi_bound_int(hi, interval.hi_open);

                    if lo_int <= hi_int {
                        result.push(Interval::closed(lo_int, hi_int));
                    }
                }
                (Bound::NegInf, Bound::Finite(hi)) => {
                    let hi_int = hi_bound_int(hi, interval.hi_open);
                    result.push(Interval::at_most(hi_int));
                }
                (Bound::Finite(lo), Bound::PosInf) => {
                    let lo_int = lo_bound_int(lo, interval.lo_open);
                    result.push(Interval::at_least(lo_int));
                }
                (Bound::NegInf, Bound::PosInf) => {
                    return IntervalSet::reals();
                }
                _ => {}
            }
        }

        IntervalSet { intervals: result }
    }
}

/// Merge overlapping or adjacent intervals.
fn merge_intervals(mut intervals: Vec<Interval>) -> Vec<Interval> {
    if intervals.is_empty() {
        return intervals;
    }

    // Sort by lower bound
    intervals.sort_by(|a, b| a.lo.cmp(&b.lo));

    let mut result = Vec::with_capacity(intervals.len());
    let mut current = intervals[0].clone();

    for interval in intervals.into_iter().skip(1) {
        // Check if intervals overlap or are adjacent
        if let Some(merged) = current.union(&interval) {
            current = merged;
        } else {
            result.push(current);
            current = interval;
        }
    }
    result.push(current);

    result
}

impl Default for IntervalSet {
    fn default() -> Self {
        Self::reals()
    }
}

impl fmt::Display for IntervalSet {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        if self.is_empty() {
            write!(f, "∅")
        } else {
            for (i, interval) in self.intervals.iter().enumerate() {
                if i > 0 {
                    write!(f, " ∪ ")?;
                }
                write!(f, "{}", interval)?;
            }
            Ok(())
        }
    }
}

#[cfg(test)]
mod tests;
