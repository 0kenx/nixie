//! Rounding of 64-bit rationals that cannot overflow.
//!
//! `num_rational::Rational64`'s own `floor` and `ceil` add or subtract the
//! denominator before they divide, and a numerator within a few units of
//! `i64::MIN` or `i64::MAX` takes that intermediate out of range:
//! `Rational64::new(-9_223_372_036_854_775_807, 3).floor()` panics where
//! `overflow_checks` are on (ADR 0032: every build of this tree) and is a
//! different number where they are not (rust-num/num-rational#143, open).
//! `v - v.floor()` overflows the same way, one step later.  The library
//! solvers reached both from two-atom QF_LIA goals with a 19-digit bound,
//! and the relaxation engine from a nonlinear leaf whose search grew its
//! own values to the limit.
//!
//! These do the same rounding through Euclidean division, every intermediate
//! of which stays inside the range for every value the type can hold, and
//! [`frac`] is the remainder itself.  `round` keeps the dependency's rule,
//! half away from zero, which it reaches without the overflowing addition.

use num_rational::Rational64;

/// ⌊`v`⌋.
#[must_use]
pub fn floor(v: Rational64) -> Rational64 {
    Rational64::from_integer(floor_i64(v))
}

/// ⌈`v`⌉.
#[must_use]
pub fn ceil(v: Rational64) -> Rational64 {
    Rational64::from_integer(ceil_i64(v))
}

/// `v` rounded to the nearest integer, half away from zero (`Rational64`'s
/// own rule, so a caller that moves onto this one changes nothing but the
/// overflow).
#[must_use]
pub fn round(v: Rational64) -> Rational64 {
    Rational64::from_integer(round_i64(v))
}

/// `v - ⌊v⌋`, in `[0, 1)`.
#[must_use]
pub fn frac(v: Rational64) -> Rational64 {
    let (a, b) = parts(v);
    // `b` is positive and the remainder is below it: both narrow as they are.
    Rational64::new(a.rem_euclid(b) as i64, b as i64)
}

/// ⌊`v`⌋ as an integer.
#[must_use]
pub fn floor_i64(v: Rational64) -> i64 {
    let (a, b) = parts(v);
    narrow(a.div_euclid(b))
}

/// ⌈`v`⌉ as an integer.
#[must_use]
pub fn ceil_i64(v: Rational64) -> i64 {
    let (a, b) = parts(v);
    narrow(a.div_euclid(b) + i128::from(a.rem_euclid(b) != 0))
}

/// `v` rounded to the nearest integer, half away from zero, as an integer.
#[must_use]
pub fn round_i64(v: Rational64) -> i64 {
    let (a, b) = parts(v);
    // For `a >= 0`, ⌊(2a + b) / 2b⌋ is `a/b + 1/2` rounded down; the
    // negative case is its mirror.
    narrow(if a >= 0 {
        (2 * a + b).div_euclid(2 * b)
    } else {
        -(2 * -a + b).div_euclid(2 * b)
    })
}

/// The numerator over a positive denominator, widened: a negative
/// denominator (which only `new_raw` can make, and no caller here does) is
/// normalized without the negation of `i64::MIN` overflowing.
fn parts(v: Rational64) -> (i128, i128) {
    let a = i128::from(*v.numer());
    let b = i128::from(*v.denom());
    if b < 0 { (-a, -b) } else { (a, b) }
}

/// Every quotient narrows for every value the safe constructors make.  The
/// one that does not is `new_raw(i64::MIN, -1)`, a value of magnitude 2^63
/// with no integer part in range; it clamps rather than wraps.
fn narrow(q: i128) -> i64 {
    i64::try_from(q).unwrap_or(if q < 0 { i64::MIN } else { i64::MAX })
}

#[cfg(test)]
mod tests;
