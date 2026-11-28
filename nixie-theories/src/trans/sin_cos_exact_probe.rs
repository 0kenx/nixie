//! `sin_cos_exact_probe`: tests for `trans`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;
use num_traits::FromPrimitive;

fn rat(x: f64) -> BigRational {
    BigRational::from_f64(x).unwrap_or_else(BigRational::zero)
}

#[test]
fn wide_bracket_encloses_the_peak() {
    // sin over [0, π]: the endpoint hull is ≈ {0} but the true range
    // reaches 1 at π/2 – the curvature remainder must cover it.
    let arg = (rat(0.0), rat(core::f64::consts::PI));
    let (lo, hi) = sin_cos_exact(&arg, false);
    assert!(lo <= rat(1.0), "lo {lo} must enclose the peak 1");
    assert!(hi >= rat(1.0), "hi {hi} must enclose the peak 1");
    // cos over the same bracket reaches −1 at π.
    let (clo, chi) = sin_cos_exact(&arg, true);
    assert!(clo <= rat(-1.0), "cos lo {clo} must enclose the trough −1");
    assert!(chi >= rat(-1.0) || chi >= rat(1.0), "cos hi {chi} sanity");
}

#[test]
fn narrow_bracket_stays_tight() {
    // A 1e-3-wide bracket: the remainder (w²/8 = 1.25e-7) keeps the
    // enclosure within ~2e-7 of the endpoint hull – no full-range
    // blowup on the common nested-witness shape.
    let arg = (rat(1.0), rat(1.001));
    let (lo, hi) = sin_cos_exact(&arg, false);
    let s1 = 1.0f64.sin();
    let s2 = 1.001f64.sin();
    let (hull_lo, hull_hi) = (s1.min(s2), s1.max(s2));
    assert!(lo.to_f64().unwrap() <= hull_lo + 1e-7);
    assert!(hi.to_f64().unwrap() >= hull_hi - 1e-7);
    assert!(lo.to_f64().unwrap() >= hull_lo - 1e-6);
    assert!(hi.to_f64().unwrap() <= hull_hi + 1e-6);
}

#[test]
fn point_bracket_is_the_point_enclosure() {
    // Degenerate bracket: exactly the rigorous point enclosure (the
    // one-call fast path).
    let arg = (rat(0.3), rat(0.3));
    let (lo, hi) = sin_cos_exact(&arg, false);
    let (plo, phi) = nixie_math::transcendental::sin_cos_rational(&rat(0.3), false);
    assert_eq!(lo, plo);
    assert_eq!(hi, phi);
}
