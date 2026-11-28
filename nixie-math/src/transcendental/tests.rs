//! `tests`: tests for `transcendental`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;

/// Compare against host libm with a generous but non-trivial margin:
/// the enclosure must contain the libm value (libm is ~1ulp accurate)
/// and must be tight to ~1e-12 relative.
fn check_encloses(f: fn(f64) -> (f64, f64), reference: f64, x: f64, tol: f64) {
    let (lo, hi) = f(x);
    assert!(lo <= reference + tol, "lo {lo} > ref+tol for x={x}");
    assert!(hi >= reference - tol, "hi {hi} < ref-tol for x={x}");
    assert!(
        hi - lo < fmax(tol * 4.0, 1e-13),
        "bracket too wide for x={x}"
    );
}

#[test]
#[allow(
    clippy::approx_constant,
    reason = "e as a test input, not a definition"
)]
fn exp_enclosures() {
    for x in [
        -20.0f64,
        -7.3,
        -2.5,
        -1.0,
        -0.5,
        -0.01,
        0.0,
        0.01,
        0.5,
        1.0,
        2.7182818284,
        5.5,
        30.0,
        100.0,
        700.0,
    ] {
        check_encloses(
            exp_point_cached,
            x.exp(),
            x,
            1e-12 * x.exp().abs().max(1e-300),
        );
    }
    // Saturation.
    assert_eq!(exp_point(800.0).1, f64::INFINITY);
    assert!(exp_point(-800.0).1 < 1e-300);
}

#[test]
#[allow(
    clippy::approx_constant,
    reason = "e as a test input, not a definition"
)]
fn log_enclosures() {
    for x in [
        1e-300f64,
        1e-10,
        0.001,
        0.5,
        0.9999999,
        1.0,
        1.0000001,
        2.0,
        2.718281828459045,
        10.0,
        1e10,
        1e300,
    ] {
        let r = x.ln();
        check_encloses(log_point_cached, r, x, 1e-12 * r.abs().max(1.0));
    }
}

#[test]
#[allow(
    clippy::approx_constant,
    reason = "π as a test input, not a definition"
)]
fn sin_cos_enclosures() {
    for x in [
        -100.0f64, -10.0, -3.14159, -1.5, -0.5, -1e-8, 0.0, 1e-8, 0.3, 1.0, 1.5, 3.14159, 4.0,
        10.0, 100.0, 1e6, 1e10,
    ] {
        check_encloses(sin_point_cached, x.sin(), x, 1e-11);
        check_encloses(cos_point_cached, x.cos(), x, 1e-11);
    }
}

#[test]
fn atan_enclosures() {
    for x in [
        -1e10f64, -100.0, -3.0, -1.5, -1.0, -0.5, -1e-8, 0.0, 1e-8, 0.5, 1.0, 1.5, 3.0, 100.0, 1e10,
    ] {
        check_encloses(atan_point_cached, x.atan(), x, 1e-11);
    }
}

#[test]
fn sin_interval_monotone_and_full() {
    // sin on [0, π/2] is exactly 0..1 (endpoints).
    let s = DI { lo: 0.0, hi: 0.7 }.sin();
    assert!(s.lo <= 0.644217687237691 && s.hi >= 0.644217687237691);
    // An interval containing π/2 reaches 1.
    let s = DI { lo: 1.0, hi: 2.0 }.sin();
    assert!(s.hi >= 1.0 && s.lo <= 0.8414709848078965);
    // Wide interval → full range.
    let s = DI {
        lo: -10.0,
        hi: 10.0,
    }
    .sin();
    assert_eq!((s.lo, s.hi), (-1.0, 1.0));
}

#[test]
fn sqrt_interval() {
    let s = DI { lo: 2.0, hi: 9.0 }.sqrt();
    assert!(s.lo <= 2.0_f64.sqrt() && s.hi >= 3.0);
    // Totalization: negative box → point 0.
    let s = DI { lo: -5.0, hi: -1.0 }.sqrt();
    assert_eq!((s.lo, s.hi), (0.0, 0.0));
    // Straddling: sqrt([-4, 9]) = [0, 3].
    let s = DI { lo: -4.0, hi: 9.0 }.sqrt();
    assert_eq!(s.lo, 0.0);
    assert!(s.hi >= 3.0);
}

#[test]
fn log_interval_totalization() {
    let l = DI { lo: -1.0, hi: 10.0 }.log();
    assert_eq!(l.lo, f64::NEG_INFINITY);
    assert!(l.hi >= 10.0_f64.ln());
    let l = DI { lo: -5.0, hi: -1.0 }.log();
    assert_eq!((l.lo, l.hi), (f64::NEG_INFINITY, f64::NEG_INFINITY));
}

#[test]
fn outward_mul_div() {
    let a = DI { lo: -2.0, hi: 3.0 };
    let b = DI { lo: 4.0, hi: 5.0 };
    let m = a.mul(&b);
    assert!(m.lo <= -10.0 && m.hi >= 15.0);
    // Divisor containing zero → whole line.
    let d = a.div(&DI { lo: -1.0, hi: 1.0 });
    assert_eq!(d, DI::RN);
    // Sound divisor: [1,2] / [2,3] ⊆ [1/3, 1].
    let q = DI::point(1.0).div(&DI { lo: 2.0, hi: 3.0 });
    assert!(q.lo <= 1.0 / 3.0 && q.hi >= 1.0 / 2.0);
}

#[test]
fn asin_enclosures() {
    for y in [
        -0.9999f64, -1.0, -0.5, -0.1, -1e-9, 0.0, 1e-9, 0.1, 0.5, 0.9, 0.999999, 1.0,
    ] {
        let r = y.asin();
        let (lo, hi) = asin_enclosure(y);
        assert!(lo <= r + 1e-12, "asin({y}): lo {lo} > {r}");
        assert!(hi >= r - 1e-12, "asin({y}): hi {hi} < {r}");
        assert!(hi - lo < 1e-11, "asin({y}) bracket too wide: {lo}..{hi}");
    }
    // Out of range: full principal range, not a fabrication.
    let (lo, hi) = asin_enclosure(2.0);
    assert!(lo <= -1.57 && hi >= 1.57);
}

#[test]
fn rational_dyadic_matches_the_reducing_constructor() {
    // The dyadic fast path must produce BIT-FOR-BIT the same reduced
    // fraction as the gcd-reducing `BigRational::new` – it replaced
    // that constructor on the δ-witness hot path (sin/cos/exp/log/atan
    // enclosures), where the big-integer gcd + divisions dominated
    // the runtime profile.
    let mut n: i64 = -1;
    while n <= 1 {
        let num = BigInt::from(n);
        for frac_bits in [0u64, 1, 7, 63, 64, 100, FRAC] {
            let fast = rational_dyadic(num.clone(), frac_bits);
            let slow = BigRational::new(num.clone(), BigInt::one() << frac_bits);
            assert_eq!(fast, slow, "num={n} frac={frac_bits}");
        }
        n += 1;
    }
    // Odd, even, heavily-even and zero numerators at scale.
    for num in [
        1_i64 << 40,
        (1_i64 << 40) + 1,
        -(1_i64 << 40) - 1,
        (1_i64 << 40) * 5,
        0,
    ] {
        let big = BigInt::from(num);
        for frac_bits in [1u64, 41, 42, FRAC, FRAC + 40] {
            let fast = rational_dyadic(big.clone(), frac_bits);
            let slow = BigRational::new(big.clone(), BigInt::one() << frac_bits);
            assert_eq!(fast, slow, "num={num} frac={frac_bits}");
        }
    }
}

#[test]
fn pi_bracket_sane() {
    let (lo, hi) = pi_f64_bracket();
    // The rational bracket strictly contains π, but at f64 granularity it
    // may collapse onto the f64 neighbour of π, so allow equality.
    assert!(lo <= core::f64::consts::PI && hi >= core::f64::consts::PI);
    assert!(hi - lo < 1e-14);
}
