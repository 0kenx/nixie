//! `tests`: tests for `restart_model`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;

#[test]
fn ema_converges_and_is_unbiased() {
    let mut e = Ema::new(4.0); // alpha 0.25
    for _ in 0..1000 {
        e.update(10.0);
    }
    assert!((e.value() - 10.0).abs() < 1e-6, "EMA should converge to 10");
}

#[test]
fn reluctant_is_disabled_by_default() {
    let mut r = Reluctant::default();
    for _ in 0..100 {
        r.tick();
    }
    assert!(!r.activated());
}

#[test]
fn reluctant_fires_after_period() {
    let mut r = Reluctant::default();
    r.enable(4, 0);
    // first Luby value v=1, period 4 → fires after 4 ticks.
    for _ in 0..3 {
        r.tick();
        assert!(!r.activated());
    }
    r.tick();
    assert!(r.activated());
}
