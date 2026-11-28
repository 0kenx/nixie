//! `tests`: tests for `word_level`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;

#[test]
fn test_sign_info_merge() {
    assert_eq!(
        SignInfo::NonNegative.merge(SignInfo::NonNegative),
        SignInfo::NonNegative
    );
    assert_eq!(
        SignInfo::NonNegative.merge(SignInfo::Negative),
        SignInfo::Unknown
    );
    assert_eq!(
        SignInfo::Negative.merge(SignInfo::Negative),
        SignInfo::Negative
    );
}

#[test]
fn test_sign_info_negate() {
    assert_eq!(SignInfo::NonNegative.negate(), SignInfo::Negative);
    assert_eq!(SignInfo::Negative.negate(), SignInfo::NonNegative);
    assert_eq!(SignInfo::Unknown.negate(), SignInfo::Unknown);
}

#[test]
fn test_width_info() {
    let info = WidthInfo::full(32);
    assert!(!info.can_reduce());

    let info2 = WidthInfo {
        original_width: 32,
        effective_width: 16,
        is_zero_extended: true,
        is_sign_extended: false,
    };
    assert!(info2.can_reduce());
    assert_eq!(info2.reduction_amount(), 16);
}

#[test]
fn test_word_level_reasoner_constants() {
    let mut reasoner = WordLevelReasoner::new();

    let a = TermId::new(1);
    reasoner.set_constant(a, 42, 8);

    assert_eq!(reasoner.get_constant(a), Some(42));
    assert_eq!(reasoner.stats().constants_propagated, 1);
}

#[test]
fn test_propagate_add_constants() {
    let mut reasoner = WordLevelReasoner::new();

    let a = TermId::new(1);
    let b = TermId::new(2);
    let c = TermId::new(3);

    reasoner.set_constant(a, 5, 8);
    reasoner.set_constant(b, 3, 8);

    reasoner
        .propagate_add(c, a, b, 8)
        .expect("test operation should succeed");

    assert_eq!(reasoner.get_constant(c), Some(8));
}

#[test]
fn test_propagate_mul_by_zero() {
    let mut reasoner = WordLevelReasoner::new();

    let a = TermId::new(1);
    let b = TermId::new(2);
    let c = TermId::new(3);

    reasoner.set_constant(b, 0, 8);

    reasoner
        .propagate_mul(c, a, b, 8)
        .expect("test operation should succeed");

    assert_eq!(reasoner.get_constant(c), Some(0));
}

#[test]
fn test_equality_propagation() {
    let mut reasoner = WordLevelReasoner::new();

    let a = TermId::new(1);
    let b = TermId::new(2);

    reasoner.assert_equal(a, b);

    assert!(reasoner.are_equal(a, b));
    assert_eq!(reasoner.stats().equalities_detected, 1);
}

#[test]
fn test_interval_refinement() {
    let mut reasoner = WordLevelReasoner::new();

    let a = TermId::new(1);

    reasoner.set_interval(a, Interval::new(0, 100, 8));
    reasoner.set_interval(a, Interval::new(50, 150, 8));

    // Should be refined to [50, 100]
    if let Some(interval) = reasoner.get_interval(a) {
        assert_eq!(interval.lower, 50);
        assert_eq!(interval.upper, 100);
    }
}

#[test]
fn test_overflow_detection_add() {
    let reasoner = WordLevelReasoner::new();

    let a = Interval::new(200, 250, 8);
    let b = Interval::new(50, 100, 8);

    let overflow = reasoner.detect_add_overflow(&a, &b);
    assert_ne!(overflow, OverflowInfo::NoOverflow);
}

#[test]
fn test_sign_inference_from_interval() {
    let reasoner = WordLevelReasoner::new();

    // Non-negative interval
    let i1 = Interval::new(0, 127, 8);
    assert_eq!(
        reasoner.infer_sign_from_interval(&i1),
        SignInfo::NonNegative
    );

    // Negative interval
    let i2 = Interval::new(128, 255, 8);
    assert_eq!(reasoner.infer_sign_from_interval(&i2), SignInfo::Negative);

    // Mixed interval
    let i3 = Interval::new(100, 200, 8);
    assert_eq!(reasoner.infer_sign_from_interval(&i3), SignInfo::Unknown);
}

#[test]
fn test_effective_width_detection() {
    let reasoner = WordLevelReasoner::new();

    // Value fits in 4 bits
    let i = Interval::new(0, 15, 32);
    let width_info = reasoner.detect_effective_width(&i);

    assert_eq!(width_info.effective_width, 4);
    assert!(width_info.is_zero_extended);
}

#[test]
fn test_xor_self_simplification() {
    let mut reasoner = WordLevelReasoner::new();

    let a = TermId::new(1);
    let c = TermId::new(2);

    reasoner
        .propagate_xor(c, a, a, 8)
        .expect("test operation should succeed");

    assert_eq!(reasoner.get_constant(c), Some(0));
}

#[test]
fn test_lshr_sign_propagation() {
    let mut reasoner = WordLevelReasoner::new();

    let a = TermId::new(1);
    let b = TermId::new(2);
    let c = TermId::new(3);

    reasoner.set_constant(b, 1, 8);

    reasoner
        .propagate_lshr(c, a, b, 8)
        .expect("test operation should succeed");

    assert_eq!(reasoner.get_sign(c), SignInfo::NonNegative);
}

#[test]
fn test_union_find() {
    let mut uf = UnionFind::new();

    let a = TermId::new(1);
    let b = TermId::new(2);
    let c = TermId::new(3);

    assert_eq!(uf.find(a), a);
    assert_eq!(uf.find(b), b);

    uf.union(a, b);
    assert_eq!(uf.find(a), uf.find(b));

    uf.union(b, c);
    assert_eq!(uf.find(a), uf.find(c));
}

// Regression tests for the width>64 unguarded-shift bug (audit finding
// R4): the SMT-LIB parser accepts bit-vector widths up to 65536, but
// this reasoner's Interval/constant representation is only u64-wide.
// Every site that used to compute `1u64 << width` (or shift by a raw
// width/shift-amount value) directly would panic in debug builds (and
// silently mis-mask in release) once width, or an operand derived from
// it, reached 64 or above. Intervals with width > 64 are built via a
// direct struct literal (all fields are `pub`) rather than
// `Interval::new`/`Interval::full`, so these tests exercise exactly the
// word-level reasoning functions owned by this module without
// depending on the sibling `propagator::Interval` constructors.

#[test]
fn test_width_mask_saturates_above_64() {
    assert_eq!(width_mask(64), u64::MAX);
    assert_eq!(width_mask(100), u64::MAX);
    assert_eq!(width_mask(65536), u64::MAX);
    assert_eq!(width_mask(8), 0xFF);
    assert_eq!(width_mask(1), 1);
    assert_eq!(width_mask(0), 0);
}

#[test]
fn test_infer_sign_from_interval_width_over_64_is_unknown_not_panic() {
    let reasoner = WordLevelReasoner::new();

    // Would previously compute `1u64 << (width - 1)` = `1u64 << 99`,
    // an out-of-range shift.
    let wide = Interval {
        lower: 0,
        upper: u64::MAX,
        width: 100,
    };

    assert_eq!(reasoner.infer_sign_from_interval(&wide), SignInfo::Unknown);
}

#[test]
fn test_detect_add_overflow_width_over_64_does_not_panic() {
    let reasoner = WordLevelReasoner::new();

    let a = Interval {
        lower: 0,
        upper: u64::MAX,
        width: 128,
    };
    let b = Interval {
        lower: 0,
        upper: 1,
        width: 128,
    };

    // Must not panic; result is a valid OverflowInfo variant.
    let _ = reasoner.detect_add_overflow(&a, &b);
}

#[test]
fn test_detect_mul_overflow_width_over_64_does_not_panic() {
    let reasoner = WordLevelReasoner::new();

    let a = Interval {
        lower: 2,
        upper: u64::MAX,
        width: 200,
    };
    let b = Interval {
        lower: 2,
        upper: u64::MAX,
        width: 200,
    };

    let _ = reasoner.detect_mul_overflow(&a, &b);
}

// NOTE: these constant-propagation functions all funnel their *result*
// through `set_constant`, which internally builds an
// `bv::propagator::Interval` (a sibling module outside this fix's
// scope). That constructor only special-cases width == 64 and is
// itself unguarded for width > 64, so these tests deliberately keep
// the declared bit-vector *width* at or under 64 while driving the
// *shift/index amount* (which this reasoner stores as a raw,
// width-unchecked `u64` constant) at or above 64 -- exactly the
// out-of-range-shift scenario this fix guards against, without
// depending on an unrelated file's separate bug.

#[test]
fn test_propagate_shl_shift_over_64_saturates_to_zero() {
    let mut reasoner = WordLevelReasoner::new();

    let a = TermId::new(1);
    let b = TermId::new(2);
    let c = TermId::new(3);

    reasoner.set_constant(a, 0xFF, 8);
    // Shift amount itself at/above 64 used to be `va << shift`, an
    // out-of-range native shift.
    reasoner.set_constant(b, 70, 8);

    reasoner
        .propagate_shl(c, a, b, 8)
        .expect("must not panic on an out-of-range shift amount");

    assert_eq!(reasoner.get_constant(c), Some(0));
}

#[test]
fn test_propagate_lshr_shift_over_64_saturates_to_zero() {
    let mut reasoner = WordLevelReasoner::new();

    let a = TermId::new(1);
    let b = TermId::new(2);
    let c = TermId::new(3);

    reasoner.set_constant(a, u64::MAX, 8);
    reasoner.set_constant(b, 65, 8);

    reasoner
        .propagate_lshr(c, a, b, 8)
        .expect("must not panic on an out-of-range shift amount");

    assert_eq!(reasoner.get_constant(c), Some(0));
}

#[test]
fn test_propagate_extract_low_over_64_does_not_panic() {
    let mut reasoner = WordLevelReasoner::new();

    let a = TermId::new(1);
    let c = TermId::new(2);

    reasoner.set_constant(a, u64::MAX, 8);

    // `low >= 64` (the extract window starts past bit 63) used to make
    // `va >> low` an out-of-range shift, independent of the extract's
    // own width (kept <= 64 here: high - low + 1 == 31).
    reasoner
        .propagate_extract(c, a, 100, 70)
        .expect("must not panic when the extract window starts past bit 63");

    // This reasoner's u64 approximation of `a` has no information
    // above bit 63, so bits extracted entirely above that are 0.
    assert_eq!(reasoner.get_constant(c), Some(0));
}

#[test]
fn test_propagate_extract_high_less_than_low_does_not_underflow_panic() {
    let mut reasoner = WordLevelReasoner::new();

    let a = TermId::new(1);
    let c = TermId::new(2);

    reasoner.set_constant(a, 42, 8);

    // A malformed (high < low) extract used to underflow the `usize`
    // subtraction `high - low + 1` before this fix.
    reasoner
        .propagate_extract(c, a, 1, 5)
        .expect("must not panic on a malformed extract range");
}

#[test]
fn test_propagate_concat_wide_low_width_does_not_panic() {
    let mut reasoner = WordLevelReasoner::new();

    let high = TermId::new(1);
    let low = TermId::new(2);
    let c = TermId::new(3);

    reasoner.set_constant(high, 0, 1);
    reasoner.set_constant(low, 0xCD, 8);

    // `low_width = 64 >= 64` used to make `vh << low_width` an
    // out-of-range shift. `high_width = 0` keeps `total_width` at the
    // one boundary value (64) the sibling `Interval` constructor does
    // already guard, isolating this test to this fix's shift guard.
    reasoner
        .propagate_concat(c, high, low, 0, 64)
        .expect("must not panic when low_width >= 64");

    // `high`'s contribution is entirely shifted out (0), so the
    // result is exactly the low operand's value.
    assert_eq!(reasoner.get_constant(c), Some(0xCD));
}
