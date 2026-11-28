//! `tests`: tests for `int_case_split`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;

#[test]
fn floor_and_ceil_div_signs() {
    assert_eq!(floor_div(7, 2), Some(3));
    assert_eq!(floor_div(-7, 2), Some(-4));
    assert_eq!(floor_div(7, -2), Some(-4));
    assert_eq!(floor_div(-7, -2), Some(3));
    assert_eq!(ceil_div(7, 2), Some(4));
    assert_eq!(ceil_div(-7, 2), Some(-3));
    assert_eq!(ceil_div(7, -2), Some(-3));
    assert_eq!(ceil_div(-7, -2), Some(4));
    assert_eq!(floor_div(6, 2), Some(3));
    assert_eq!(ceil_div(6, 2), Some(3));
}

#[test]
fn div_interval_positive_coef() {
    // 2·x ∈ [3, 7] ⇒ x ∈ [ceil(3/2), floor(7/2)] = [2, 3]
    assert_eq!(div_interval(2, 3, 7), (Some(2), Some(3)));
}

#[test]
fn div_interval_negative_coef() {
    // -2·x ∈ [3, 7] ⇒ x ∈ [-3.5, -1.5] ⇒ integer [-3, -2]
    assert_eq!(div_interval(-2, 3, 7), (Some(-3), Some(-2)));
}

#[test]
fn div_le_ge_positive_coef() {
    assert_eq!(div_le_ge(2, 7, true), (None, Some(3)));
    assert_eq!(div_le_ge(2, 3, false), (Some(2), None));
}

#[test]
fn div_le_ge_negative_coef() {
    // -2·x <= 7 ⇒ x >= -3.5 ⇒ integer x >= -3
    assert_eq!(div_le_ge(-2, 7, true), (Some(-3), None));
    // -2·x >= 3 ⇒ x <= -1.5 ⇒ integer x <= -2
    assert_eq!(div_le_ge(-2, 3, false), (None, Some(-2)));
}

#[test]
fn tighten_intersects() {
    let mut bounds: FxHashMap<TermId, (Option<i64>, Option<i64>)> = FxHashMap::default();
    let mut changed = false;
    tighten(TermId(0), Some(2), None, &mut bounds, &mut changed);
    assert!(changed);
    assert_eq!(bounds.get(&TermId(0)), Some(&(Some(2), None)));
    changed = false;
    // A less-restrictive lower bound (1 < 2) must NOT relax the stored one.
    tighten(TermId(0), Some(1), None, &mut bounds, &mut changed);
    assert!(!changed);
    // A more-restrictive lower bound (5 > 2) tightens it.
    tighten(TermId(0), Some(5), None, &mut bounds, &mut changed);
    assert!(changed);
    assert_eq!(bounds.get(&TermId(0)), Some(&(Some(5), None)));
    changed = false;
    tighten(TermId(0), None, Some(4), &mut bounds, &mut changed);
    assert!(changed);
    assert_eq!(bounds.get(&TermId(0)), Some(&(Some(5), Some(4))));
}
