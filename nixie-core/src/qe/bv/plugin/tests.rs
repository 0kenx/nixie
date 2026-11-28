//! `tests`: tests for `plugin`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;
use crate::model::{Model, ModelEvaluator, Value};

/// Evaluate a bit-vector/Boolean formula to a bool under an assignment of
/// `(var -> (width, value))`.
fn eval(formula: TermId, assign: &[(TermId, u32, u64)], tm: &TermManager) -> Option<bool> {
    let mut model = Model::new();
    for &(v, w, val) in assign {
        model.assign(v, Value::BitVec(w, val));
    }
    let mut evaluator = ModelEvaluator::new(&model);
    evaluator
        .eval(formula, tm)
        .value()
        .and_then(|v| v.as_bool())
}

/// Check `∃ x. φ` (by enumerating x over its width) is equivalent to
/// `eliminated` for every assignment of the free variable `y`.
fn check_equiv(
    var: TermId,
    var_width: u32,
    y: TermId,
    y_width: u32,
    original: TermId,
    eliminated: TermId,
    tm: &TermManager,
) {
    for yv in 0..(1u64 << y_width) {
        // ∃ x. φ  under y := yv.
        let mut exists_val = false;
        for xv in 0..(1u64 << var_width) {
            if eval(original, &[(var, var_width, xv), (y, y_width, yv)], tm) == Some(true) {
                exists_val = true;
                break;
            }
        }
        let elim_val = eval(eliminated, &[(y, y_width, yv)], tm)
            .expect("eliminated formula must be evaluable without x");
        assert_eq!(exists_val, elim_val, "mismatch at y={yv}");
    }
}

#[test]
fn test_plugin_creation() {
    let plugin = BvQePlugin::default_config();
    assert_eq!(plugin.stats().quantifiers_eliminated, 0);
}

#[test]
fn test_config_defaults() {
    let config = BvQeConfig::default();
    assert!(config.enable_bit_blasting);
    assert_eq!(config.max_bv_width, 64);
    assert_eq!(config.max_brute_force_width, 4);
}

#[test]
fn test_unused_variable() {
    // ∃ x:bv4. (y = y-ish) with x absent -> formula unchanged.
    let mut tm = TermManager::new();
    let bv4 = tm.sorts.bitvec(4);
    let x = tm.mk_var("x", bv4);
    let y = tm.mk_var("y", bv4);
    let three = tm.mk_bitvec(3i64, 4);
    let phi = tm.mk_bv_ult(y, three);

    let mut plugin = BvQePlugin::default_config();
    let result = plugin.eliminate(x, phi, &mut tm).expect("should eliminate");
    assert_eq!(result, phi);
    assert_eq!(plugin.stats().unused_var, 1);
}

#[test]
fn test_definitional_equality_standalone() {
    // ∃ x:bv4. (x = a) ≡ true.
    let mut tm = TermManager::new();
    let bv4 = tm.sorts.bitvec(4);
    let x = tm.mk_var("x", bv4);
    let a = tm.mk_var("a", bv4);
    let phi = tm.mk_eq(x, a);

    let mut plugin = BvQePlugin::default_config();
    let result = plugin.eliminate(x, phi, &mut tm).expect("should eliminate");
    assert_eq!(result, tm.mk_true());
    assert_eq!(plugin.stats().definitional, 1);
}

#[test]
fn test_definitional_equality_conjunction() {
    // ∃ x:bv4. (x = a ∧ x = b) ≡ (a = b).
    let mut tm = TermManager::new();
    let bv4 = tm.sorts.bitvec(4);
    let x = tm.mk_var("x", bv4);
    let a = tm.mk_var("a", bv4);
    let b = tm.mk_var("b", bv4);
    let eq_xa = tm.mk_eq(x, a);
    let eq_xb = tm.mk_eq(x, b);
    let phi = tm.mk_and([eq_xa, eq_xb]);

    let mut plugin = BvQePlugin::default_config();
    let result = plugin.eliminate(x, phi, &mut tm).expect("should eliminate");
    // x must be gone.
    assert!(!tm.free_vars(result).contains(&x));
    // Equivalent to a = b: check by evaluation over bv2-sized samples.
    // (Use a and b as the two free vars.)
    for av in 0..16u64 {
        for bv in 0..16u64 {
            let mut model = Model::new();
            model.assign(a, Value::BitVec(4, av));
            model.assign(b, Value::BitVec(4, bv));
            let mut evaluator = ModelEvaluator::new(&model);
            let got = evaluator
                .eval(result, &tm)
                .value()
                .and_then(|v| v.as_bool())
                .expect("evaluable");
            assert_eq!(got, av == bv, "at a={av}, b={bv}");
        }
    }
}

#[test]
fn test_brute_force_enumeration_true() {
    // ∃ x:bv2. (x + a = 0) ≡ true (x = -a always exists).
    let mut tm = TermManager::new();
    let bv2 = tm.sorts.bitvec(2);
    let x = tm.mk_var("x", bv2);
    let a = tm.mk_var("a", bv2);
    let sum = tm.mk_bv_add(x, a);
    let zero = tm.mk_bitvec(0i64, 2);
    let phi = tm.mk_eq(sum, zero);

    let mut plugin = BvQePlugin::default_config();
    let result = plugin.eliminate(x, phi, &mut tm).expect("should eliminate");
    assert!(!tm.free_vars(result).contains(&x));
    check_equiv(x, 2, a, 2, phi, result, &tm);
    assert_eq!(plugin.stats().brute_force, 1);
}

#[test]
fn test_brute_force_enumeration_constraint() {
    // ∃ x:bv2. (x + a = 0 ∧ a = 1) – only true when a = 1.
    let mut tm = TermManager::new();
    let bv2 = tm.sorts.bitvec(2);
    let x = tm.mk_var("x", bv2);
    let a = tm.mk_var("a", bv2);
    let sum = tm.mk_bv_add(x, a);
    let zero = tm.mk_bitvec(0i64, 2);
    let one = tm.mk_bitvec(1i64, 2);
    let eq0 = tm.mk_eq(sum, zero);
    let a_is_1 = tm.mk_eq(a, one);
    let phi = tm.mk_and([eq0, a_is_1]);

    let mut plugin = BvQePlugin::default_config();
    let result = plugin.eliminate(x, phi, &mut tm).expect("should eliminate");
    assert!(!tm.free_vars(result).contains(&x));
    check_equiv(x, 2, a, 2, phi, result, &tm);
}

#[test]
fn test_large_width_returns_none() {
    // Width 32, no unused/definitional structure -> None (honest).
    let mut tm = TermManager::new();
    let bv32 = tm.sorts.bitvec(32);
    let x = tm.mk_var("x", bv32);
    let a = tm.mk_var("a", bv32);
    let phi = tm.mk_bv_ult(x, a);

    let mut plugin = BvQePlugin::default_config();
    assert!(plugin.eliminate(x, phi, &mut tm).is_none());
}
