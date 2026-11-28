//! `tests`: tests for `validation`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;
use num_bigint::BigInt;

#[test]
fn test_eval_constants() {
    let mut manager = TermManager::new();
    let model = Model::new();

    let true_term = manager.mk_true();
    assert_eq!(
        eval_term(true_term, &manager, &model),
        Some(ModelValue::Bool(true))
    );

    let false_term = manager.mk_false();
    assert_eq!(
        eval_term(false_term, &manager, &model),
        Some(ModelValue::Bool(false))
    );

    let int_term = manager.mk_int(42);
    assert_eq!(
        eval_term(int_term, &manager, &model),
        Some(ModelValue::Int(BigInt::from(42)))
    );
}

#[test]
fn test_eval_variable() {
    let mut manager = TermManager::new();
    let mut model = Model::new();

    let x = manager.mk_var("x", manager.sorts.int_sort);
    model.assign_int(x, BigInt::from(10));

    assert_eq!(
        eval_term(x, &manager, &model),
        Some(ModelValue::Int(BigInt::from(10)))
    );
}

#[test]
fn test_eval_arithmetic() {
    let mut manager = TermManager::new();
    let model = Model::new();

    // 2 + 3 = 5
    let two = manager.mk_int(2);
    let three = manager.mk_int(3);
    let sum = manager.mk_add(vec![two, three]);

    assert_eq!(
        eval_term(sum, &manager, &model),
        Some(ModelValue::Int(BigInt::from(5)))
    );

    // 2 * 3 = 6
    let prod = manager.mk_mul(vec![two, three]);
    assert_eq!(
        eval_term(prod, &manager, &model),
        Some(ModelValue::Int(BigInt::from(6)))
    );
}

#[test]
fn test_eval_comparison() {
    let mut manager = TermManager::new();
    let model = Model::new();

    let two = manager.mk_int(2);
    let three = manager.mk_int(3);

    // 2 < 3 = true
    let lt = manager.mk_lt(two, three);
    assert_eq!(
        eval_term(lt, &manager, &model),
        Some(ModelValue::Bool(true))
    );

    // 2 > 3 = false
    let gt = manager.mk_gt(two, three);
    assert_eq!(
        eval_term(gt, &manager, &model),
        Some(ModelValue::Bool(false))
    );
}

#[test]
fn test_validate_assertion_simple() {
    let manager = TermManager::new();
    let model = Model::new();

    // true
    let assertion = manager.mk_true();
    assert!(
        validate_assertion(assertion, &manager, &model).expect("test operation should succeed")
    );

    // false
    let assertion = manager.mk_false();
    assert!(
        !validate_assertion(assertion, &manager, &model).expect("test operation should succeed")
    );
}

#[test]
fn test_validate_assertion_with_variable() {
    let mut manager = TermManager::new();
    let mut model = Model::new();

    let x = manager.mk_var("x", manager.sorts.int_sort);
    let five = manager.mk_int(5);

    // x = 5
    let eq = manager.mk_eq(x, five);

    // Model: x = 5
    model.assign_int(x, BigInt::from(5));
    assert!(validate_assertion(eq, &manager, &model).expect("test operation should succeed"));

    // Model: x = 10
    model.assign_int(x, BigInt::from(10));
    assert!(!validate_assertion(eq, &manager, &model).expect("test operation should succeed"));
}

#[test]
fn test_validate_model_multiple_assertions() {
    let mut manager = TermManager::new();
    let mut model = Model::new();

    let x = manager.mk_var("x", manager.sorts.int_sort);
    let y = manager.mk_var("y", manager.sorts.int_sort);

    // x > 0
    let zero = manager.mk_int(0);
    let assertion1 = manager.mk_gt(x, zero);

    // y < 10
    let ten = manager.mk_int(10);
    let assertion2 = manager.mk_lt(y, ten);

    // x + y = 15
    let sum = manager.mk_add(vec![x, y]);
    let fifteen = manager.mk_int(15);
    let assertion3 = manager.mk_eq(sum, fifteen);

    let assertions = vec![assertion1, assertion2, assertion3];

    // Model: x = 5, y = 10 (doesn't satisfy y < 10)
    model.assign_int(x, BigInt::from(5));
    model.assign_int(y, BigInt::from(10));
    assert!(!validate_model(&assertions, &manager, &model).expect("test operation should succeed"));

    // Model: x = 7, y = 8 (satisfies all)
    model.assign_int(x, BigInt::from(7));
    model.assign_int(y, BigInt::from(8));
    assert!(validate_model(&assertions, &manager, &model).expect("test operation should succeed"));
}

#[test]
fn test_eval_ite() {
    let mut manager = TermManager::new();
    let model = Model::new();

    let cond = manager.mk_true();
    let then_val = manager.mk_int(1);
    let else_val = manager.mk_int(2);

    let ite = manager.mk_ite(cond, then_val, else_val);

    assert_eq!(
        eval_term(ite, &manager, &model),
        Some(ModelValue::Int(BigInt::from(1)))
    );
}

#[test]
fn test_cached_evaluator_basic() {
    let manager = TermManager::new();
    let model = Model::new();

    let mut evaluator = CachedEvaluator::new(&manager, &model);

    let true_term = manager.mk_true();
    assert_eq!(evaluator.eval(true_term), Some(ModelValue::Bool(true)));

    // Evaluating again should use the cache
    assert_eq!(evaluator.eval(true_term), Some(ModelValue::Bool(true)));
    assert_eq!(evaluator.cache_size(), 1);
}

#[test]
fn test_cached_evaluator_shared_subterms() {
    let mut manager = TermManager::new();
    let mut model = Model::new();

    let x = manager.mk_var("x", manager.sorts.int_sort);
    model.assign_int(x, BigInt::from(5));

    let two = manager.mk_int(2);
    let x_plus_2 = manager.mk_add(vec![x, two]);

    // Build two terms that share the x+2 subterm
    // (x+2) * 3 and (x+2) + 4
    let three = manager.mk_int(3);
    let four = manager.mk_int(4);
    let term1 = manager.mk_mul(vec![x_plus_2, three]);
    let term2 = manager.mk_add(vec![x_plus_2, four]);

    let mut evaluator = CachedEvaluator::new(&manager, &model);

    // Evaluate first term - should cache x+2
    let result1 = evaluator.eval(term1);
    assert_eq!(result1, Some(ModelValue::Int(BigInt::from(21)))); // (5+2)*3 = 21

    // Evaluate second term - should reuse cached x+2
    let result2 = evaluator.eval(term2);
    assert_eq!(result2, Some(ModelValue::Int(BigInt::from(11)))); // (5+2)+4 = 11

    // Cache should contain entries for x, two, x+2, three, term1, four, term2
    assert!(evaluator.cache_size() >= 5);
}

#[test]
fn test_cached_evaluator_validate_assertions() {
    let mut manager = TermManager::new();
    let mut model = Model::new();

    let x = manager.mk_var("x", manager.sorts.int_sort);
    let y = manager.mk_var("y", manager.sorts.int_sort);

    model.assign_int(x, BigInt::from(5));
    model.assign_int(y, BigInt::from(10));

    // Create assertions
    let zero = manager.mk_int(0);
    let fifteen = manager.mk_int(15);

    let assertion1 = manager.mk_gt(x, zero); // x > 0
    let assertion2 = manager.mk_gt(y, x); // y > x
    let sum = manager.mk_add(vec![x, y]);
    let assertion3 = manager.mk_eq(sum, fifteen); // x + y = 15

    let assertions = vec![assertion1, assertion2, assertion3];

    let mut evaluator = CachedEvaluator::new(&manager, &model);

    // All assertions should be satisfied
    assert!(
        evaluator
            .validate_assertions(&assertions)
            .expect("test operation should succeed")
    );
}

#[test]
fn test_cached_evaluator_clear_cache() {
    let manager = TermManager::new();
    let model = Model::new();

    let mut evaluator = CachedEvaluator::new(&manager, &model);

    let true_term = manager.mk_true();
    evaluator.eval(true_term);
    assert_eq!(evaluator.cache_size(), 1);

    evaluator.clear_cache();
    assert_eq!(evaluator.cache_size(), 0);
}

#[test]
fn test_cached_evaluator_complex_formula() {
    let mut manager = TermManager::new();
    let mut model = Model::new();

    let x = manager.mk_var("x", manager.sorts.int_sort);
    model.assign_int(x, BigInt::from(3));

    // Build formula: (x * x) + (x * x) = 18
    let x_squared = manager.mk_mul(vec![x, x]);
    let sum = manager.mk_add(vec![x_squared, x_squared]);
    let eighteen = manager.mk_int(18);
    let formula = manager.mk_eq(sum, eighteen);

    let mut evaluator = CachedEvaluator::new(&manager, &model);

    // Should evaluate to true: (3*3) + (3*3) = 9 + 9 = 18
    assert!(
        evaluator
            .validate_assertion(formula)
            .expect("test operation should succeed")
    );

    // x_squared should only be evaluated once and cached
    assert!(evaluator.cache_size() >= 3); // At least x, x_squared, and sum
}
