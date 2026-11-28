//! `tests`: tests for `advanced_rewriter`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;

#[test]
fn test_rewriter_creation() {
    let config = RewriterConfig::default();
    let rewriter = AdvancedBvRewriter::new(config);
    assert_eq!(rewriter.stats.rewrites_applied, 0);
}

// ======== TODO-1012: sound handle allocation (no fake 0, no collisions) ========

#[test]
fn test_composite_handles_are_distinct_and_nonzero() {
    let mut r = AdvancedBvRewriter::new(RewriterConfig::default());
    // Symbolic operands: bare handles that are not registered constants.
    let x = 100usize;
    let y = 200usize;
    let zero = r.mk_const(0, 8).expect("mk_const");

    // An unsimplifiable composite must get a fresh, non-zero handle that
    // is distinct from the constant-0 handle. (Previously every composite
    // fallback returned the fake handle 0, colliding with the constant 0.)
    let add = r.mk_add(x, y, 8).expect("mk_add");
    assert_ne!(add, 0, "composite must not be the reserved 0 sentinel");
    assert_ne!(add, zero, "composite must not collide with the constant 0");
    assert!(
        !r.constants.contains_key(&add),
        "a composite handle is never a registered constant"
    );

    // Structural interning: identical structure shares a handle.
    let add2 = r.mk_add(x, y, 8).expect("mk_add");
    assert_eq!(add, add2);

    // Distinct structure yields a distinct handle.
    let mul = r.mk_mul(x, y, 8).expect("mk_mul");
    assert_ne!(add, mul);
    assert_ne!(mul, zero);
}

#[test]
fn test_symbolic_add_not_folded_to_zero() {
    // Regression: a symbolic `simplify_add` used to return the fake handle
    // 0, which aliased the constant 0 and made downstream `is_zero`
    // wrongly fire. It must now return a real, non-constant handle.
    let mut r = AdvancedBvRewriter::new(RewriterConfig::default());
    let x = 100usize;
    let y = 200usize;
    let sum = r.simplify_add(x, y, 8).expect("simplify_add");
    assert!(
        !r.constants.contains_key(&sum),
        "symbolic sum must not be a constant"
    );
    assert!(
        !r.is_zero(sum),
        "symbolic sum must not be mistaken for zero"
    );
}

#[test]
fn test_equal_constants_share_handle() {
    let mut r = AdvancedBvRewriter::new(RewriterConfig::default());
    let a = r.mk_const(7, 8).expect("mk_const");
    let b = r.mk_const(7, 8).expect("mk_const");
    assert_eq!(a, b, "equal constants must intern to the same handle");
    let c = r.mk_const(9, 8).expect("mk_const");
    assert_ne!(a, c, "distinct constants must get distinct handles");
}

#[test]
fn test_simplify_add_with_zero() {
    let config = RewriterConfig::default();
    let mut rewriter = AdvancedBvRewriter::new(config);

    let x = 10;
    let zero = rewriter
        .mk_const(0, 32)
        .expect("test operation should succeed");

    let result = rewriter
        .simplify_add(x, zero, 32)
        .expect("test operation should succeed");
    assert_eq!(result, x);
}

#[test]
fn test_simplify_mul_with_zero() {
    let config = RewriterConfig::default();
    let mut rewriter = AdvancedBvRewriter::new(config);

    let x = 10;
    let zero = rewriter
        .mk_const(0, 32)
        .expect("test operation should succeed");

    let result = rewriter
        .simplify_mul(x, zero, 32)
        .expect("test operation should succeed");
    assert_eq!(result, zero);
}

#[test]
fn test_simplify_mul_with_one() {
    let config = RewriterConfig::default();
    let mut rewriter = AdvancedBvRewriter::new(config);

    let x = 10;
    let one = rewriter
        .mk_const(1, 32)
        .expect("test operation should succeed");

    let result = rewriter
        .simplify_mul(x, one, 32)
        .expect("test operation should succeed");
    assert_eq!(result, x);
}

#[test]
fn test_simplify_and_identity() {
    let config = RewriterConfig::default();
    let mut rewriter = AdvancedBvRewriter::new(config);

    let x = 10;

    let result = rewriter
        .simplify_and(x, x, 32)
        .expect("test operation should succeed");
    assert_eq!(result, x);
}

#[test]
fn test_simplify_xor_self() {
    let config = RewriterConfig::default();
    let mut rewriter = AdvancedBvRewriter::new(config);

    let x = 10;

    let result = rewriter
        .simplify_xor(x, x, 32)
        .expect("test operation should succeed");
    let zero = rewriter
        .mk_const(0, 32)
        .expect("test operation should succeed");
    assert_eq!(result, zero);
}

#[test]
fn test_constant_folding_add() {
    let config = RewriterConfig::default();
    let mut rewriter = AdvancedBvRewriter::new(config);

    let c1 = rewriter
        .mk_const(5, 32)
        .expect("test operation should succeed");
    let c2 = rewriter
        .mk_const(3, 32)
        .expect("test operation should succeed");

    let result = rewriter
        .simplify_add(c1, c2, 32)
        .expect("test operation should succeed");

    // Result should be constant 8
    assert!(rewriter.constants.contains_key(&result));
    assert_eq!(rewriter.constants.get(&result), Some(&8));
}

#[test]
fn test_mask_generation() {
    let rewriter = AdvancedBvRewriter::new(RewriterConfig::default());

    assert_eq!(rewriter.mask(8), 0xFF);
    assert_eq!(rewriter.mask(16), 0xFFFF);
    assert_eq!(rewriter.mask(32), 0xFFFFFFFF);
}

#[test]
fn test_is_power_of_two() {
    let mut rewriter = AdvancedBvRewriter::new(RewriterConfig::default());

    let t1 = rewriter
        .mk_const(1, 32)
        .expect("test operation should succeed");
    let t2 = rewriter
        .mk_const(2, 32)
        .expect("test operation should succeed");
    let t4 = rewriter
        .mk_const(4, 32)
        .expect("test operation should succeed");
    let t8 = rewriter
        .mk_const(8, 32)
        .expect("test operation should succeed");
    let t3 = rewriter
        .mk_const(3, 32)
        .expect("test operation should succeed");

    assert_eq!(rewriter.is_power_of_two(t1), Some(0));
    assert_eq!(rewriter.is_power_of_two(t2), Some(1));
    assert_eq!(rewriter.is_power_of_two(t4), Some(2));
    assert_eq!(rewriter.is_power_of_two(t8), Some(3));
    assert_eq!(rewriter.is_power_of_two(t3), None);
}

#[test]
fn test_strength_reduction_mul() {
    let config = RewriterConfig {
        enable_strength_reduction: true,
        ..Default::default()
    };
    let mut rewriter = AdvancedBvRewriter::new(config);

    let x = 10;
    let power_of_two = rewriter
        .mk_const(8, 32)
        .expect("test operation should succeed");

    let result = rewriter.simplify_mul(x, power_of_two, 32);
    assert!(result.is_ok());
    // Should be converted to shift
    assert_eq!(rewriter.stats.strength_reductions, 1);
}

#[test]
fn test_shl_zero() {
    let config = RewriterConfig::default();
    let mut rewriter = AdvancedBvRewriter::new(config);

    let x = 10;
    let zero = rewriter
        .mk_const(0, 32)
        .expect("test operation should succeed");

    let result = rewriter
        .simplify_shl(x, zero, 32)
        .expect("test operation should succeed");
    assert_eq!(result, x);
}
