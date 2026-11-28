//! `tests`: tests for `bv`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;

fn setup() -> (TermManager, RewriteContext, BvRewriter) {
    (TermManager::new(), RewriteContext::new(), BvRewriter::new())
}

/// Build a bit-vector operation node **without** the term manager's
/// constant folding.
///
/// `TermManager`'s `mk_bv_*` constructors apply these same identities at
/// construction time, so building `bvand x #x0` through the public API
/// hands back `#x0` directly and this rewriter would never be asked to do
/// anything.  The rules under test still have to work on terms that reach
/// the rewriter from elsewhere (a substitution that turned an operand into
/// a literal, a deserialised term, ...), so the tests intern the raw node.
fn raw_bv_op(manager: &mut TermManager, kind: TermKind, width: u32) -> TermId {
    let sort = manager.sorts.bitvec(width);
    manager.intern_term(kind, sort)
}

#[test]
fn test_bvand_zero() {
    let (mut manager, mut ctx, mut rewriter) = setup();

    let bv_sort = manager.sorts.bitvec(32);
    let x = manager.mk_var("x", bv_sort);
    let zero = manager.mk_bitvec(BigInt::zero(), 32);
    let and = raw_bv_op(&mut manager, TermKind::BvAnd(x, zero), 32);

    let result = rewriter.rewrite(and, &mut ctx, &mut manager);
    assert!(result.was_rewritten());

    let t = manager.get(result.term()).expect("term should exist");
    assert!(matches!(t.kind, TermKind::BitVecConst { .. }));
}

#[test]
fn test_bvand_self() {
    let (mut manager, mut ctx, mut rewriter) = setup();

    let bv_sort = manager.sorts.bitvec(32);
    let x = manager.mk_var("x", bv_sort);
    let and = raw_bv_op(&mut manager, TermKind::BvAnd(x, x), 32);

    let result = rewriter.rewrite(and, &mut ctx, &mut manager);
    assert!(result.was_rewritten());
    assert_eq!(result.term(), x);
}

#[test]
fn test_bvor_zero() {
    let (mut manager, mut ctx, mut rewriter) = setup();

    let bv_sort = manager.sorts.bitvec(32);
    let x = manager.mk_var("x", bv_sort);
    let zero = manager.mk_bitvec(BigInt::zero(), 32);
    let or = raw_bv_op(&mut manager, TermKind::BvOr(x, zero), 32);

    let result = rewriter.rewrite(or, &mut ctx, &mut manager);
    assert!(result.was_rewritten());
    assert_eq!(result.term(), x);
}

#[test]
fn test_bvnot_double() {
    let (mut manager, mut ctx, mut rewriter) = setup();

    let bv_sort = manager.sorts.bitvec(32);
    let x = manager.mk_var("x", bv_sort);
    let not1 = raw_bv_op(&mut manager, TermKind::BvNot(x), 32);
    let not2 = raw_bv_op(&mut manager, TermKind::BvNot(not1), 32);

    let result = rewriter.rewrite(not2, &mut ctx, &mut manager);
    assert!(result.was_rewritten());
    assert_eq!(result.term(), x);
}

#[test]
fn test_bvadd_zero() {
    let (mut manager, mut ctx, mut rewriter) = setup();

    let bv_sort = manager.sorts.bitvec(32);
    let x = manager.mk_var("x", bv_sort);
    let zero = manager.mk_bitvec(BigInt::zero(), 32);
    let add = raw_bv_op(&mut manager, TermKind::BvAdd(x, zero), 32);

    let result = rewriter.rewrite(add, &mut ctx, &mut manager);
    assert!(result.was_rewritten());
    assert_eq!(result.term(), x);
}

#[test]
fn test_bvsub_self() {
    let (mut manager, mut ctx, mut rewriter) = setup();

    let bv_sort = manager.sorts.bitvec(32);
    let x = manager.mk_var("x", bv_sort);
    let sub = raw_bv_op(&mut manager, TermKind::BvSub(x, x), 32);

    let result = rewriter.rewrite(sub, &mut ctx, &mut manager);
    assert!(result.was_rewritten());

    let t = manager.get(result.term()).expect("term should exist");
    assert!(matches!(t.kind, TermKind::BitVecConst { .. }));
}

#[test]
fn test_bvmul_zero() {
    let (mut manager, mut ctx, mut rewriter) = setup();

    let bv_sort = manager.sorts.bitvec(32);
    let x = manager.mk_var("x", bv_sort);
    let zero = manager.mk_bitvec(BigInt::zero(), 32);
    let mul = raw_bv_op(&mut manager, TermKind::BvMul(x, zero), 32);

    let result = rewriter.rewrite(mul, &mut ctx, &mut manager);
    assert!(result.was_rewritten());

    let t = manager.get(result.term()).expect("term should exist");
    assert!(matches!(t.kind, TermKind::BitVecConst { .. }));
}

#[test]
fn test_bvshl_symbolic_preserves_shift() {
    // Regression for: x << y (both symbolic) must NOT collapse to `x`.
    let (mut manager, mut ctx, mut rewriter) = setup();

    let bv_sort = manager.sorts.bitvec(32);
    let x = manager.mk_var("x", bv_sort);
    let y = manager.mk_var("y", bv_sort);
    let shl = manager.mk_bv_shl(x, y);

    let result = rewriter.rewrite(shl, &mut ctx, &mut manager);
    // The rewrite legitimately reports "unchanged" (no simplification
    // applies), but the returned term must still be the shift, not `x`.
    assert_ne!(
        result.term(),
        x,
        "symbolic BvShl must not be replaced by its lhs operand"
    );
    let t = manager.get(result.term()).expect("term should exist");
    assert!(matches!(t.kind, TermKind::BvShl(l, r) if l == x && r == y));
}

#[test]
fn test_bvlshr_symbolic_preserves_shift() {
    // Regression for: x >> y (both symbolic) must NOT collapse to `x`.
    let (mut manager, mut ctx, mut rewriter) = setup();

    let bv_sort = manager.sorts.bitvec(32);
    let x = manager.mk_var("x", bv_sort);
    let y = manager.mk_var("y", bv_sort);
    let lshr = manager.mk_bv_lshr(x, y);

    let result = rewriter.rewrite(lshr, &mut ctx, &mut manager);
    assert_ne!(
        result.term(),
        x,
        "symbolic BvLshr must not be replaced by its lhs operand"
    );
    let t = manager.get(result.term()).expect("term should exist");
    assert!(matches!(t.kind, TermKind::BvLshr(l, r) if l == x && r == y));
}

#[test]
fn test_bveq_self() {
    let (mut manager, _ctx, _rewriter) = setup();

    // Note: mk_eq already simplifies eq(x, x) -> true at term creation
    let bv_sort = manager.sorts.bitvec(32);
    let x = manager.mk_var("x", bv_sort);
    let eq = manager.mk_eq(x, x);

    // Verify the simplification happened at creation time
    let t = manager.get(eq).expect("term should exist");
    assert!(matches!(t.kind, TermKind::True));
}

#[test]
fn test_bvxor_symbolic_stays_xor_not_or() {
    // Regression test: the "no direct XOR method" fallback used to
    // rebuild the term as `mk_bv_or(lhs, rhs)`, silently turning `x ^ y`
    // into `x | y` whenever none of the simplification rules fired.
    let (mut manager, mut ctx, mut rewriter) = setup();

    let bv_sort = manager.sorts.bitvec(32);
    let x = manager.mk_var("x", bv_sort);
    let y = manager.mk_var("y", bv_sort);
    let xor = manager.mk_bv_xor(x, y);

    let result = rewriter.rewrite(xor, &mut ctx, &mut manager);
    let t = manager.get(result.term()).expect("term should exist");
    assert!(
        matches!(t.kind, TermKind::BvXor(l, r) if l == x && r == y),
        "expected the term to remain a BvXor(x, y), got {:?}",
        t.kind
    );
}
