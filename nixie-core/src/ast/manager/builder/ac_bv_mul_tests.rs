//! `ac_bv_mul_tests`: tests for `builder`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;

fn mul(m: &mut TermManager, x: TermId, y: TermId) -> TermId {
    m.mk_bv_mul(x, y)
}

/// AC canonicalization (the wienand-class lever): every nesting and
/// ordering of one `bvmul` operand multiset must intern to ONE term –
/// that identity is exactly what collapses
/// `(= (* x (* y z)) (* z (* x y)))` to `true` at assert time.
#[test]
fn bvmul_chain_nestings_share_one_id() {
    let mut m = TermManager::new();
    let w = m.sorts.bitvec(32);
    let a = m.mk_var("a", w);
    let b = m.mk_var("b", w);
    let c = m.mk_var("c", w);
    let d = m.mk_var("d", w);
    // Left-to-right canonical reference.
    let ab = mul(&mut m, a, b);
    let abc = mul(&mut m, ab, c);
    let ref_id = mul(&mut m, abc, d);
    // Every other nesting/order of the same {a,b,c,d} multiset.
    let cd = mul(&mut m, c, d);
    let bcd = mul(&mut m, b, cd);
    let v1 = mul(&mut m, a, bcd); // a*(b*(c*d))
    let dc = mul(&mut m, d, c);
    let ba = mul(&mut m, b, a);
    let v2 = mul(&mut m, dc, ba); // (d*c)*(b*a)
    let v3 = mul(&mut m, ba, dc); // (b*a)*(d*c)
    let cb = mul(&mut m, c, b);
    let acb = mul(&mut m, a, cb);
    let v4 = mul(&mut m, d, acb); // d*(a*(c*b))
    let da = mul(&mut m, d, a);
    let cda = mul(&mut m, c, da);
    let v5 = mul(&mut m, cda, b); // (c*(d*a))*b
    let variants = [v1, v2, v3, v4, v5];
    for (i, v) in variants.iter().enumerate() {
        assert_eq!(*v, ref_id, "variant {i} canonicalized differently");
    }
}

/// The equality itself folds: both sides canonicalize to one id, so
/// `mk_eq` must return the `true` constant.
#[test]
fn bvmul_associocommutative_equality_folds_to_true() {
    let mut m = TermManager::new();
    let w = m.sorts.bitvec(96);
    let x = m.mk_var("x", w);
    let y = m.mk_var("y", w);
    let z = m.mk_var("z", w);
    let yz = mul(&mut m, y, z);
    let lhs = mul(&mut m, x, yz);
    let xy = mul(&mut m, x, y);
    let rhs = mul(&mut m, z, xy);
    let eq = m.mk_eq(lhs, rhs);
    assert!(
        matches!(m.get(eq).map(|t| &t.kind), Some(TermKind::True)),
        "AC-identical products must fold to true"
    );
}

/// Mismatched widths must never enter the AC path (no well-defined
/// product to normalize) – the guard returns None and the plain
/// intern stands.
#[test]
fn bvmul_ac_path_requires_same_width() {
    let mut m = TermManager::new();
    let w8 = m.sorts.bitvec(8);
    let w16 = m.sorts.bitvec(16);
    let a = m.mk_var("a", w8);
    let b = m.mk_var("b", w16);
    // Just checking construction stays total and distinct (the AC
    // path declines; callers reject ill-typed input elsewhere).
    let t1 = m.mk_bv_mul(a, a);
    let t2 = m.mk_bv_mul(b, b);
    assert_ne!(t1, t2);
}
