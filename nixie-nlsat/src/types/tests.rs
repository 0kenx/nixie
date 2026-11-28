//! `tests`: tests for `types`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;

#[test]
fn test_literal() {
    let l = Literal::positive(5);
    assert_eq!(l.var(), 5);
    assert!(!l.is_negated());
    assert!(l.is_positive());

    let nl = l.negate();
    assert_eq!(nl.var(), 5);
    assert!(nl.is_negated());

    assert_eq!(nl.negate(), l);
}

#[test]
fn test_literal_encoding() {
    for v in 0..100 {
        let pos = Literal::positive(v);
        let neg = Literal::negative(v);

        assert_eq!(pos.var(), v);
        assert_eq!(neg.var(), v);
        assert!(pos.is_positive());
        assert!(neg.is_negated());
        assert_eq!(pos.negate(), neg);
        assert_eq!(neg.negate(), pos);
    }
}

#[test]
fn test_atom_kind() {
    assert!(AtomKind::Eq.is_ineq());
    assert!(AtomKind::Lt.is_ineq());
    assert!(AtomKind::Gt.is_ineq());
    assert!(!AtomKind::RootEq.is_ineq());

    assert!(!AtomKind::Eq.is_root());
    assert!(AtomKind::RootEq.is_root());
    assert!(AtomKind::RootLt.is_root());

    assert!(AtomKind::Eq.is_eq());
    assert!(AtomKind::RootEq.is_eq());
    assert!(!AtomKind::Lt.is_eq());
}

#[test]
fn test_lbool() {
    assert!(Lbool::Undef.is_undef());
    assert!(Lbool::True.is_true());
    assert!(Lbool::False.is_false());

    assert_eq!(Lbool::True.negate(), Lbool::False);
    assert_eq!(Lbool::False.negate(), Lbool::True);
    assert_eq!(Lbool::Undef.negate(), Lbool::Undef);

    assert_eq!(Lbool::from_bool(true), Lbool::True);
    assert_eq!(Lbool::from_bool(false), Lbool::False);
}

// Property-based tests
use proptest::prelude::*;

proptest! {
    /// Property: Double negation returns original literal
    #[test]
    fn prop_literal_double_negation_is_identity(var in 0u32..1000) {
        let lit = Literal::positive(var);
        prop_assert_eq!(lit.negate().negate(), lit);

        let neg_lit = Literal::negative(var);
        prop_assert_eq!(neg_lit.negate().negate(), neg_lit);
    }

    /// Property: Variable is preserved through negation
    #[test]
    fn prop_literal_var_preserved_by_negation(var in 0u32..1000) {
        let lit = Literal::positive(var);
        prop_assert_eq!(lit.var(), var);
        prop_assert_eq!(lit.negate().var(), var);
    }

    /// Property: Encoding/decoding is bijective
    #[test]
    fn prop_literal_encoding_bijective(var in 0u32..1000, negated: bool) {
        let lit = Literal::new(var, negated);
        let index = lit.index();
        let decoded = Literal::from_index(index);

        prop_assert_eq!(decoded, lit);
        prop_assert_eq!(decoded.var(), var);
        prop_assert_eq!(decoded.is_negated(), negated);
    }

    /// Property: Positive and negative literals are complementary
    #[test]
    fn prop_literal_positive_negative_complement(var in 0u32..1000) {
        let pos = Literal::positive(var);
        let neg = Literal::negative(var);

        prop_assert_eq!(pos.negate(), neg);
        prop_assert_eq!(neg.negate(), pos);
        prop_assert!(pos.is_positive());
        prop_assert!(neg.is_negated());
    }

    /// Property: Literal index uniqueness
    #[test]
    fn prop_literal_index_uniqueness(var1 in 0u32..500, var2 in 500u32..1000, sign1: bool, sign2: bool) {
        let lit1 = Literal::new(var1, sign1);
        let lit2 = Literal::new(var2, sign2);

        // Different variables should have different indices
        if var1 != var2 || sign1 != sign2 {
            prop_assert_ne!(lit1.index(), lit2.index());
        } else {
            prop_assert_eq!(lit1.index(), lit2.index());
        }
    }

    /// Property: Lbool negation is involutive
    #[test]
    fn prop_lbool_negation_involutive(b: bool) {
        let lbool = Lbool::from_bool(b);
        prop_assert_eq!(lbool.negate().negate(), lbool);
    }

    /// Property: Lbool truth values are consistent
    #[test]
    fn prop_lbool_truth_consistency(b: bool) {
        let lbool = Lbool::from_bool(b);
        prop_assert_eq!(lbool.is_true(), b);
        prop_assert_eq!(lbool.is_false(), !b);
        prop_assert!(!lbool.is_undef());
    }
}
