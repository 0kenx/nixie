//! `tests`: tests for `literal`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;

#[test]
fn test_literal_creation() {
    let var = Var::new(0);
    let pos = Lit::pos(var);
    let neg = Lit::neg(var);

    assert!(pos.is_pos());
    assert!(neg.is_neg());
    assert_eq!(pos.var(), var);
    assert_eq!(neg.var(), var);
    assert_eq!(pos.negate(), neg);
    assert_eq!(neg.negate(), pos);
}

#[test]
fn test_dimacs_conversion() {
    let lit = Lit::from_dimacs(1);
    assert!(lit.is_pos());
    assert_eq!(lit.var(), Var::new(0));
    assert_eq!(lit.to_dimacs(), 1);

    let lit = Lit::from_dimacs(-2);
    assert!(lit.is_neg());
    assert_eq!(lit.var(), Var::new(1));
    assert_eq!(lit.to_dimacs(), -2);
}

#[test]
fn dimacs_boundary_roundtrips() {
    for index in [0, 1, Var::MAX_INDEX] {
        let var = Var::new(index);
        for lit in [Lit::pos(var), Lit::neg(var)] {
            let value = lit.try_to_dimacs().expect("representable literal");
            assert_eq!(Lit::from_dimacs(value), lit);
            assert_eq!(lit.to_dimacs(), value);
        }
    }
    for code in [u32::MAX - 1, u32::MAX] {
        assert_eq!(Lit::from_code(code).try_to_dimacs(), None);
    }
}

#[test]
fn invalid_literals_are_rejected_in_release_too() {
    for index in [Var::MAX_INDEX + 1, 1 << 31, u32::MAX] {
        assert!(std::panic::catch_unwind(|| Var::new(index)).is_err());
        assert!(std::panic::catch_unwind(|| Lit::pos(Var(index))).is_err());
        assert!(std::panic::catch_unwind(|| Lit::neg(Var(index))).is_err());
    }
    for value in [0, i32::MIN] {
        assert!(std::panic::catch_unwind(|| Lit::from_dimacs(value)).is_err());
    }
    for code in [u32::MAX - 1, u32::MAX] {
        assert!(std::panic::catch_unwind(|| Lit::from_code(code).to_dimacs()).is_err());
    }
}

#[test]
fn test_lbool() {
    assert!(LBool::True.is_true());
    assert!(LBool::False.is_false());
    assert!(!LBool::Undef.is_defined());

    assert_eq!(LBool::True.negate(), LBool::False);
    assert_eq!(LBool::False.negate(), LBool::True);
    assert_eq!(LBool::Undef.negate(), LBool::Undef);
}
