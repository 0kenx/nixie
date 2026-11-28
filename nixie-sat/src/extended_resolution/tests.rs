//! `tests`: tests for `extended_resolution`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;

#[test]
fn test_and_extension() {
    let x = Lit::pos(Var(0));
    let y = Lit::pos(Var(1));
    let z = Var(2);

    let ext = Extension::new(z, ExtensionType::And(x, y));
    let cnf = ext.to_cnf();

    assert_eq!(cnf.len(), 3);
}

#[test]
fn test_or_extension() {
    let x = Lit::pos(Var(0));
    let y = Lit::pos(Var(1));
    let z = Var(2);

    let ext = Extension::new(z, ExtensionType::Or(x, y));
    let cnf = ext.to_cnf();

    assert_eq!(cnf.len(), 3);
}

#[test]
fn test_xor_extension() {
    let x = Lit::pos(Var(0));
    let y = Lit::pos(Var(1));
    let z = Var(2);

    let ext = Extension::new(z, ExtensionType::Xor(x, y));
    let cnf = ext.to_cnf();

    assert_eq!(cnf.len(), 4);
}

#[test]
fn test_ite_extension() {
    let c = Lit::pos(Var(0));
    let t = Lit::pos(Var(1));
    let e = Lit::pos(Var(2));
    let z = Var(3);

    let ext = Extension::new(
        z,
        ExtensionType::Ite {
            cond: c,
            then_lit: t,
            else_lit: e,
        },
    );
    let cnf = ext.to_cnf();

    assert_eq!(cnf.len(), 4);
}

#[test]
fn test_extended_resolution_manager() {
    let mut er = ExtendedResolution::new(10);

    let x = Lit::pos(Var(0));
    let y = Lit::pos(Var(1));

    let z = er.add_and(x, y);
    assert!(er.is_extension(z));
    assert_eq!(er.num_extensions(), 1);

    let w = er.add_or(x, y);
    assert!(er.is_extension(w));
    assert_eq!(er.num_extensions(), 2);
}

#[test]
fn test_tseitin_and() {
    let mut er = ExtendedResolution::new(10);

    let lits = vec![
        Lit::pos(Var(0)),
        Lit::pos(Var(1)),
        Lit::pos(Var(2)),
        Lit::pos(Var(3)),
    ];

    let top = er.tseitin_and(&lits);
    assert!(er.is_extension(top));

    // Should create a tree structure
    assert!(er.num_extensions() >= 1);
}

#[test]
fn test_clause_substitution() {
    let mut subst = ClauseSubstitution::new();

    let x = Lit::pos(Var(0));
    let y = Lit::pos(Var(1));
    let z = Var(2);

    subst.add(x, y, z);

    assert_eq!(subst.get(x, y), Some(z));
    assert_eq!(subst.get(y, x), Some(z));
}
