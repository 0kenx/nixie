//! `flip_env2_tests`: tests for `kitten`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;

fn elit(lit: i32) -> u32 {
    let var = lit.unsigned_abs() - 1;
    2 * var + u32::from(lit < 0)
}

/// The exact sweep env of x1 on chain.cnf (vars x1,x2,x3,x63,x64).
#[test]
fn flip_env_exact_chain() {
    let mut k = Kitten::new();
    k.track_antecedents();
    k.clause(&[elit(-1), elit(2)]); // A(0)
    k.clause(&[elit(1), elit(-2)]); // B(0)
    k.clause(&[elit(-2), elit(3)]); // A(1)
    k.clause(&[elit(2), elit(-3)]); // B(1)
    k.clause(&[elit(1), elit(64)]); // wrap
    k.clause(&[elit(-63), elit(64)]); // A(63)
    k.clause(&[elit(63), elit(-64)]); // B(63)
    assert_eq!(k.solve(), KittenResult::Satisfied);
    let v1 = k.value(elit(1));
    for v in [2, 3, 63, 64] {
        assert_ne!(k.value(elit(v)), 0, "assigned");
        assert_eq!(
            k.value(elit(v)),
            v1,
            "chain model must be uniform (x{v} = {} vs x1 = {})",
            k.value(elit(v)),
            v1
        );
    }
}
