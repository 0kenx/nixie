//! `flip_chain_tests`: tests for `kitten`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;

fn elit(lit: i32) -> u32 {
    let var = lit.unsigned_abs() - 1;
    2 * var + u32::from(lit < 0)
}

/// On a uniform-true equivalence fragment, flipping any member must
/// FAIL (each member is the sole satisfier of its guard clause) –
/// this is what forces real equivalence tests instead of flips.
#[test]
fn flip_fails_on_equivalence_witness() {
    let mut k = Kitten::new();
    // x1 ≡ x2 ≡ x3: (¬1∨2)(1∨¬2)(¬2∨3)(2∨¬3)
    k.clause(&[elit(-1), elit(2)]);
    k.clause(&[elit(1), elit(-2)]);
    k.clause(&[elit(-2), elit(3)]);
    k.clause(&[elit(2), elit(-3)]);
    assert_eq!(k.solve(), KittenResult::Satisfied);
    let v1 = k.value(elit(1));
    let v2 = k.value(elit(2));
    assert_eq!(v1, v2, "chain model is uniform");
    let lit = if v1 > 0 { elit(1) } else { elit(-1) };
    assert!(
        !k.flip_literal(lit),
        "flipping a true chain member must fail (sole satisfier of its guard)"
    );
}
