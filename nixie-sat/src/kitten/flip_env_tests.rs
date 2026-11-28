//! `flip_env_tests`: tests for `kitten`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;

fn elit(lit: i32) -> u32 {
    let var = lit.unsigned_abs() - 1;
    2 * var + u32::from(lit < 0)
}

/// Exact sweep environment of x1 on the equivalence chain (depth 2,
/// wrap clause): the model is uniform and flipping any true member
/// must fail through its equivalence guard.
#[test]
fn flip_fails_on_chain_environment() {
    let mut k = Kitten::new();
    k.track_antecedents();
    // A(1) B(1) A(2) B(2) A(63) B(63) + (1 ∨ 64)
    k.clause(&[elit(-1), elit(2)]);
    k.clause(&[elit(1), elit(-2)]);
    k.clause(&[elit(-2), elit(3)]);
    k.clause(&[elit(2), elit(-3)]);
    k.clause(&[elit(-63), elit(64)]);
    k.clause(&[elit(63), elit(-64)]);
    k.clause(&[elit(1), elit(64)]);
    assert_eq!(k.solve(), KittenResult::Satisfied);
    // The model must be total and uniform over the chain fragment.
    for v in [1, 2, 3, 63, 64] {
        assert_ne!(k.value(elit(v)), 0, "var {v} must be assigned");
    }
    assert_eq!(k.value(elit(1)), k.value(elit(2)));
    assert_eq!(k.value(elit(2)), k.value(elit(3)));
    assert_eq!(k.value(elit(1)), k.value(elit(64)));
    // Flipping any true member must fail.
    for v in [1, 2, 3, 63, 64] {
        let lit = if k.value(elit(v)) > 0 {
            elit(v)
        } else {
            elit(-v)
        };
        assert!(
            !k.flip_literal(lit),
            "flipping true chain member x{v} must fail"
        );
    }
}
