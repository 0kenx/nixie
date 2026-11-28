//! `tests`: tests for `binary`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;

#[test]
fn word_products_match_independent_core_and_biguint() {
    for polynomial in [7u32, 11, 13, 19, 37, 67, 131, 283] {
        let f = BinaryField::new(polynomial.into()).unwrap();
        let q = 1u32 << f.degree();
        for a in 0..q {
            for b in 0..q {
                let (a, b) = (BigUint::from(a), BigUint::from(b));
                let mut word_budget = u64::from(f.degree()) + 1;
                let mut big_budget = word_budget;
                let word = multiply(&f, &a, &b, &mut word_budget);
                assert_eq!(word, multiply_big(&f, &a, &b, &mut big_budget));
                assert_eq!(word, f.mul(&a, &b));
                assert_eq!(word_budget, big_budget);
            }
        }
    }
}

#[test]
fn word_boundary_wide_fallback_and_exact_budget_exhaustion() {
    // Find checked representations at both sides of the word boundary.
    // The arithmetic oracle remains core's independent convolution/division.
    let mut fields = Vec::new();
    for degree in [2, 8, 31, 32, 33] {
        let field = (1u32..4096)
            .step_by(2)
            .find_map(|low| BinaryField::new((BigUint::one() << degree) | BigUint::from(low)).ok())
            .expect("an irreducible polynomial in the finite search range");
        assert_eq!(field.degree(), degree);
        fields.push(field);
    }
    fields.push(BinaryField::new((BigUint::one() << 128) | BigUint::from(135u8)).unwrap());
    for f in fields {
        let values = [
            BigUint::zero(),
            BigUint::one(),
            BigUint::from(2u8),
            BigUint::one() << (f.degree() - 1),
            f.order() - 1u8,
        ];
        for a in &values {
            for b in &values {
                for budget in [0, 1, u64::from(f.degree()) - 1, u64::from(f.degree()), 1000] {
                    let (mut small, mut big) = (budget, budget);
                    let value = multiply(&f, a, b, &mut small);
                    assert_eq!(value, multiply_big(&f, a, b, &mut big));
                    assert_eq!(small, big);
                    if budget >= u64::from(f.degree()) {
                        assert_eq!(value, f.mul(a, b));
                        assert_eq!(small, budget - u64::from(f.degree()));
                    } else {
                        assert!(value.is_none());
                        assert_eq!(small, 0);
                    }
                }
            }
        }
    }
}
