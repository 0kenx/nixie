//! `tests`: tests for `field_extension`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;
use num_bigint::BigInt;

fn rat(n: i64) -> BigRational {
    BigRational::from_integer(BigInt::from(n))
}

#[test]
fn reduction_and_division_remove_all_cancelled_leading_terms() {
    let mut extension = FieldExtension::new(vec![rat(-2), rat(0), rat(1), rat(0)]);
    assert_eq!(extension.degree, 2);
    assert_eq!(
        extension.reduce(&[rat(0), rat(0), rat(0), rat(0), rat(1), rat(0)]),
        vec![rat(4)]
    );
    assert_eq!(extension.add(&[rat(0), rat(0), rat(1)], &[]), vec![rat(2)]);
    assert_eq!(extension.negate(&[rat(0), rat(0), rat(1)]), vec![rat(-2)]);
    assert_eq!(extension.multiply(&[], &[]), vec![rat(0)]);
    let (q, r) = poly_div(
        &[rat(1), rat(0), rat(0), rat(0), rat(1)],
        &[rat(-2), rat(0), rat(1), rat(0)],
    )
    .expect("division");
    assert_eq!(q, vec![rat(2), rat(0), rat(1)]);
    assert_eq!(r, vec![rat(5)]);
    assert!(poly_div(&[rat(1)], &[rat(0), rat(0)]).is_err());
}

#[test]
fn norm_and_trace_use_every_coefficient_and_nonmonic_moduli() {
    // alpha^2 - alpha - 1 = 0: Tr(alpha)=1, N(alpha)=-1.
    let mut extension = FieldExtension::new(vec![rat(-2), rat(-2), rat(2)]);
    assert!(!extension.is_monic());
    assert_eq!(extension.trace(&[rat(0), rat(1)]), rat(1));
    assert_eq!(extension.norm(&[rat(0), rat(1)]), rat(-1));
    assert_eq!(extension.trace(&[rat(1), rat(1)]), rat(3));
    assert_eq!(extension.norm(&[rat(1), rat(1)]), rat(1));
    assert_eq!(extension.trace(&[rat(0), rat(0), rat(1)]), rat(3));
    assert_eq!(extension.norm(&[rat(0), rat(0), rat(1)]), rat(1));
    let huge = BigRational::from_integer(BigInt::from(1u8) << 160usize);
    assert_eq!(extension.norm(core::slice::from_ref(&huge)), &huge * &huge);
    assert_eq!(
        extension.trace(core::slice::from_ref(&huge)),
        &huge * rat(2)
    );
    assert_eq!(extension.norm(&[]), rat(0));
}

#[test]
fn primitive_element_requires_a_full_power_basis() {
    // x^4 - 2 is irreducible (Eisenstein); alpha^2 lies in a degree-two subfield.
    let mut extension = FieldExtension::new(vec![rat(-2), rat(0), rat(0), rat(0), rat(1)]);
    assert!(extension.is_primitive(&[rat(0), rat(1)]));
    assert!(!extension.is_primitive(&[rat(0), rat(0), rat(1), rat(0)]));
    assert!(!extension.is_primitive(&[rat(3), rat(0), rat(0), rat(0)]));
    assert!(FieldExtension::new(vec![rat(-3), rat(1)]).is_primitive(&[]));
}

#[test]
fn inverse_and_manager_lookup_follow_mutated_moduli() {
    let mut extension = FieldExtension::new(vec![rat(-2), rat(0), rat(1)]);
    assert_eq!(
        extension.inverse(&[rat(0), rat(1)]),
        Some(vec![rat(0), BigRational::new(1.into(), 2.into())])
    );
    extension.minimal_poly[0] = rat(-3);
    assert_eq!(
        extension.inverse(&[rat(0), rat(1)]),
        Some(vec![rat(0), BigRational::new(1.into(), 3.into())])
    );
    extension.degree = 7;
    assert_eq!(
        extension.validate(),
        Err(FieldExtensionError::InconsistentDegree)
    );
    assert!(extension.inverse(&[rat(1)]).is_none());
    let mut manager = FieldExtensionManager::new();
    let first = manager.get_or_create(vec![rat(-2), rat(0), rat(1)]);
    assert_ne!(first, ExtensionId(0));
    manager
        .get_extension(first)
        .expect("extension")
        .minimal_poly[0] = rat(-3);
    let second = manager.get_or_create(vec![rat(-2), rat(0), rat(1)]);
    assert_ne!(first, second);
    assert_eq!(
        second,
        manager.get_or_create(vec![rat(-4), rat(0), rat(2), rat(0)])
    );
    manager
        .get_extension(first)
        .expect("extension")
        .minimal_poly
        .clear();
    assert!(
        manager
            .norm(&FieldElement::new(vec![rat(1)], first))
            .is_none()
    );
}

#[test]
fn invalid_moduli_and_rational_field_are_distinct() {
    for polynomial in [vec![], vec![rat(0)], vec![rat(5)], vec![rat(0), rat(0)]] {
        assert!(matches!(
            FieldExtension::try_new(polynomial),
            Err(FieldExtensionError::InvalidPolynomial)
        ));
    }
    let mut manager = FieldExtensionManager::new();
    let a = FieldElement::from_rational(rat(2));
    let b = FieldElement::from_rational(rat(3));
    assert_eq!(
        manager.add(&a, &b).expect("Q addition").coeffs,
        vec![rat(5)]
    );
    assert_eq!(
        manager.multiply(&a, &b).expect("Q multiplication").coeffs,
        vec![rat(6)]
    );
    assert_eq!(manager.norm(&a), Some(rat(2)));
    assert_eq!(manager.trace(&a), Some(rat(2)));
    assert_eq!(
        manager.inverse(&a).expect("Q inverse").coeffs,
        vec![BigRational::new(1.into(), 2.into())]
    );
    assert!(
        manager
            .inverse(&FieldElement::from_rational(rat(0)))
            .is_none()
    );
    assert!(manager.get_extension(ExtensionId(0)).is_none());
    let empty = FieldElement {
        coeffs: vec![],
        extension_id: ExtensionId(0),
    };
    assert!(empty.is_rational());
    assert_eq!(manager.norm(&empty), Some(rat(0)));
}

#[test]
fn exact_arithmetic_identities_hold_beyond_quadratic_fields() {
    // x^3 - 2 is irreducible; all nonzero representatives are units.
    let mut extension = FieldExtension::new(vec![rat(-2), rat(0), rat(0), rat(1)]);
    assert_eq!(extension.norm(&[rat(0), rat(1)]), rat(2));
    assert_eq!(extension.trace(&[rat(0), rat(1)]), rat(0));
    for constant in -3..=3 {
        for coefficient in -3..=3 {
            // Product over the three conjugates of alpha, alpha^3 = 2.
            let a = [rat(constant), rat(coefficient)];
            assert_eq!(
                extension.norm(&a),
                rat(constant.pow(3) + 2 * coefficient.pow(3))
            );
            assert_eq!(extension.trace(&a), rat(3 * constant));
        }
    }
    for a0 in -2..=2 {
        for a1 in -2..=2 {
            for a2 in -2..=2 {
                let a = vec![rat(a0), rat(a1), rat(a2), rat(0)];
                if a.iter().all(Zero::is_zero) {
                    assert!(extension.inverse(&a).is_none());
                    continue;
                }
                let inverse = extension.inverse(&a).expect("nonzero field element");
                assert_eq!(extension.multiply(&a, &inverse), vec![rat(1)]);
                assert_eq!(extension.norm(&a) * extension.norm(&inverse), rat(1));
                let b = [rat(1), rat(-1)];
                let product = extension.multiply(&a, &b);
                assert_eq!(
                    extension.norm(&product),
                    extension.norm(&a) * extension.norm(&b)
                );
                let sum = extension.add(&a, &b);
                assert_eq!(
                    extension.trace(&sum),
                    extension.trace(&a) + extension.trace(&b)
                );
            }
        }
    }
    let mut quotient = FieldExtension::new(vec![rat(-1), rat(0), rat(1)]);
    assert!(quotient.inverse(&[rat(-1), rat(1)]).is_none());
    assert_eq!(quotient.norm(&[rat(-1), rat(1)]), rat(0));
}

#[test]
fn long_division_has_a_strictly_smaller_remainder_and_reconstructs_input() {
    for degree in 1..=9 {
        for gap in 0..=5 {
            let mut divisor = vec![rat(0); degree + 3];
            divisor[0] = rat(-3);
            divisor[degree] = BigRational::new(2.into(), 3.into());
            let mut dividend = vec![rat(0); degree + gap + 4];
            dividend[0] = rat(7);
            dividend[degree + gap] = BigRational::new(5.into(), 7.into());
            let (quotient, remainder) = poly_div(&dividend, &divisor).expect("division");
            assert!(remainder.len() <= degree);
            let product = poly_mult(&quotient, &divisor);
            let negative_remainder: Vec<_> = remainder.iter().map(|x| -x).collect();
            assert_eq!(
                poly_sub(&product, &negative_remainder),
                normalized(dividend)
            );
        }
    }
}

#[test]
fn test_field_extension_creation() {
    // Create Q(√2) via minimal polynomial x² - 2
    let minimal_poly = vec![rat(-2), rat(0), rat(1)]; // -2 + 0x + x²
    let ext = FieldExtension::new(minimal_poly);

    assert_eq!(ext.degree, 2);
    assert!(ext.is_monic());
}

#[test]
fn test_reduction() {
    // Q(√2): x² - 2 = 0, so x² ≡ 2
    let minimal_poly = vec![rat(-2), rat(0), rat(1)];
    let ext = FieldExtension::new(minimal_poly);

    // Reduce x² to 2
    let reduced = ext.reduce(&[rat(0), rat(0), rat(1)]);
    assert_eq!(reduced, vec![rat(2)]);
}

#[test]
fn test_multiplication() {
    // Q(√2): x² = 2
    let minimal_poly = vec![rat(-2), rat(0), rat(1)];
    let mut ext = FieldExtension::new(minimal_poly);

    // (1 + √2) * (1 + √2) = 1 + 2√2 + 2 = 3 + 2√2
    let a = vec![rat(1), rat(1)]; // 1 + x
    let b = vec![rat(1), rat(1)]; // 1 + x

    let product = ext.multiply(&a, &b);
    assert_eq!(product, vec![rat(3), rat(2)]);
}

#[test]
fn test_field_element_manager() {
    let mut mgr = FieldExtensionManager::new();

    // Create Q(√2)
    let minimal_poly = vec![rat(-2), rat(0), rat(1)];
    let ext_id = mgr.get_or_create(minimal_poly);

    // Create elements 1 + √2 and 2 + √2
    let a = FieldElement::new(vec![rat(1), rat(1)], ext_id);
    let b = FieldElement::new(vec![rat(2), rat(1)], ext_id);

    // Add them: should get 3 + 2√2
    let sum = mgr.add(&a, &b).expect("addition failed");
    assert_eq!(sum.coeffs, vec![rat(3), rat(2)]);
}

#[test]
fn test_inverse() {
    // Q(√2): x² = 2
    let minimal_poly = vec![rat(-2), rat(0), rat(1)];
    let mut ext = FieldExtension::new(minimal_poly);

    // Inverse of 1 + √2 is (-1 + √2) / (-1) = (√2 - 1)
    let a = vec![rat(1), rat(1)];
    let inv = ext.inverse(&a).expect("inverse should exist");

    // Check: (1 + √2) * inv = 1
    let product = ext.multiply(&a, &inv);
    assert_eq!(product, vec![rat(1)]);
}
