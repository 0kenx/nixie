//! `tests`: tests for `galois_theory`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;
use num_bigint::BigInt;

fn rat(n: i64) -> BigRational {
    BigRational::from_integer(BigInt::from(n))
}

/// Semantic pins for the Gaussian-elimination determinant that replaced
/// the O(n!) Laplace expansion.
#[test]
fn test_determinant_values() {
    // Identity.
    let identity: Vec<Vec<BigRational>> = (0..4)
        .map(|i| (0..4).map(|j| rat(i64::from(i == j))).collect())
        .collect();
    assert_eq!(Discriminant::determinant(&identity), Some(rat(1)));

    // 3x3 with a known determinant of -306.
    let m = vec![
        vec![rat(6), rat(1), rat(1)],
        vec![rat(4), rat(-2), rat(5)],
        vec![rat(2), rat(8), rat(7)],
    ];
    assert_eq!(Discriminant::determinant(&m), Some(rat(-306)));

    // A row swap is needed here (leading zero), and the sign must flip.
    let swapped = vec![
        vec![rat(0), rat(1), rat(1)],
        vec![rat(4), rat(-2), rat(5)],
        vec![rat(2), rat(8), rat(7)],
    ];
    assert_eq!(Discriminant::determinant(&swapped), Some(rat(18)));

    // Linearly dependent rows: exactly zero.
    let singular = vec![
        vec![rat(1), rat(2), rat(3)],
        vec![rat(2), rat(4), rat(6)],
        vec![rat(7), rat(8), rat(9)],
    ];
    assert_eq!(Discriminant::determinant(&singular), Some(rat(0)));

    // Non-square input is rejected (a shape check, not a give-up).
    let ragged = vec![vec![rat(1), rat(2)], vec![rat(3)]];
    assert_eq!(Discriminant::determinant(&ragged), None);
}

/// A 20x20 matrix – the size a degree-10 Sylvester resultant produces.
/// Laplace expansion would need 20! ≈ 2.4·10¹⁸ cofactor terms and never
/// return; elimination finishes instantly. The value is pinned via a
/// triangular matrix whose determinant is the product of its diagonal.
#[test]
fn test_determinant_resultant_sized_matrix_completes() {
    const N: usize = 20;
    let mut m: Vec<Vec<BigRational>> = vec![vec![rat(0); N]; N];
    for (i, row) in m.iter_mut().enumerate() {
        for (j, cell) in row.iter_mut().enumerate() {
            if j > i {
                *cell = rat((i + j) as i64);
            } else if i == j {
                *cell = rat(2);
            }
        }
    }
    let expected = rat(2).pow(N as i32);
    assert_eq!(Discriminant::determinant(&m), Some(expected));
}

#[test]
fn test_quadratic_galois_group() {
    // x² - 2 has irrational roots, so Galois group is ℤ/2ℤ
    let group = GaloisComputation::quadratic_galois_group(&rat(1), &rat(0), &rat(-2))
        .expect("galois group computation failed");

    assert_eq!(group.order(), 2);
}

#[test]
fn test_discriminant_quadratic() {
    // x² - 2: discriminant = 0² - 4(1)(-2) = 8
    let poly = vec![rat(-2), rat(0), rat(1)];
    let disc = Discriminant::compute(&poly).expect("discriminant computation failed");

    assert_eq!(disc, rat(8));
}

#[test]
fn test_galois_group_composition() {
    let mut group = GaloisGroup::new(ExtensionId(0));

    // Add identity and swap for ℤ/2ℤ
    group.add_automorphism(Automorphism {
        root_permutation: vec![0, 1],
        extension_id: ExtensionId(0),
    });
    group.add_automorphism(Automorphism {
        root_permutation: vec![1, 0],
        extension_id: ExtensionId(0),
    });

    // σ₁ ∘ σ₁ = identity
    let composed = group.compose(1, 1).expect("composition failed");
    assert_eq!(composed, 0);
}

#[test]
fn test_is_abelian() {
    let mut group = GaloisGroup::new(ExtensionId(0));

    // ℤ/2ℤ is abelian
    group.add_automorphism(Automorphism {
        root_permutation: vec![0, 1],
        extension_id: ExtensionId(0),
    });
    group.add_automorphism(Automorphism {
        root_permutation: vec![1, 0],
        extension_id: ExtensionId(0),
    });

    assert!(group.is_abelian());
}
