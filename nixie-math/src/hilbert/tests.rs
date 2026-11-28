//! `tests`: tests for `hilbert`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;

fn int_vec(values: &[i64]) -> IntVector {
    values.iter().map(|&x| BigInt::from(x)).collect()
}

fn rat_vec(values: &[i64]) -> RatVector {
    values
        .iter()
        .map(|&x| BigRational::from_integer(BigInt::from(x)))
        .collect()
}

#[test]
fn test_cone_contains() {
    // Positive orthant in 2D: x >= 0, y >= 0
    let constraints = vec![rat_vec(&[1, 0]), rat_vec(&[0, 1])];
    let cone = Cone::new(constraints);

    assert!(cone.contains(&rat_vec(&[1, 1])));
    assert!(cone.contains(&rat_vec(&[0, 0])));
    assert!(!cone.contains(&rat_vec(&[-1, 1])));
    assert!(!cone.contains(&rat_vec(&[1, -1])));
}

#[test]
fn test_is_primitive() {
    assert!(is_primitive(&int_vec(&[1, 2, 3])));
    assert!(is_primitive(&int_vec(&[1, 0, 0])));
    assert!(!is_primitive(&int_vec(&[2, 4, 6])));
    assert!(is_primitive(&int_vec(&[3, 5, 7])));
}

#[test]
fn test_gcd() {
    assert_eq!(gcd(&BigInt::from(12), &BigInt::from(8)), BigInt::from(4));
    assert_eq!(gcd(&BigInt::from(7), &BigInt::from(3)), BigInt::from(1));
    assert_eq!(gcd(&BigInt::from(0), &BigInt::from(5)), BigInt::from(5));
}

#[test]
fn test_is_multiple() {
    assert!(is_multiple(&int_vec(&[2, 4]), &int_vec(&[1, 2])));
    assert!(!is_multiple(&int_vec(&[2, 5]), &int_vec(&[1, 2])));
    assert!(is_multiple(&int_vec(&[0, 0]), &int_vec(&[1, 2])));
    assert!(!is_multiple(&int_vec(&[1, 2]), &int_vec(&[0, 0])));
}

#[test]
fn test_add_vectors() {
    let v1 = int_vec(&[1, 2, 3]);
    let v2 = int_vec(&[4, 5, 6]);
    let sum = add_vectors(&v1, &v2);
    assert_eq!(sum, int_vec(&[5, 7, 9]));
}

#[test]
fn test_vector_norm() {
    assert_eq!(vector_norm(&int_vec(&[1, -2, 3])), BigInt::from(6));
    assert_eq!(vector_norm(&int_vec(&[0, 0, 0])), BigInt::from(0));
}

#[test]
fn test_hilbert_basis_simple() {
    // Positive orthant in 2D
    let constraints = vec![rat_vec(&[1, 0]), rat_vec(&[0, 1])];
    let cone = Cone::new(constraints);

    let basis = hilbert_basis(&cone);

    // Should contain at least the unit vectors
    assert!(!basis.is_empty());
    assert!(basis.len() >= 2);
}

#[test]
fn test_int_cone() {
    let generators = vec![int_vec(&[1, 0]), int_vec(&[0, 1])];
    let cone = IntCone::from_hilbert_basis(generators);

    assert_eq!(cone.dimension(), 2);
    assert!(cone.contains_int(&int_vec(&[0, 0])));
    assert!(cone.contains_int(&int_vec(&[1, 0])));
    assert!(cone.contains_int(&int_vec(&[2, 0])));
}
