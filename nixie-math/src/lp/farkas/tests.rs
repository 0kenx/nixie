//! `tests`: tests for `farkas`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;

#[test]
fn test_generator_creation() {
    let generator = FarkasGenerator::default_config();
    assert_eq!(generator.stats().certificates_generated, 0);
}

#[test]
fn test_certificate_creation() {
    let mut cert = FarkasCertificate::new();

    cert.add_multiplier(0, BigRational::one());
    cert.add_multiplier(1, BigRational::from(BigInt::from(2)));

    assert_eq!(cert.multipliers.len(), 2);
}

#[test]
#[should_panic(expected = "Farkas multipliers must be non-negative")]
fn test_negative_multiplier_panics() {
    let mut cert = FarkasCertificate::new();
    cert.add_multiplier(0, BigRational::from(BigInt::from(-1)));
}

#[test]
fn test_generate_from_core() {
    let mut generator = FarkasGenerator::default_config();

    let mut constraints = Vec::new();
    let mut coeffs = FxHashMap::default();
    coeffs.insert(0, BigRational::one());

    constraints.push(LinearConstraint {
        coeffs,
        rhs: BigRational::zero(),
    });

    let core = vec![0];
    let _cert = generator.generate_from_core(&constraints, &core);

    assert_eq!(generator.stats().certificates_generated, 1);
}

#[test]
fn test_stats() {
    let mut generator = FarkasGenerator::default_config();
    generator.stats.certificates_generated = 5;

    assert_eq!(generator.stats().certificates_generated, 5);

    generator.reset_stats();
    assert_eq!(generator.stats().certificates_generated, 0);
}
