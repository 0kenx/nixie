//! `tests`: tests for `gcd_multivariate_advanced`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;

#[test]
fn test_gcd_computer_creation() {
    let config = GcdConfig::default();
    let computer = MultivariateGcdComputer::new(config);
    assert_eq!(computer.stats.gcd_computations, 0);
}

#[test]
fn test_zero_polynomial_gcd() {
    let mut computer = MultivariateGcdComputer::new(GcdConfig::default());

    let f = MultivariatePolynomial {
        terms: vec![],
        num_vars: 1,
    };
    let g = MultivariatePolynomial {
        terms: vec![Term {
            coefficient: BigRational::from_integer(BigInt::from(5)),
            monomial: Monomial::default(),
        }],
        num_vars: 1,
    };

    let result = computer.gcd(&f, &g).expect("test operation should succeed");
    assert_eq!(result.terms.len(), 1);
}

#[test]
fn test_is_sparse() {
    let computer = MultivariateGcdComputer::new(GcdConfig::default());

    // Create a sparse polynomial: 2 terms in 3 variables with degree 2
    // max_terms = (2+1)^3 = 27, density = 2/27 ≈ 0.074 < 0.5
    let mut mono_x2 = Monomial::default();
    mono_x2.insert(0, 2); // x^2

    let mut mono_z2 = Monomial::default();
    mono_z2.insert(2, 2); // z^2

    let sparse = MultivariatePolynomial {
        terms: vec![
            Term {
                coefficient: BigRational::one(),
                monomial: mono_x2,
            },
            Term {
                coefficient: BigRational::one(),
                monomial: mono_z2,
            },
        ],
        num_vars: 3,
    };

    assert!(computer.is_sparse(&sparse));
}

#[test]
fn test_univariate_gcd_simple() {
    let computer = MultivariateGcdComputer::new(GcdConfig::default());

    // gcd(x^2 - 1, x - 1) = x - 1
    let f = vec![
        BigRational::one(),  // x^2
        BigRational::zero(), // x
        -BigRational::one(), // constant
    ];
    let g = vec![
        BigRational::one(),  // x
        -BigRational::one(), // constant
    ];

    let result = computer
        .univariate_gcd(&f, &g)
        .expect("test operation should succeed");
    assert!(!result.is_empty());
}

#[test]
fn test_poly_rem() {
    let dividend = vec![
        BigRational::one(), // x^2
        BigRational::zero(),
        -BigRational::one(),
    ];
    let divisor = vec![
        BigRational::one(), // x
        -BigRational::one(),
    ];

    let result = MultivariateGcdComputer::poly_rem(&dividend, &divisor)
        .expect("test operation should succeed");
    // Should get zero remainder (x^2 - 1 = (x+1)(x-1))
    assert!(MultivariateGcdComputer::is_zero_poly(&result));
}

#[test]
fn test_make_monic() {
    let poly = vec![
        BigRational::from_integer(BigInt::from(2)),
        BigRational::from_integer(BigInt::from(4)),
    ];

    let monic = MultivariateGcdComputer::make_monic(poly);
    assert_eq!(monic[0], BigRational::one());
    assert_eq!(monic[1], BigRational::from_integer(BigInt::from(2)));
}

#[test]
fn test_mod_inverse() {
    let computer = MultivariateGcdComputer::new(GcdConfig::default());

    let inv = computer
        .mod_inverse(3, 7)
        .expect("test operation should succeed");
    assert_eq!((3 * inv) % 7, 1);
}

#[test]
fn test_extended_gcd() {
    let computer = MultivariateGcdComputer::new(GcdConfig::default());

    let (g, x, y) = computer.extended_gcd(35, 15);
    assert_eq!(g, 5);
    assert_eq!(35 * x + 15 * y, g);
}

#[test]
fn test_rational_mod() {
    let computer = MultivariateGcdComputer::new(GcdConfig::default());

    let num = BigInt::from(7);
    let den = BigInt::from(3);
    let prime = 11;

    let result = computer
        .rational_mod(&num, &den, prime)
        .expect("test operation should succeed");
    // 7/3 mod 11 = 7 * 4 mod 11 = 28 mod 11 = 6
    assert_eq!(result, 6);
}

#[test]
fn test_polynomial_degree() {
    let mut monomial = Monomial::default();
    monomial.insert(0, 2);
    monomial.insert(1, 3);

    let poly = MultivariatePolynomial {
        terms: vec![Term {
            coefficient: BigRational::one(),
            monomial,
        }],
        num_vars: 2,
    };

    assert_eq!(poly.total_degree(), 5);
    assert_eq!(poly.degree(0), 2);
    assert_eq!(poly.degree(1), 3);
}
