//! `tests`: tests for `buchberger_enhanced`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;

fn make_monomial(vars: &[(usize, usize)]) -> Monomial {
    vars.iter().copied().collect()
}

#[test]
fn test_buchberger_creation() {
    let config = BuchbergerConfig::default();
    let buchberger = EnhancedBuchberger::new(config);
    assert_eq!(buchberger.stats.s_polynomials_computed, 0);
}

#[test]
fn test_monomial_lcm() {
    let buchberger = EnhancedBuchberger::new(BuchbergerConfig::default());

    let m1 = make_monomial(&[(0, 2), (1, 3)]);
    let m2 = make_monomial(&[(0, 1), (1, 4), (2, 1)]);

    let lcm = buchberger.monomial_lcm(&m1, &m2);

    assert_eq!(lcm.get(&0), Some(&2));
    assert_eq!(lcm.get(&1), Some(&4));
    assert_eq!(lcm.get(&2), Some(&1));
}

#[test]
fn test_monomial_product() {
    let buchberger = EnhancedBuchberger::new(BuchbergerConfig::default());

    let m1 = make_monomial(&[(0, 2), (1, 3)]);
    let m2 = make_monomial(&[(0, 1), (2, 1)]);

    let product = buchberger.monomial_product(&m1, &m2);

    assert_eq!(product.get(&0), Some(&3));
    assert_eq!(product.get(&1), Some(&3));
    assert_eq!(product.get(&2), Some(&1));
}

#[test]
fn test_monomial_divides() {
    let buchberger = EnhancedBuchberger::new(BuchbergerConfig::default());

    let divisor = make_monomial(&[(0, 2), (1, 1)]);
    let dividend = make_monomial(&[(0, 3), (1, 2), (2, 1)]);

    assert!(buchberger.monomial_divides(&divisor, &dividend));

    let non_divisor = make_monomial(&[(0, 4)]);
    assert!(!buchberger.monomial_divides(&non_divisor, &dividend));
}

#[test]
fn test_monomial_quotient() {
    let buchberger = EnhancedBuchberger::new(BuchbergerConfig::default());

    let dividend = make_monomial(&[(0, 3), (1, 2)]);
    let divisor = make_monomial(&[(0, 1), (1, 1)]);

    let quotient = buchberger
        .monomial_quotient(&dividend, &divisor)
        .expect("test operation should succeed");

    assert_eq!(quotient.get(&0), Some(&2));
    assert_eq!(quotient.get(&1), Some(&1));
}

#[test]
fn test_monomial_degree() {
    let buchberger = EnhancedBuchberger::new(BuchbergerConfig::default());

    let m = make_monomial(&[(0, 2), (1, 3), (2, 1)]);
    assert_eq!(buchberger.monomial_degree(&m), 6);
}

#[test]
fn test_critical_pair_ordering() {
    let p1 = CriticalPair {
        i: 0,
        j: 1,
        lcm: Monomial::default(),
        degree: 3,
        sugar: 5,
    };

    let p2 = CriticalPair {
        i: 0,
        j: 2,
        lcm: Monomial::default(),
        degree: 2,
        sugar: 4,
    };

    // Lower sugar should be better (higher priority)
    assert!(p2 > p1);
}

#[test]
fn test_product_criterion_detection() {
    let config = BuchbergerConfig {
        use_product_criterion: true,
        ..Default::default()
    };
    let buchberger = EnhancedBuchberger::new(config);

    let m1 = make_monomial(&[(0, 2)]);
    let m2 = make_monomial(&[(1, 3)]);

    let lcm = buchberger.monomial_lcm(&m1, &m2);
    let product = buchberger.monomial_product(&m1, &m2);

    // Coprime monomials: LCM should equal product
    assert!(buchberger.monomial_equal(&lcm, &product));
}

#[test]
fn test_empty_polynomial() {
    let buchberger = EnhancedBuchberger::new(BuchbergerConfig::default());

    let empty = Polynomial { terms: vec![] };
    assert!(buchberger.is_zero(&empty));
}
