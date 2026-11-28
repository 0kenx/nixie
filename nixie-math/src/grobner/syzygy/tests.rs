//! `tests`: tests for `syzygy`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;

#[test]
fn test_syzygy_computer() {
    let computer = SyzygyComputer::new();
    assert_eq!(computer.stats.pairs_generated, 0);
}

#[test]
fn test_critical_pair_ordering() {
    let pair1 = CriticalPair {
        i: 0,
        j: 1,
        lcm: Monomial::unit(),
        priority: -5,
        sugar: 3,
    };

    let pair2 = CriticalPair {
        i: 0,
        j: 2,
        lcm: Monomial::unit(),
        priority: -3,
        sugar: 2,
    };

    // Higher priority (less negative) comes first
    assert!(pair2 > pair1);
}

#[test]
fn test_monomial_lcm() {
    let m1 = Monomial::unit();
    let m2 = Monomial::unit();

    let lcm = SyzygyComputer::monomial_lcm(&m1, &m2);
    assert_eq!(lcm.total_degree(), 0);
}

#[test]
fn test_relatively_prime() {
    let m1 = Monomial::unit();
    let m2 = Monomial::unit();

    assert!(SyzygyComputer::are_relatively_prime(&m1, &m2));
}

#[test]
fn test_syzygy_creation() {
    let mut computer = SyzygyComputer::new();

    let f1 = Polynomial::zero();
    let f2 = Polynomial::zero();

    let syzygy = computer.create_syzygy(0, 1, &f1, &f2);
    assert_eq!(syzygy.degree, 0);
}
