//! `tests`: tests for `syzygy`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;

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
