//! Helper functions for LIA solver

/// Compute GCD of two integers using Euclidean algorithm
pub(super) fn gcd(a: i64, b: i64) -> i64 {
    let mut a = a.abs();
    let mut b = b.abs();

    while b != 0 {
        let temp = b;
        b = a % b;
        a = temp;
    }

    a
}
