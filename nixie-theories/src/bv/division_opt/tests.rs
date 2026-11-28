//! `tests`: tests for `division_opt`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;

#[test]
fn test_is_power_of_two() {
    assert!(DivisionOptimizer::is_power_of_two(1));
    assert!(DivisionOptimizer::is_power_of_two(2));
    assert!(DivisionOptimizer::is_power_of_two(4));
    assert!(DivisionOptimizer::is_power_of_two(8));
    assert!(!DivisionOptimizer::is_power_of_two(0));
    assert!(!DivisionOptimizer::is_power_of_two(3));
    assert!(!DivisionOptimizer::is_power_of_two(5));
}

#[test]
fn test_log2_power_of_two() {
    assert_eq!(DivisionOptimizer::log2_power_of_two(1), Some(0));
    assert_eq!(DivisionOptimizer::log2_power_of_two(2), Some(1));
    assert_eq!(DivisionOptimizer::log2_power_of_two(4), Some(2));
    assert_eq!(DivisionOptimizer::log2_power_of_two(8), Some(3));
    assert_eq!(DivisionOptimizer::log2_power_of_two(3), None);
}

#[test]
fn test_barrett_params() {
    let params = BarrettParams::new(7, 8).expect("test operation should succeed");
    assert_eq!(params.divisor, 7);

    // Test division
    assert_eq!(params.divide(14), 2);
    assert_eq!(params.divide(20), 2);
    assert_eq!(params.divide(21), 3);

    // Test modulo
    assert_eq!(params.modulo(14), 0);
    assert_eq!(params.modulo(15), 1);
    assert_eq!(params.modulo(20), 6);
}

#[test]
fn test_montgomery_params() {
    let params = MontgomeryParams::new(7, 8).expect("test operation should succeed");
    assert_eq!(params.modulus, 7);

    // Test conversion to/from Montgomery form
    let a = 5;
    let a_mont = params.to_montgomery(a);
    let a_back = params.from_montgomery(a_mont);
    assert_eq!(a_back, a % 7);

    // Test Montgomery multiplication
    let a = 3;
    let b = 4;
    let a_mont = params.to_montgomery(a);
    let b_mont = params.to_montgomery(b);
    let c_mont = params.montgomery_mul(a_mont, b_mont);
    let c = params.from_montgomery(c_mont);
    assert_eq!(c, (a * b) % 7);
}

#[test]
fn test_montgomery_mod_exp() {
    let params = MontgomeryParams::new(11, 8).expect("test operation should succeed");

    // 2^3 mod 11 = 8
    assert_eq!(params.mod_exp(2, 3), 8);

    // 3^4 mod 11 = 81 mod 11 = 4
    assert_eq!(params.mod_exp(3, 4), 4);

    // 5^2 mod 11 = 25 mod 11 = 3
    assert_eq!(params.mod_exp(5, 2), 3);
}

#[test]
fn test_division_optimizer() {
    let mut opt = DivisionOptimizer::new(DivisionConfig::default());
    let mut aig = AigCircuit::new();

    let dividend = aig.constant_bitvector(20, 8);

    // Division by power of 2
    let result = opt.optimize_udiv_const(&dividend, 4, &mut aig);
    assert_eq!(result.len(), 8);
    assert_eq!(opt.stats().power_of_two_opts, 1);

    // Division by 1
    let result = opt.optimize_udiv_const(&dividend, 1, &mut aig);
    assert_eq!(result.len(), 8);
}

#[test]
fn test_remainder_optimizer() {
    let mut opt = DivisionOptimizer::new(DivisionConfig::default());
    let mut aig = AigCircuit::new();

    let dividend = aig.constant_bitvector(23, 8);

    // Remainder by power of 2
    let result = opt.optimize_urem_const(&dividend, 8, &mut aig);
    assert_eq!(result.len(), 8);

    // Remainder by 1 should be 0
    let result = opt.optimize_urem_const(&dividend, 1, &mut aig);
    assert_eq!(result.len(), 8);
}

#[test]
fn test_barrett_division_correctness() {
    let params = BarrettParams::new(13, 16).expect("test operation should succeed");

    for dividend in 0..200 {
        let quotient = params.divide(dividend);
        let expected = dividend / 13;
        assert_eq!(quotient, expected, "Failed for dividend {}", dividend);

        let remainder = params.modulo(dividend);
        let expected_rem = dividend % 13;
        assert_eq!(remainder, expected_rem, "Failed remainder for {}", dividend);
    }
}

#[test]
fn test_montgomery_odd_modulus_only() {
    // Even modulus should fail
    assert!(MontgomeryParams::new(8, 8).is_none());
    assert!(MontgomeryParams::new(10, 8).is_none());

    // Odd modulus should succeed
    assert!(MontgomeryParams::new(7, 8).is_some());
    assert!(MontgomeryParams::new(9, 8).is_some());
    assert!(MontgomeryParams::new(11, 8).is_some());
}

#[test]
fn test_extended_gcd() {
    let (g, x, y) = MontgomeryParams::extended_gcd(7, 11);
    assert_eq!(g, 1);
    assert_eq!(7 * x + 11 * y, 1);

    let (g, x, y) = MontgomeryParams::extended_gcd(15, 28);
    assert_eq!(g, 1);
    assert_eq!(15 * x + 28 * y, 1);
}

#[test]
fn test_division_config_defaults() {
    let config = DivisionConfig::default();
    assert!(config.use_barrett);
    assert!(config.use_montgomery);
    assert!(config.optimize_power_of_two);
    assert_eq!(config.max_table_divisor, 16);
}

/// Barrett precomputation must refuse widths whose `2^(2*width)`
/// numerator does not exist in a `u128`.
///
/// `1u128 << (2 * width)` aborted in debug builds and produced a garbage
/// reciprocal in release ones from width 64 upward, so the parameters are
/// now honestly unavailable and the caller encodes the plain divider.
#[test]
fn barrett_params_none_for_wide_widths() {
    assert!(BarrettParams::new(7, 64).is_none());
    assert!(BarrettParams::new(7, 65).is_none());
    assert!(BarrettParams::new(7, 128).is_none());
    assert!(BarrettParams::new(7, 0).is_none());
    assert!(BarrettParams::new(0, 32).is_none());
    // The widest width that still has a reciprocal keeps working.
    assert!(BarrettParams::new(7, 63).is_some());
}

/// Barrett division stays exact at the widest supported width, including
/// for a dividend whose product with the reciprocal would overflow.
#[test]
fn barrett_divide_is_exact_at_max_width() {
    let params = BarrettParams::new(7, 63).expect("width 63 is supported");
    for dividend in [0u64, 1, 6, 7, 8, 1_000_003, u64::MAX] {
        assert_eq!(params.divide(dividend), dividend / 7, "dividend {dividend}");
        assert_eq!(params.modulo(dividend), dividend % 7, "dividend {dividend}");
    }
}

/// Montgomery precomputation must refuse widths whose `R = 2^width` does
/// not fit the `u64` inverse it needs.
#[test]
fn montgomery_params_none_for_wide_widths() {
    assert!(MontgomeryParams::new(7, 64).is_none());
    assert!(MontgomeryParams::new(7, 65).is_none());
    assert!(MontgomeryParams::new(7, 128).is_none());
    assert!(MontgomeryParams::new(7, 0).is_none());
    assert!(MontgomeryParams::new(7, 63).is_some());
}

/// Montgomery multiplication still round-trips at the widest supported
/// width, so the guard did not cost a working configuration.
#[test]
fn montgomery_round_trips_at_max_width() {
    let params = MontgomeryParams::new(11, 63).expect("width 63 is supported");
    let a_mont = params.to_montgomery(7);
    assert_eq!(params.from_montgomery(a_mont), 7);
}

/// The optimizer's cached-parameter accessors report the same absence
/// rather than aborting inside the cache-filling closure.
#[test]
fn optimizer_param_cache_reports_wide_widths_as_absent() {
    let mut opt = DivisionOptimizer::new(DivisionConfig::default());
    assert!(opt.get_barrett_params(7, 128).is_none());
    assert!(opt.get_montgomery_params(7, 128).is_none());
    assert!(opt.get_barrett_params(7, 32).is_some());
    assert!(opt.get_montgomery_params(7, 32).is_some());
}

/// Encoding a division at a width with no Barrett reciprocal must still
/// produce a circuit – the abort was inside `or_insert_with`, on a path
/// that only ever fell back to the standard divider anyway.
#[test]
fn encode_udiv_at_width_64_does_not_abort() {
    let mut opt = DivisionOptimizer::new(DivisionConfig::default());
    let mut aig = AigCircuit::new();
    let dividend = aig.constant_bitvector(100, 64);

    // Divisor above `max_table_divisor` and not a power of two: the Barrett
    // path, which is where the precomputation used to be forced.
    let result = opt.optimize_udiv_const(&dividend, 17, &mut aig);
    assert_eq!(result.len(), 64);

    let result = opt.optimize_urem_const(&dividend, 17, &mut aig);
    assert_eq!(result.len(), 64);
}

#[test]
fn test_division_stats() {
    let mut opt = DivisionOptimizer::new(DivisionConfig::default());
    let mut aig = AigCircuit::new();

    let dividend = aig.constant_bitvector(100, 8);

    opt.optimize_udiv_const(&dividend, 16, &mut aig);
    assert!(opt.stats().power_of_two_opts > 0);

    opt.optimize_udiv_const(&dividend, 1, &mut aig);
    assert!(opt.stats().divisions_optimized > 0);
}
