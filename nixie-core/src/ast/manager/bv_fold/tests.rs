//! `tests`: tests for `bv_fold`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;

/// Widths exercised throughout: 4 and 8 are multiples of four (hex
/// literals), 5 is not (binary literals), 16/32 cover the wider sorts.
const WIDTHS: [u32; 5] = [4, 5, 8, 16, 32];

fn big(value: i64) -> BigInt {
    BigInt::from(value)
}

#[test]
fn test_bv_wrap_unsigned_normalizes_into_range() {
    assert_eq!(bv_wrap_unsigned(&big(-1), 8), big(255));
    assert_eq!(bv_wrap_unsigned(&big(256), 8), big(0));
    assert_eq!(bv_wrap_unsigned(&big(-1), 5), big(31));
    assert_eq!(bv_wrap_unsigned(&big(37), 5), big(5));
    assert_eq!(bv_wrap_unsigned(&big(7), 0), big(0));
    for width in WIDTHS {
        let bound = BigInt::from(1u8) << width as usize;
        for raw in [-9i64, -1, 0, 1, 7, 1000] {
            let wrapped = bv_wrap_unsigned(&big(raw), width);
            assert!(wrapped >= BigInt::ZERO && wrapped < bound);
        }
    }
}

/// Regression (9953e791): the in-range fast paths (keyed on the
/// magnitude's `bits() <= width`) must agree with the modulus slow
/// path on every boundary – the identity that made the fast paths
/// landable as pure-perf.  Straddles `bits() == width-1 / width /
/// width+1` (via 2^(w-1) and 2^w offsets), zero, and the negative
/// mirrors (whose fast path is the one-add form).
#[test]
fn test_bv_wrap_fast_paths_match_slow_path_on_boundaries() {
    let reference = |value: &BigInt, width: u32| -> BigInt {
        if width == 0 {
            return BigInt::ZERO;
        }
        let modulus = BigInt::from(1u8) << width as usize;
        let mut wrapped = value % &modulus;
        if wrapped < BigInt::ZERO {
            wrapped += &modulus;
        }
        wrapped
    };
    for &width in &WIDTHS {
        let base = BigInt::from(1u8) << (width - 1) as usize;
        for delta in [-2i64, -1, 0, 1, 2] {
            let d = BigInt::from(delta);
            for v in [
                &base + &d,
                &base * 2 + &d,
                -&base + &d,
                -(&base * &BigInt::from(2u8)) + &d,
                BigInt::ZERO,
            ] {
                assert_eq!(
                    bv_wrap_unsigned(&v, width),
                    reference(&v, width),
                    "width {width} value {v}"
                );
                assert_eq!(
                    bv_wrap_unsigned_owned(v.clone(), width),
                    reference(&v, width),
                    "owned width {width} value {v}"
                );
            }
        }
    }
}

/// The `to_signed` fast path (`bits() < width` is already-signed)
/// against the shift-compare slow path on the same boundaries.
#[test]
fn test_to_signed_fast_path_matches_slow_path_on_boundaries() {
    let reference = |value: &BigInt, width: u32| -> BigInt {
        if width == 0 {
            return BigInt::ZERO;
        }
        if *value >= (BigInt::from(1u8) << (width - 1) as usize) {
            value - (BigInt::from(1u8) << width as usize)
        } else {
            value.clone()
        }
    };
    for &width in &WIDTHS {
        let base = BigInt::from(1u8) << (width - 1) as usize;
        for delta in [-2i64, -1, 0, 1, 2] {
            let d = BigInt::from(delta);
            for v in [&base + &d, &base * 2 + &d, BigInt::ZERO] {
                assert_eq!(to_signed(&v, width), reference(&v, width));
            }
        }
    }
}

#[test]
fn test_to_signed_reinterprets_two_complement() {
    assert_eq!(to_signed(&big(255), 8), big(-1));
    assert_eq!(to_signed(&big(128), 8), big(-128));
    assert_eq!(to_signed(&big(127), 8), big(127));
    assert_eq!(to_signed(&big(16), 5), big(-16));
    assert_eq!(to_signed(&big(15), 5), big(15));
}

/// `BigInt`'s division must truncate towards zero and its remainder must
/// follow the dividend's sign – `bvsdiv` / `bvsrem` fold on that.
#[test]
fn test_bigint_division_truncates_towards_zero() {
    assert_eq!(big(-7) / big(2), big(-3));
    assert_eq!(big(7) / big(-2), big(-3));
    assert_eq!(big(-7) % big(2), big(-1));
    assert_eq!(big(7) % big(-2), big(1));
}

#[test]
fn test_arithmetic_wraps_modulo_two_to_the_width() {
    assert_eq!(bv_add(&big(14), &big(7), 4), big(5));
    assert_eq!(bv_sub(&big(3), &big(5), 4), big(14));
    assert_eq!(bv_mul(&big(6), &big(5), 5), big(30));
    assert_eq!(bv_mul(&big(200), &big(200), 8), big(64));
    // bvneg is lowered to `0 - t`, so it folds through bv_sub.
    assert_eq!(bv_sub(&BigInt::ZERO, &big(1), 8), big(255));
    assert_eq!(bv_sub(&BigInt::ZERO, &big(0), 8), big(0));
    assert_eq!(bv_not(&big(0b0011), 4), big(0b1100));
    assert_eq!(bv_not(&big(0), 5), big(31));
}

#[test]
fn test_bitwise_operations() {
    assert_eq!(bv_and(&big(0b1100), &big(0b1010), 4), big(0b1000));
    assert_eq!(bv_or(&big(0b1100), &big(0b1010), 4), big(0b1110));
    assert_eq!(bv_xor(&big(0b1100), &big(0b1010), 4), big(0b0110));
}

/// Shifting by `0`, `1`, `width - 1`, `width` and more than `width`.
#[test]
fn test_shifts_at_and_beyond_the_width() {
    for width in WIDTHS {
        let ones = all_ones(width);
        let one = BigInt::from(1u8);
        // Shift by zero is the identity for all three shifts.
        assert_eq!(bv_shl(&one, &BigInt::ZERO, width), one);
        assert_eq!(bv_lshr(&ones, &BigInt::ZERO, width), ones);
        assert_eq!(bv_ashr(&ones, &BigInt::ZERO, width), ones);
        // Shift by one.
        assert_eq!(bv_shl(&one, &one, width), big(2));
        assert_eq!(bv_lshr(&big(2), &one, width), one);
        // Shift by width - 1 leaves exactly the sign bit / lowest bit.
        let almost = BigInt::from(width - 1);
        assert_eq!(
            bv_shl(&one, &almost, width),
            BigInt::from(1u8) << (width - 1) as usize
        );
        assert_eq!(bv_lshr(&ones, &almost, width), one);
        // At or beyond the width: shl/lshr vanish, ashr saturates to the
        // sign bit.
        for amount in [BigInt::from(width), BigInt::from(width + 3), ones.clone()] {
            assert_eq!(bv_shl(&ones, &amount, width), BigInt::ZERO);
            assert_eq!(bv_lshr(&ones, &amount, width), BigInt::ZERO);
            assert_eq!(bv_ashr(&ones, &amount, width), ones);
            assert_eq!(bv_ashr(&BigInt::ZERO, &amount, width), BigInt::ZERO);
        }
    }
}

/// `bvashr` sign-extends; `bvlshr` zero-fills.  Values cross-checked
/// against z3 at width 4.
#[test]
fn test_ashr_sign_extends_where_lshr_zero_fills() {
    assert_eq!(bv_ashr(&big(0b1000), &big(1), 4), big(0b1100));
    assert_eq!(bv_lshr(&big(0b1000), &big(1), 4), big(0b0100));
    assert_eq!(bv_ashr(&big(0b1000), &big(3), 4), big(0b1111));
    assert_eq!(bv_ashr(&big(0b0100), &big(1), 4), big(0b0010));
    assert_eq!(bv_ashr(&big(0b10000), &big(2), 5), big(0b11100));
}

/// Every member of the division family at a zero divisor, cross-checked
/// against z3 4.15 at width 4 (`7` is positive, `9` is `-7`).
#[test]
fn test_division_family_at_zero_divisor() {
    let zero = BigInt::ZERO;
    // (bvudiv s 0) = all ones.
    for width in WIDTHS {
        assert_eq!(bv_udiv(&big(7), &zero, width), all_ones(width));
        // (bvurem s 0) = s.
        assert_eq!(bv_urem(&big(7), &zero, width), big(7));
        // (bvsrem s 0) = s, (bvsmod s 0) = s, for either sign.
        let negative = bv_sub(&BigInt::ZERO, &big(7), width);
        assert_eq!(bv_srem(&big(7), &zero, width), big(7));
        assert_eq!(bv_srem(&negative, &zero, width), negative);
        assert_eq!(bv_smod(&big(7), &zero, width), big(7));
        assert_eq!(bv_smod(&negative, &zero, width), negative);
        assert_eq!(bv_smod(&zero, &zero, width), zero);
        // (bvsdiv s 0) = -1 when s >= 0, 1 when s < 0.
        assert_eq!(bv_sdiv(&big(7), &zero, width), all_ones(width));
        assert_eq!(bv_sdiv(&zero, &zero, width), all_ones(width));
        assert_eq!(bv_sdiv(&negative, &zero, width), BigInt::from(1u8));
    }
}

/// Signed division / remainder / modulus with a non-zero divisor, with
/// the four sign combinations.  Values cross-checked against z3 4.15 at
/// width 4 (`0x9 = -7`, `0x8 = -8`, `0xf = -1`).
#[test]
fn test_signed_division_family() {
    assert_eq!(bv_sdiv(&big(0x9), &big(0x2), 4), big(0xd)); // -7 / 2 = -3
    assert_eq!(bv_srem(&big(0x9), &big(0x2), 4), big(0xf)); // -7 rem 2 = -1
    assert_eq!(bv_smod(&big(0x9), &big(0x2), 4), big(0x1)); // -7 mod 2 = 1
    assert_eq!(bv_smod(&big(0x2), &big(0x9), 4), big(0xb)); // 2 mod -7 = -5
    assert_eq!(bv_smod(&big(0x9), &big(0x7), 4), big(0x0)); // -7 mod 7 = 0
    assert_eq!(bv_sdiv(&big(0x2), &big(0x9), 4), big(0x0)); // 2 / -7 = 0
    assert_eq!(bv_srem(&big(0x2), &big(0x9), 4), big(0x2)); // 2 rem -7 = 2
    assert_eq!(bv_sdiv(&big(0x2), &big(0x8), 4), big(0x0)); // 2 / -8 = 0
    assert_eq!(bv_smod(&big(0x9), &big(0xe), 4), big(0xf)); // -7 mod -2 = -1
    assert_eq!(bv_udiv(&big(0x9), &big(0x2), 4), big(0x4)); // 9 / 2 = 4
    assert_eq!(bv_urem(&big(0x9), &big(0x2), 4), big(0x1)); // 9 rem 2 = 1
}

#[test]
fn test_concat_and_extract() {
    assert_eq!(bv_concat(&big(0xa), &big(0xb), 4), big(0xab));
    assert_eq!(bv_concat(&big(0b101), &big(0b11), 2), big(0b10111));
    assert_eq!(bv_extract(&big(0xab), 3, 0), big(0xb));
    assert_eq!(bv_extract(&big(0xab), 7, 4), big(0xa));
    assert_eq!(bv_extract(&big(0xab), 7, 0), big(0xab));
    assert_eq!(bv_extract(&big(0b10110), 4, 4), big(1));
    assert_eq!(bv_extract(&big(0b10110), 0, 0), big(0));
}
