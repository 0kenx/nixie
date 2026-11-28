//! `tests`: tests for `simd_ops`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;

fn make_words(val: u64, n: usize) -> Vec<u64> {
    vec![val; n]
}

#[test]
fn test_bv_and_words_basic() {
    let a = make_words(0xFF00_FF00_FF00_FF00, 4);
    let b = make_words(0x0F0F_0F0F_0F0F_0F0F, 4);
    let mut out = vec![0u64; 4];
    bv_and_words(&a, &b, &mut out);
    assert!(out.iter().all(|&w| w == 0x0F00_0F00_0F00_0F00));
}

#[test]
fn test_bv_or_words_basic() {
    let a = make_words(0xFF00_FF00_FF00_FF00, 4);
    let b = make_words(0x0F0F_0F0F_0F0F_0F0F, 4);
    let mut out = vec![0u64; 4];
    bv_or_words(&a, &b, &mut out);
    assert!(out.iter().all(|&w| w == 0xFF0F_FF0F_FF0F_FF0F));
}

#[test]
fn test_bv_xor_words_basic() {
    let a = make_words(0xAAAA_AAAA_AAAA_AAAA, 4);
    let b = make_words(0x5555_5555_5555_5555, 4);
    let mut out = vec![0u64; 4];
    bv_xor_words(&a, &b, &mut out);
    assert!(out.iter().all(|&w| w == u64::MAX));
}

#[test]
fn test_bv_not_words_basic() {
    let a = make_words(0x0000_0000_0000_0000, 4);
    let mut out = vec![0u64; 4];
    bv_not_words(&a, &mut out);
    assert!(out.iter().all(|&w| w == u64::MAX));
}

#[test]
fn test_bv_count_ones_all_set() {
    let a = make_words(u64::MAX, 4); // 4 * 64 = 256 bits set
    assert_eq!(bv_count_ones(&a), 256);
}

#[test]
fn test_bv_count_ones_empty() {
    assert_eq!(bv_count_ones(&[]), 0);
}

#[test]
fn test_bv_count_ones_partial() {
    // 3 words (not a multiple of 4) to exercise the remainder path
    let a = vec![u64::MAX, 0x0F0F_0F0F_0F0F_0F0F, 0x0000_0000_FFFF_FFFF];
    let expected = 64u32 + 32u32 + 32u32;
    assert_eq!(bv_count_ones(&a), expected);
}

#[test]
fn test_bv_eq_words_equal() {
    let a = make_words(0xDEAD_BEEF_CAFE_BABE, 8);
    let b = make_words(0xDEAD_BEEF_CAFE_BABE, 8);
    assert!(bv_eq_words(&a, &b));
}

#[test]
fn test_bv_eq_words_not_equal() {
    let a = make_words(0xDEAD_BEEF_CAFE_BABE, 8);
    let mut b = make_words(0xDEAD_BEEF_CAFE_BABE, 8);
    b[5] = 0xFFFF_FFFF_FFFF_FFFF;
    assert!(!bv_eq_words(&a, &b));
}

#[test]
fn test_bv_and_not_words() {
    // a & !b: clear bits in a that are set in b
    let a = vec![0xFF; 1];
    let b = vec![0x0F; 1];
    let mut out = vec![0u64; 1];
    bv_and_not_words(&a, &b, &mut out);
    // 0xFF & !0x0F = 0xFF & 0xF0 = 0xF0
    assert_eq!(out[0], 0xF0);
}

#[test]
fn test_bv_is_zero() {
    let a = vec![0u64; 5];
    assert!(bv_is_zero(&a));
    let mut b = vec![0u64; 5];
    b[4] = 1;
    assert!(!bv_is_zero(&b));
}

#[test]
fn test_remainder_path_single_word() {
    // n = 1 → chunks = 0, remainder = 1: exercises only the scalar path
    let a = [0xABCD_EF01_2345_6789u64];
    let b = [0x1111_1111_1111_1111u64];
    let mut out = [0u64; 1];
    bv_and_words(&a, &b, &mut out);
    assert_eq!(out[0], a[0] & b[0]);
}

#[test]
fn test_remainder_path_five_words() {
    // n = 5 → chunks = 1, remainder = 1
    let a = vec![u64::MAX; 5];
    let b = vec![0x5555_5555_5555_5555u64; 5];
    let mut out = vec![0u64; 5];
    bv_xor_words(&a, &b, &mut out);
    assert!(out.iter().all(|&w| w == 0xAAAA_AAAA_AAAA_AAAA));
}
