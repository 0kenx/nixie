//! `conv_tests`: tests for `fold`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;

fn rt(v: i64, eb: u32, sb: u32, rm: RoundingMode) -> u64 {
    let r = BigRational::new(BigInt::from(v), BigInt::from(1));
    let out = rational_to_fp(&r, eb, sb, rm).expect("supported format");
    ((out.sign as u64) << 63) | (out.exponent << (sb as u64 - 1)) | out.significand
}

#[test]
fn integer_values_convert_to_their_f64_bits() {
    for v in [
        1i64,
        2,
        3,
        89524,
        10296802,
        -377501520,
        15662990103417,
        (1 << 53) - 1,
    ] {
        let bits = rt(v, 11, 53, RoundingMode::RNE);
        let expected = v as f64;
        let eb = (bits >> 52) & 0x7ff;
        let frac = bits & ((1u64 << 52) - 1);
        let _ = (eb, frac, expected);
        assert_eq!(
            bits,
            expected.to_bits(),
            "conversion of {v} produced wrong bits"
        );
    }
}
