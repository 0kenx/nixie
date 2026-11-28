//! `rational_value_tests`: tests for `fold`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;

#[test]
fn rounding_carry_rebiases_the_exponent() {
    let r = BigRational::new(BigInt::from(31), BigInt::from(16));
    let value = rational_to_fp(&r, 3, 4, RoundingMode::RNE).expect("supported");
    assert_eq!(
        value,
        FpValue {
            sign: false,
            exponent: 4,
            significand: 0,
            format: FpFormat::new(3, 4)
        }
    );
    // Carry into an exponent below zero must still produce a positive
    // biased exponent field, rather than wrapping the signed exponent.
    let r = r / BigRational::from(BigInt::from(16));
    let value = rational_to_fp(&r, 5, 4, RoundingMode::RNE).expect("supported");
    assert_eq!(value.exponent, 12);
    assert_eq!(value.significand, 0);
}

#[test]
fn overflow_saturation_uses_the_full_exponent_field() {
    let f = FpFormat::new(3, 4);
    for negative in [false, true] {
        for rm in RoundingMode::ALL {
            let r = BigRational::from(BigInt::from(if negative { -16 } else { 16 }));
            let value = rational_to_fp(&r, 3, 4, rm).expect("supported");
            let inward = rm == RoundingMode::RTZ
                || (negative && rm == RoundingMode::RTP)
                || (!negative && rm == RoundingMode::RTN);
            let expected = if inward {
                FpValue {
                    sign: negative,
                    exponent: 6,
                    significand: 7,
                    format: f,
                }
            } else {
                FpValue {
                    sign: negative,
                    exponent: 7,
                    significand: 0,
                    format: f,
                }
            };
            assert_eq!(value, expected, "{rm:?} sign {negative}");
        }
    }
}

#[test]
fn rational_rounding_rejects_unrepresentable_formats() {
    let r = BigRational::from(BigInt::from(1));
    for (e, p) in [(0, 0), (1, 53), (11, 1), (15, 113), (64, 64)] {
        assert!(rational_to_fp(&r, e, p, RoundingMode::RNE).is_none());
    }
}

#[test]
fn subnormal_scale_and_signed_zero_are_exact() {
    let f = FpFormat::FLOAT64;
    let v = FpValue {
        sign: false,
        exponent: 0,
        significand: 1,
        format: f,
    };
    let unit = BigRational::new(BigInt::from(1), BigInt::from(1) << 1074usize);
    assert_eq!(fp_value_rational(&v), Some(unit.clone()));
    assert_eq!(fp_value_rational(&FpValue { sign: true, ..v }), Some(-unit));
    assert_eq!(
        fp_value_rational(&FpValue::pos_zero(f)),
        Some(BigRational::zero())
    );
    assert_eq!(
        fp_value_rational(&FpValue::neg_zero(f)),
        Some(BigRational::zero())
    );
}

#[test]
fn subnormal_integer_rounding_checks_every_mode_and_sign() {
    let v = FpValue {
        sign: false,
        exponent: 0,
        significand: 1,
        format: FpFormat::FLOAT64,
    };
    for rm in RoundingMode::ALL {
        assert_eq!(
            fp_value_rounded_to_integer(&v, rm),
            Some(BigInt::from(u8::from(rm == RoundingMode::RTP)))
        );
        let n = FpValue { sign: true, ..v };
        assert_eq!(
            fp_value_rounded_to_integer(&n, rm),
            Some(BigInt::from(-i8::from(rm == RoundingMode::RTN)))
        );
    }
}

#[test]
fn invalid_fields_and_nonfinite_values_decline() {
    assert!(fp_value_rational(&FpValue::nan(FpFormat::FLOAT64)).is_none());
    assert!(
        fp_value_rational(&FpValue {
            sign: false,
            exponent: 0,
            significand: 8,
            format: FpFormat::new(3, 4)
        })
        .is_none()
    );
    assert!(
        fp_value_rational(&FpValue {
            sign: false,
            exponent: 8,
            significand: 0,
            format: FpFormat::new(3, 4)
        })
        .is_none()
    );
    assert!(
        fp_value_rational(&FpValue {
            sign: false,
            exponent: 0,
            significand: 0,
            format: FpFormat::new(0, 0)
        })
        .is_none()
    );
}
