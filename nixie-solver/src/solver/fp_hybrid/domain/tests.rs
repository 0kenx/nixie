//! `tests`: tests for `domain`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;
#[test]
fn class_transfer_contains_every_tiny_arithmetic_result() {
    let f = FpFormat::new(2, 3);
    let bound = 1u64 << f.width();
    for a in 0..bound {
        for b in 0..bound {
            let av = decode(BigUint::from(a), f).expect("a");
            let bv = decode(BigUint::from(b), f).expect("b");
            let ca = classes(class(av)).next().expect("class a");
            let cb = classes(class(bv)).next().expect("class b");
            for rm in RoundingMode::ALL {
                for op in [Arithmetic::Add, Arithmetic::Sub, Arithmetic::Mul] {
                    let result = arithmetic(op, rm, av, bv).expect("oracle");
                    assert_ne!(
                        transfer(op, rm, ca, cb) & class(result),
                        0,
                        "{op:?} {rm:?} {av:?} {bv:?} -> {result:?}"
                    );
                }
            }
        }
    }
}
