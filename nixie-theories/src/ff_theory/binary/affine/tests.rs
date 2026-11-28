//! `tests`: tests for `affine`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;

#[test]
fn all_three_row_binary_systems_through_three_columns() {
    for bits in 0..=3 {
        let bound = 1u32 << (bits + 1);
        for a in 0..bound {
            for b in 0..bound {
                for c in 0..bound {
                    let original = [a, b, c];
                    let expected = (0..1u32 << bits).find(|&x| {
                        original
                            .iter()
                            .all(|&r| (r & x).count_ones() & 1 == r >> bits)
                    });
                    let mut rows = vec![0; bits];
                    let mut budget = 100;
                    let consistent = original
                        .iter()
                        .all(|&r| insert(&mut rows, r, &mut budget).is_ok_and(|v| v));
                    assert_eq!(consistent, expected.is_some());
                    if consistent {
                        assert_eq!(solve(&rows, &mut budget).ok(), expected);
                    }
                }
            }
        }
    }
}

#[test]
fn affine_translation_matches_every_tiny_assignment() {
    for polynomial in [7u32, 11, 13, 19] {
        let mut manager = TermManager::new();
        let sort = manager.sorts.binary_field(polynomial.into()).unwrap();
        let field = manager.sorts.get(sort).unwrap().finite_field().unwrap();
        let x = manager.mk_var("x", sort);
        let y = manager.mk_var("y", sort);
        let two = manager.mk_ff_const(field, 2.into()).unwrap();
        let sum = manager.mk_ff_add([x, y, two]).unwrap();
        let square = manager.mk_ff_mul([sum, sum]).unwrap();
        let fourth = manager.mk_ff_mul([two, x, x, x, x]).unwrap();
        let scaled = manager.mk_ff_mul([two, square]).unwrap();
        let neg = manager.mk_ff_neg(scaled).unwrap();
        let bitsum = manager.mk_ff_bitsum([neg, fourth]).unwrap();
        let nonlinear = manager.mk_ff_mul([x, y]).unwrap();
        let binary = manager.sorts.field_desc(field).unwrap().binary().unwrap();
        let degree = binary.degree() as usize;
        let vars = [x, y];
        let mut encoder = Encoder {
            manager: &manager,
            field,
            binary,
            vars: &vars,
            columns: 2 * degree + 1,
            cache: FxHashMap::default(),
        };
        for term in [sum, square, fourth, scaled, neg, bitsum] {
            let map = encoder.encode(term, &mut 1_000_000).ok().unwrap();
            for a in 0..1u32 << degree {
                for b in 0..1u32 << degree {
                    let input = a | (b << degree);
                    let value = map[1..].iter().enumerate().fold(map[0], |acc, (i, &c)| {
                        if input & (1 << i) != 0 { acc ^ c } else { acc }
                    });
                    // The core evaluator uses independent coefficient convolution.
                    let mut model = nixie_core::ast::Model::new();
                    model.assign_ff(x, a.into(), field);
                    model.assign_ff(y, b.into(), field);
                    let mut evaluator = nixie_core::ast::CachedEvaluator::new(&manager, &model);
                    assert_eq!(
                        evaluator.eval(term),
                        Some(nixie_core::ast::ModelValue::FiniteField {
                            value: value.into(),
                            field
                        })
                    );
                }
            }
        }
        assert!(matches!(
            encoder.encode(nonlinear, &mut 1_000_000),
            Err(Stop::Unsupported)
        ));
        assert!(matches!(encoder.encode(sum, &mut 0), Err(Stop::Budget)));
    }
}
