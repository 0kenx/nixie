//! `tests`: tests for `affine`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;
use num_bigint::BigInt;

fn rat(numer: i64, denom: i64) -> Rat {
    Rat::new(BigInt::from(numer), BigInt::from(denom))
}

#[test]
fn whole_partition_has_one_cell() {
    let part = Partition::whole();
    assert_eq!(part.len(), 1);
    assert_eq!(part.probe(0), Some((rat(0, 1), false)));
    assert_eq!(part.probe(1), None);
}

#[test]
fn cells_alternate_interval_and_point() {
    let part = Partition::from_points(vec![rat(0, 1), rat(10, 1)]);
    assert_eq!(part.len(), 5);
    assert_eq!(part.probe(0), Some((rat(-1, 1), false)));
    assert_eq!(part.probe(1), Some((rat(0, 1), true)));
    assert_eq!(part.probe(2), Some((rat(5, 1), false)));
    assert_eq!(part.probe(3), Some((rat(10, 1), true)));
    assert_eq!(part.probe(4), Some((rat(11, 1), false)));
}

#[test]
fn interior_probes_are_never_cuts() {
    let part = Partition::from_points(vec![rat(-3, 2), rat(1, 3), rat(7, 5)]);
    for index in (0..part.len()).step_by(2) {
        let (point, is_point) = part.probe(index).expect("cell exists");
        assert!(!is_point);
        assert!(!part.cuts().contains(&point), "interior probe hit a cut");
        assert!(part.strictly_inside(index, &point));
    }
}

#[test]
fn refine_preserves_values_pointwise() {
    let coarse = Partition::from_points(vec![rat(0, 1)]);
    let value = Piecewise::new(coarse, vec![1i32, 2, 3]).expect("well formed");
    let finer = Partition::from_points(vec![rat(-1, 1), rat(0, 1), rat(5, 1)]);
    let refined = value.refine(&finer).expect("refinement");
    // (-inf,-1) -1 (-1,0) all sit in the coarse cell (-inf,0) -> 1
    assert_eq!(refined.cells()[0], 1);
    assert_eq!(refined.cells()[1], 1);
    assert_eq!(refined.cells()[2], 1);
    // {0} is the coarse point cell -> 2
    assert_eq!(refined.cells()[3], 2);
    // everything above 0 is the coarse cell (0,inf) -> 3
    assert_eq!(refined.cells()[4], 3);
    assert_eq!(refined.cells()[5], 3);
    assert_eq!(refined.cells()[6], 3);
}

#[test]
fn align_puts_both_sides_on_one_partition() {
    let left = Piecewise::new(Partition::from_points(vec![rat(1, 1)]), vec![10i32, 20, 30])
        .expect("well formed");
    let right = Piecewise::new(Partition::from_points(vec![rat(2, 1)]), vec![7i32, 8, 9])
        .expect("well formed");
    let (l, r) = align(&left, &right).expect("aligned");
    assert_eq!(l.partition(), r.partition());
    assert_eq!(l.cells().len(), 5);
}

#[test]
fn affine_composition_matches_pointwise_evaluation() {
    let outer = Affine {
        a: rat(2, 1),
        b: rat(1, 1),
    };
    let inner = Affine {
        a: rat(3, 1),
        b: rat(-4, 1),
    };
    let composed = outer.compose(&inner);
    for k in -3..4 {
        let x = rat(k, 1);
        assert_eq!(composed.eval(&x), outer.eval(&inner.eval(&x)));
    }
}

#[test]
fn affine_mul_declines_quadratics() {
    let x = Affine::identity();
    assert!(x.mul(&x).is_none());
    assert!(x.mul(&Affine::constant(rat(3, 1))).is_some());
}

#[test]
fn affine_root_is_exact() {
    let form = Affine {
        a: rat(2, 1),
        b: rat(-7, 1),
    };
    let root = form.root().expect("non-constant");
    assert_eq!(root, rat(7, 2));
    assert!(form.eval(&root).is_zero());
    assert!(Affine::constant(rat(5, 1)).root().is_none());
}
