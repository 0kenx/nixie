use super::*;

fn var(i: u32) -> VarId {
    i
}

/// The first combination of the pair (the narrowest interval).
fn best_combination(u: &BoxedRow, v: &BoxedRow) -> Combination {
    rhombus_combinations(u, v)
        .into_iter()
        .next()
        .expect("a short combination")
}

/// Whether any short combination of the pair refutes the system.
fn refuted(u: &BoxedRow, v: &BoxedRow) -> bool {
    rhombus_combinations(u, v)
        .iter()
        .any(|comb| comb.is_refutation())
}

/// `lo ≤ k + c₁x + c₂y ≤ hi`.
fn row(c: [i64; 2], constant: i64, lo: i64, hi: i64) -> BoxedRow {
    BoxedRow {
        x: [var(0), var(1)],
        c,
        constant,
        lo,
        hi,
    }
}

/// The SMT-LIB tightrhombus shape: `a`, `b` the coefficients, the box
/// widths scaled with them.
fn rhombus(a: i64, b: i64, width: i64) -> (BoxedRow, BoxedRow) {
    (
        row([a, -(b + 1)], 0, 0, width - 1),
        row([a + 1, -b], 0, 1, width),
    )
}

#[test]
fn the_tight_rhombus_is_refuted_by_the_shortest_combination() {
    // 27300000000x − 24500000001y ∈ [0, 99999999] and
    // 27300000001x − 24500000000y ∈ [1, 100000000]:
    // 35·A + 39·B = 51800000001·(39x − 35y) ∈ [39, 7399999965] – no
    // multiple of 51800000001 in that interval.
    let (u, v) = rhombus(27_300_000_000, 24_500_000_000, 100_000_000);
    let comb = best_combination(&u, &v);
    assert_eq!((comb.m, comb.n), (35, 39));
    assert_eq!(comb.factor, 51_800_000_001);
    assert_eq!(comb.w, [39, -35]);
    assert_eq!((comb.ceil, comb.floor), (1, 0));
    assert!(comb.is_refutation());
}

#[test]
fn every_size_of_the_family_is_refuted() {
    // The SMT-LIB files at sizes 0–10: the coefficients are 273·s and
    // 245·s with s = 10^(size+1), the boxes `[0, s−1]` and `[1, s]`.  The
    // multipliers stay (35, 39) and, for the 283 family, (245, 283), and
    // the combination's interval [39, 74s − 35] never reaches its factor
    // 518s + 1.
    for size in 0..=10 {
        let s = 10i64.pow(size + 1);
        let (u, v) = rhombus(273 * s, 245 * s, s);
        assert!(refuted(&u, &v), "size {size}");
        let (u, v) = rhombus(283 * s, 245 * s, s);
        assert!(refuted(&u, &v), "size {size}, 283");
    }
    // At the sizes the solver could not close, the narrowest combination
    // is the canonical one.
    for size in 7..=10 {
        let s = 10i64.pow(size + 1);
        let (u, v) = rhombus(273 * s, 245 * s, s);
        assert_eq!(
            (best_combination(&u, &v).m, best_combination(&u, &v).n),
            (35, 39),
            "size {size}"
        );
        let (u, v) = rhombus(283 * s, 245 * s, s);
        assert_eq!(
            (best_combination(&u, &v).m, best_combination(&u, &v).n),
            (245, 283),
            "size {size}, 283"
        );
    }
}

#[test]
fn a_box_wider_than_the_factor_is_not_refuted() {
    // At the real scaling with the boxes a hundred times wider, the
    // combination's interval holds a multiple of its factor and the
    // system has room for an integer point: the pass claims nothing.
    let s = 10_000;
    let (u, v) = rhombus(273 * s, 245 * s, 100 * s);
    assert!(!refuted(&u, &v));
}

#[test]
fn a_rhombus_with_room_for_a_lattice_point_is_not_refuted() {
    // Widen the second box so the combination's interval reaches the next
    // multiple: 35·A + 39·B ∈ [39, 35·99999999 + 39·51800000002] holds
    // 51800000001·1, and the system has an integer point.
    let (u, v) = rhombus(27_300_000_000, 24_500_000_000, 100_000_000);
    let v = BoxedRow {
        hi: 51_800_000_002,
        ..v
    };
    assert!(!refuted(&u, &v));
}

#[test]
fn parallel_rows_have_no_combination() {
    let u = row([2, 3], 0, 0, 5);
    let v = row([4, 6], 1, -1, 1);
    assert!(rhombus_combinations(&u, &v).is_empty());
}

#[test]
fn the_variable_order_of_the_second_row_does_not_matter() {
    let (u, v) = rhombus(27_300_000_000, 24_500_000_000, 100_000_000);
    let swapped = BoxedRow {
        x: [v.x[1], v.x[0]],
        c: [v.c[1], v.c[0]],
        ..v.clone()
    };
    let comb = best_combination(&u, &swapped);
    assert_eq!((comb.m, comb.n), (35, 39));
    assert!(comb.is_refutation());
    // A row on other variables is not paired.
    let other = BoxedRow {
        x: [var(0), var(7)],
        ..v
    };
    assert!(rhombus_combinations(&u, &other).is_empty());
}

#[test]
fn ordinary_small_rows_gain_nothing() {
    // Unit-scale rows with a tiny determinant: the adjugate lattice is
    // (nearly) all of Z², its shortest vector is a unit vector, and the
    // combination is one row with factor 1 – no gain, as it should be.
    for (u, v) in [
        (row([1, -2], 0, 0, 1), row([3, -5], 0, 0, 1)),
        (row([1, 0], 0, 0, 1), row([0, 1], 0, 0, 1)),
        (row([2, 3], 1, -4, 7), row([5, 7], 2, 0, 9)),
    ] {
        assert!(!refuted(&u, &v), "{u:?} {v:?}");
    }
}

#[test]
fn a_constant_in_the_row_shifts_the_interval() {
    // slack_u = −7 + u·x ∈ [0, 99999999] puts u·x ∈ [7, …] and
    // slack_v = 3 + v·x ∈ [1, 100000000] puts v·x ∈ [−2, …], so the
    // combination's row lies in [35·7 + 39·(−2), 35·99999992 + 39·99999997]
    // = [157, 7399999809]: no multiple of det – refuted; with the
    // constants the other way the interval would hold 0 and it would not.
    let u = row([27_300_000_000, -(24_500_000_000 + 1)], -7, 0, 99_999_999);
    let v = row([27_300_000_000 + 1, -24_500_000_000], 3, 1, 100_000_000);
    let comb = best_combination(&u, &v);
    assert_eq!(comb.constant_shift(), 35 * -7 + 39 * 3);
    assert_eq!((comb.ceil, comb.floor), (1, 0));
    assert!(comb.is_refutation());
    let u = BoxedRow { constant: 7, ..u };
    let v = BoxedRow { constant: -3, ..v };
    assert!(
        !refuted(&u, &v),
        "the interval holds 0 with the constants the other way"
    );
}

#[test]
fn the_shortest_lattice_vector_is_found() {
    // The sign of a shortest vector is the lattice's to choose.
    let up_to_sign = |v: [i128; 2]| if v[0] < 0 { [-v[0], -v[1]] } else { v };
    assert_eq!(up_to_sign(reduced_basis([5, 0], [0, 7])[0]), [5, 0]);
    assert_eq!(
        up_to_sign(reduced_basis([1_000_000, 0], [999_999, 1])[0]),
        [1, -1]
    );
    // Nearly parallel long vectors: their difference is the short one.
    let a = [-24_500_000_000i128, 24_500_000_001];
    let b = [-27_300_000_001, 27_300_000_000];
    assert_eq!(up_to_sign(reduced_basis(a, b)[0]), [35, 39]);
    // The short vectors come shortest first.
    let short: Vec<[i128; 2]> = short_lattice_vectors(a, b).take(3).collect();
    assert_eq!(short[0], [35, 39]);
    assert!(norm2(short[0]) <= norm2(short[1]) && norm2(short[1]) <= norm2(short[2]));
}
