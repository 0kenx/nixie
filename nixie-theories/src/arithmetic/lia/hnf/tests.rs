//! `tests`: tests for `hnf`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;

/// Exact integer determinant by fraction-free (Bareiss) elimination.
fn det_i128(m: &[Vec<i128>]) -> i128 {
    let n = m.len();
    let mut a = m.to_vec();
    let mut sign = 1i128;
    let mut prev = 1i128;
    for i in 0..n {
        let Some(p) = (i..n).find(|&r| a[r][i] != 0) else {
            return 0;
        };
        if p != i {
            a.swap(p, i);
            sign = -sign;
        }
        for r in (i + 1)..n {
            for c in (i + 1)..n {
                a[r][c] = (a[r][c] * a[i][i] - a[r][i] * a[i][c]) / prev;
            }
            a[r][i] = 0;
        }
        prev = a[i][i];
    }
    sign * a[n - 1][n - 1]
}

fn matmul(a: &[Vec<i128>], b: &[Vec<i128>]) -> Vec<Vec<i128>> {
    let (m, k, n) = (a.len(), b.len(), b[0].len());
    let mut out = vec![vec![0i128; n]; m];
    for i in 0..m {
        for j in 0..n {
            for l in 0..k {
                out[i][j] += a[i][l] * b[l][j];
            }
        }
    }
    out
}

fn widen(m: &[Vec<i64>]) -> Vec<Vec<i128>> {
    m.iter()
        .map(|r| r.iter().map(|&v| i128::from(v)).collect())
        .collect()
}

/// Full invariant check on a computed HNF.
fn check_hnf(a: &[Vec<i64>]) {
    let Some(hnf) = HermiteNormalForm::try_compute(a) else {
        panic!("try_compute gave up on a small matrix {a:?}");
    };
    let h = widen(&hnf.matrix);
    let u = widen(&hnf.transform);
    let aw = widen(a);
    // 1. The contract: A·U == H.
    assert_eq!(matmul(&aw, &u), h, "A·U != H for A = {a:?}");
    // 2. U unimodular.
    if !u.is_empty() {
        assert!(
            det_i128(&u).abs() == 1,
            "U not unimodular for A = {a:?}: det = {}",
            det_i128(&u)
        );
    }
    // 3. Echelon structure: pivot rows have zeros right of their
    //    pivot; pivots positive; pivot columns are 0..rank.
    for (i, &pr) in hnf.pivot_rows.iter().enumerate() {
        assert!(h[pr][i] > 0, "non-positive pivot for A = {a:?}");
        for &v in &h[pr][(i + 1)..] {
            assert_eq!(v, 0, "nonzero right of pivot for A = {a:?}");
        }
    }
    // 4. Canonical bounds among pivot rows: 0 <= H[pr_i][j] < H[pr_i][i].
    for (i, &pr) in hnf.pivot_rows.iter().enumerate() {
        for j in 0..i {
            assert!(
                h[pr][j] >= 0 && h[pr][j] < h[pr][i],
                "canonical bound violated at row {pr} col {j} for A = {a:?}"
            );
        }
    }
}

#[test]
fn hnf_invariants_on_the_historical_broken_cases() {
    // The exact inputs the old implementation mishandled.
    check_hnf(&[vec![-2, 5], vec![0, 3]]);
    check_hnf(&[vec![1, 2, 3], vec![4, 5, 6], vec![7, 8, 10]]);
    check_hnf(&[vec![0, 1], vec![2, 0], vec![0, 3]]);
}

#[test]
fn hnf_invariants_on_structured_cases() {
    check_hnf(&[vec![1, 1], vec![0, 0], vec![1, 0]]); // rank-deficient middle row
    check_hnf(&[vec![2, 4], vec![0, 3]]);
    check_hnf(&[vec![0]]);
    check_hnf(&[vec![0, 0], vec![0, 0]]);
    check_hnf(&[vec![-7]]);
    check_hnf(&[vec![3, 1], vec![-1, 2], vec![5, 5], vec![0, -4]]);
}

#[test]
fn hnf_known_value() {
    // Lattice basis {(2,0), (1,3)} (columns of [[2,1],[0,3]]):
    // canonical column HNF is [[1, 0], [3, 6]] – pivot row 0
    // concentrates gcd(2,1) = 1 at column 0; entry 3 below the pivot
    // already reduced mod 6.
    let hnf = HermiteNormalForm::try_compute(&[vec![2, 1], vec![0, 3]]).unwrap();
    assert_eq!(hnf.matrix, vec![vec![1, 0], vec![3, 6]]);
    assert_eq!(hnf.pivot_rows, vec![0, 1]);
}

#[test]
fn hnf_overflow_bails_instead_of_wrapping() {
    // Products in the first elimination step exceed the magnitude
    // guard: the honest answer is None, never a wrapped matrix.
    let big = (1i64 << 40) + 7;
    let a = vec![vec![big, big - 1], vec![1, 0]];
    assert!(HermiteNormalForm::try_compute(&a).is_none());
}

#[test]
fn ext_gcd_bezout_identity_holds() {
    let cases: &[(i128, i128)] = &[
        (2, 3),
        (-4, 6),
        (0, 5),
        (5, 0),
        (-12, -18),
        (270, -192),
        (1 << 30, -(1 << 20) + 1),
    ];
    for &(a, b) in cases {
        let (g, s, t) = ext_gcd(a, b);
        assert_eq!(s * a + t * b, g);
        assert!(g >= 0);
        let (mut x, mut y) = (a.abs(), b.abs());
        while y != 0 {
            let t = x % y;
            x = y;
            y = t;
        }
        assert_eq!(g, x);
    }
}

#[test]
fn solve_classic_systems() {
    // y = 2x ∧ y = 2z + 1 (columns x, y, z): subtracting the rows
    // gives 2x − 2z = 1, which has no integer solution.
    let a = vec![vec![2, -1, 0], vec![0, -1, 2]];
    let b = vec![0, -1];
    match solve_integer_eq_system(&a, &b) {
        EqSolution::Infeasible(core) => {
            assert!(!core.is_empty() && core.len() <= a.len());
        }
        other => panic!("expected Infeasible, got {other:?}"),
    }
    // 2x + y = 1 with y free: the classic row-Gaussian+free=0 trap
    // (x = (1−y)/2 is integral only for odd y). The column-echelon
    // solver must find the (0, 1) family member.
    let a = vec![vec![2, 1]];
    let b = vec![1];
    match solve_integer_eq_system(&a, &b) {
        EqSolution::Feasible(x) => assert_eq!(2 * x[0] + x[1], 1, "witness must satisfy"),
        other => panic!("expected Feasible, got {other:?}"),
    }
    // Zero row with nonzero rhs: infeasible.
    match solve_integer_eq_system(&[vec![0, 0]], &[5]) {
        EqSolution::Infeasible(core) => assert_eq!(core, vec![0]),
        other => panic!("expected Infeasible, got {other:?}"),
    }
    // Empty system: feasible with the empty witness.
    assert_eq!(
        solve_integer_eq_system(&[], &[]),
        EqSolution::Feasible(vec![])
    );
}

/// The wide-constant parity refutation (2026-09-19, the B&B-leaf
/// false-`sat` follow-up): `2y + 4q = 2^62 − 3` with `r = 3` – the
/// mod-axiom system `mod(−2y + 2^62, 4) > 2` reduces to.  The
/// left side is even, the right side odd: no integer solution.  The
/// historical blanket `2^40` guard refused the system at the first
/// substitution (a `GiveUp` that degraded z3's `unsat` to nixie's
/// `unknown`).
#[test]
fn solve_wide_constant_parity_refutes() {
    // columns (q, r, y): identity row `4q + r + 2y = 2^62`,
    // committed case row `r = 3`.
    let a = vec![vec![4, 1, 2], vec![0, 1, 0]];
    let b = vec![1i128 << 62, 3];
    match solve_integer_eq_system(&a, &b) {
        EqSolution::Infeasible(core) => {
            assert!(
                core.contains(&0),
                "the identity row (the parity carrier) must be in the core: {core:?}"
            );
        }
        other => panic!("expected Infeasible, got {other:?}"),
    }
    // The satisfiable twin (`2^62 − 1` on the right is odd too but
    // the case is r = 1): even = odd is still infeasible – pick the
    // genuinely feasible wide form: `2y + 4q = 2^62` (even = even).
    let b = vec![1i128 << 62, 0];
    match solve_integer_eq_system(&a, &b) {
        EqSolution::Feasible(x) => {
            let sum = 4 * x[0] + x[1] + 2 * x[2];
            assert_eq!(sum, 1i128 << 62, "witness must satisfy");
        }
        other => panic!("expected Feasible, got {other:?}"),
    }
}

/// Every i64-range coefficient and constant is admissible input: the
/// solver bound admits the full `IntEquation` domain.  The classic
/// `y = 2x ∧ y = 2z + 1` parity refutation at the widest constants.
#[test]
fn solve_full_i64_domain_inputs() {
    let a = vec![vec![2, -1, 0], vec![0, -1, 2]];
    let b = vec![i64::MIN as i128, -1 - (i64::MIN as i128)];
    match solve_integer_eq_system(&a, &b) {
        EqSolution::Infeasible(_) => {}
        other => panic!("expected Infeasible, got {other:?}"),
    }
    // A wide system whose witness exceeds i64 stays `Feasible` here
    // (the caller narrows witnesses through `i64::try_from` and
    // declines those – completeness of the WITNESS channel, not the
    // verdict).
    let a = vec![vec![1]];
    let b = vec![1i128 << 62];
    match solve_integer_eq_system(&a, &b) {
        EqSolution::Feasible(x) => assert_eq!(x[0], 1i128 << 62),
        other => panic!("expected Feasible, got {other:?}"),
    }
}

/// The runaway-growth guard still trips (honestly) when elimination
/// INTERMEDIATES leave the solver bound: Euclid pair updates combine
/// another row's entries with the reducing row's Bézout cofactors, so
/// two rows of `~2^40` coprime entries drive the untouched row's
/// entries to `~2^78` – beyond `MAG_BOUND_SOLVE`.  The guard must
/// answer `GiveUp`, never a wrapped verdict.  (Out-of-bound INITIAL
/// entries, by contrast, are simply computed exactly – every
/// operation is checked; a divisibility-decidable row answers even
/// with huge literals, which is strictly better than the old
/// blanket refusal.)
#[test]
fn solve_runaway_growth_still_gives_up() {
    // Two coprime-ish odd entries near 2^40 in row 0; row 1 carries
    // large entries in the same columns that the pair update will
    // recombine past 2^63.
    let e0: i128 = 3 * (1 << 38) + 1;
    let e1: i128 = 5 * (1 << 38) + 1;
    let a = vec![vec![e0, e1], vec![e1, e0]];
    let b = vec![1, 0];
    assert_eq!(
        solve_integer_eq_system(&a, &b),
        EqSolution::GiveUp,
        "intermediates beyond the bound must trip the guard, not the arithmetic"
    );
    // The same shape one size class down stays in-bound and decides
    // (checked arithmetic, exact verdicts all the way).
    let a = vec![vec![3, 5], vec![5, 3]];
    let b = vec![1, 0];
    assert_eq!(
        solve_integer_eq_system(&a, &b),
        EqSolution::Infeasible(vec![0, 1])
    );
}

/// Deterministic randomized cross-check against brute force: every
/// small system's verdict must agree with enumeration over a box.
#[test]
fn solve_agrees_with_brute_force() {
    let mut seed = 0x5EED_1234u64;
    let mut next = move || {
        seed ^= seed << 13;
        seed ^= seed >> 7;
        seed ^= seed << 17;
        seed
    };
    for _case in 0..400 {
        let vars = 1 + (next() % 4) as usize;
        let rows = 1 + (next() % 4) as usize;
        let mut a = vec![vec![0i128; vars]; rows];
        for row in &mut a {
            for v in row.iter_mut() {
                *v = i128::from((next() % 9) as i64) - 4;
            }
        }
        let b: Vec<i128> = (0..rows)
            .map(|_| i128::from((next() % 9) as i64) - 4)
            .collect();
        let got = solve_integer_eq_system(&a, &b);
        // Brute force over [-8, 8]^vars.
        let box_bound = 8i128;
        let mut witness = vec![0i128; vars];
        let mut total_steps = 1u64;
        for _ in 0..vars {
            total_steps *= (2 * box_bound + 1) as u64;
        }
        let mut found = None;
        let mut steps = 0u64;
        'outer: loop {
            if steps >= total_steps {
                break;
            }
            // Decode steps as the mixed-radix assignment.
            let mut rem = steps;
            for v in witness.iter_mut() {
                let digit = rem % (2 * box_bound + 1) as u64;
                rem /= (2 * box_bound + 1) as u64;
                *v = box_bound - i128::from(digit as i64);
            }
            if a.iter().zip(&b).all(|(row, &rhs)| {
                row.iter().zip(&witness).map(|(&c, &x)| c * x).sum::<i128>() == rhs
            }) {
                found = Some(witness.clone());
                break 'outer;
            }
            steps += 1;
        }
        match got {
            EqSolution::Infeasible(core) => {
                assert!(!core.is_empty() && core.len() <= rows);
                assert!(
                    found.is_none(),
                    "solver said Infeasible but brute force found {found:?} for A={a:?} b={b:?}"
                );
            }
            EqSolution::Feasible(ref x) => {
                // The witness itself may lie outside the brute-force
                // box; verify it directly instead.
                for (row, &rhs) in a.iter().zip(&b) {
                    let val: i128 = row.iter().zip(x).map(|(&c, &xv)| c * xv).sum();
                    assert_eq!(val, rhs, "bad witness for A={a:?} b={b:?}");
                }
                // If brute force found nothing in-box, the solver may
                // still be right (solutions can live outside); only
                // cross-check when both have verdicts.
                if found.is_none() {
                    continue;
                }
            }
            EqSolution::GiveUp => {
                panic!("small system must not GiveUp: A={a:?} b={b:?}")
            }
        }
        // If brute force found a witness, the solver must not say
        // Infeasible (checked above) – and any witness it produced is
        // verified above, so agreement is complete.
    }
}

#[test]
fn solve_parity_shaped_system_is_feasible_for_even_charge() {
    // The 26-vertex parity shape, scaled down: 6 vertices, 8 edges,
    // slack per vertex, even total charge – the exact class that
    // stalled branch-and-bound (see the mixed-parity study).
    let verts = 6usize;
    let edges: Vec<(usize, usize)> = (1..verts)
        .map(|v| (v / 2, v))
        .chain([(0, 3), (2, 5), (1, 4)])
        .collect();
    // Total charge 2 (even): satisfiable.
    let charge = [0i128, 1, 0, 1, 0, 0];
    let n = edges.len() + verts; // i_e then k_v columns
    let mut a = vec![vec![0i128; n]; verts];
    for (e, &(x, y)) in edges.iter().enumerate() {
        a[x][e] += 1;
        a[y][e] += 1;
    }
    for v in 0..verts {
        a[v][edges.len() + v] = -2; // move slack to the left side
    }
    match solve_integer_eq_system(&a, &charge) {
        EqSolution::Feasible(x) => {
            for (row, &rhs) in a.iter().zip(charge.iter()) {
                let val: i128 = row.iter().zip(&x).map(|(&c, &xv)| c * xv).sum();
                assert_eq!(val, rhs);
            }
        }
        other => panic!("even-charge parity system must be feasible, got {other:?}"),
    }
    // Odd charge: infeasible, and the core spans every vertex row.
    let mut odd = charge;
    odd[0] += 1;
    match solve_integer_eq_system(&a, &odd) {
        EqSolution::Infeasible(core) => assert_eq!(core.len(), verts),
        other => panic!("odd charge must be infeasible, got {other:?}"),
    }
}

/// A deterministic 64-bit generator (splitmix64), so the differential is
/// reproducible without a seed library.
struct Lcg(u64);
impl Lcg {
    fn next(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9e37_79b9_7f4a_7c15);
        let mut z = self.0;
        z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
        z ^ (z >> 31)
    }
    fn below(&mut self, n: u64) -> u64 {
        self.next() % n
    }
}

/// Verify that `x` satisfies every original equation `A · x = b` using
/// exact arbitrary-precision arithmetic (so witnesses with `|x|` near `2^120`
/// paired with `2^62` coefficients are still checked exactly).
fn verify_witness(a: &[Vec<i128>], b: &[i128], x: &[i128]) {
    let cols = a.first().map_or(0, Vec::len);
    assert_eq!(x.len(), cols, "witness width mismatch");
    for (r, (row, &rhs)) in a.iter().zip(b.iter()).enumerate() {
        let mut acc = num_bigint::BigInt::from(0);
        for (&c, &xv) in row.iter().zip(x.iter()) {
            acc += num_bigint::BigInt::from(c) * num_bigint::BigInt::from(xv);
        }
        assert_eq!(
            acc,
            num_bigint::BigInt::from(rhs),
            "witness fails row {r}: A={a:?} b={b:?} x={x:?}"
        );
    }
}

/// Replay an infeasible core on the subset of equations it names and verify
/// that the core alone is infeasible (soundness of the row lineage).
fn verify_infeasible_core(a: &[Vec<i128>], b: &[i128], core: &[usize]) {
    assert!(!core.is_empty(), "infeasible core must be non-empty");
    assert!(
        core.windows(2).all(|w| w[0] < w[1]),
        "infeasible core must be strictly sorted and deduplicated: {core:?}"
    );
    let sub_a: Vec<Vec<i128>> = core.iter().map(|&r| a[r].clone()).collect();
    let sub_b: Vec<i128> = core.iter().map(|&r| b[r]).collect();
    match solve_integer_eq_system(&sub_a, &sub_b) {
        EqSolution::Infeasible(sub_core) => {
            assert!(!sub_core.is_empty() && sub_core.len() <= core.len());
        }
        other => panic!(
            "replaying infeasible core {core:?} was not Infeasible ({other:?}) for A={a:?} b={b:?}"
        ),
    }
}

/// Cross-check the operation-replay solver against the dense-transform
/// reference path on small systems (permutations, redundant rows,
/// nontrivial gcds, rank deficiency, and wide rows).  Every witness is
/// substituted back into `A · x = b` and every infeasible core is replayed.
#[test]
fn replay_matches_dense_across_small_systems() {
    let mut rng = Lcg(0x7180_2026);
    let mut dense_only_giveups = 0usize;

    // 1. Single-row systems including wide magnitudes around the guard.
    let single_row_shape = |rng: &mut Lcg| -> Vec<i128> {
        let width = 1 + rng.below(9) as usize;
        (0..width)
            .map(|_| match rng.below(6) {
                0 => 0,
                1 => i128::from(rng.below(1 << 40)) - (1 << 39),
                2 => -(1i128 << 62) + i128::from(rng.below(1 << 20)),
                3 => (1i128 << 62) + i128::from(rng.below(1 << 20)),
                4 => i128::from(rng.below(7)) - 3,
                _ => -i128::from(rng.below(1 << 20)),
            })
            .collect()
    };
    for _ in 0..5_000 {
        let row = single_row_shape(&mut rng);
        let b = match rng.below(4) {
            0 => i128::from(rng.below(1 << 40)) - (1 << 39),
            1 => (1i128 << 62) + i128::from(rng.below(1 << 20)),
            2 => -(1i128 << 62) - i128::from(rng.below(1 << 20)),
            _ => i128::from(rng.below(2001)) - 1000,
        };
        let a = core::slice::from_ref(&row);
        let dense = solve_integer_eq_system_dense(a, &[b]);
        let replay = solve_integer_eq_system(a, &[b]);
        match (&dense, &replay) {
            (EqSolution::GiveUp, EqSolution::Feasible(x)) => {
                // Dead column of U tripped dense's magnitude guard while
                // replay never materialized it: verify the witness directly.
                verify_witness(a, &[b], x);
                dense_only_giveups += 1;
            }
            (EqSolution::GiveUp, EqSolution::Infeasible(core)) => {
                verify_infeasible_core(a, &[b], core);
                dense_only_giveups += 1;
            }
            _ => {
                assert_eq!(replay, dense, "row {row:?} = {b}");
                match &replay {
                    EqSolution::Feasible(x) => verify_witness(a, &[b], x),
                    EqSolution::Infeasible(core) => verify_infeasible_core(a, &[b], core),
                    EqSolution::GiveUp => {}
                }
            }
        }
    }
    assert!(
        dense_only_giveups > 0,
        "expected wide single-row cases where replay avoids dense U dead-column GiveUp"
    );

    // 2. Multi-row small systems: permutations, redundant/zero rows, nontrivial gcds.
    for _ in 0..5_000 {
        let rows = 1 + rng.below(5) as usize;
        let cols = 1 + rng.below(6) as usize;
        let gcd_scale = match rng.below(5) {
            0 => 1i128,
            1 => 2,
            2 => 6,
            3 => 12,
            _ => -3,
        };
        let mut a = vec![vec![0i128; cols]; rows];
        let mut b = vec![0i128; rows];
        for r in 0..rows {
            let mode = rng.below(6);
            if mode == 0 && r > 0 {
                // Redundant linear combination of earlier rows (possibly inconsistent rhs).
                let src = rng.below(r as u64) as usize;
                let k = i128::from(rng.below(5) as i64) - 2;
                for c in 0..cols {
                    a[r][c] = k * a[src][c];
                }
                b[r] = k * b[src] + i128::from(rng.below(3) as i64) - 1;
            } else if mode == 1 {
                // Zero row.
                b[r] = if rng.below(3) == 0 { 1 } else { 0 };
            } else {
                for slot in &mut a[r] {
                    let v = i128::from(rng.below(11) as i64) - 5;
                    *slot = v * gcd_scale;
                }
                b[r] = (i128::from(rng.below(21) as i64) - 10)
                    * if rng.below(2) == 0 { gcd_scale } else { 1 };
            }
        }
        // Apply a random row and column permutation to exercise swaps and pivot ordering.
        for i in (1..rows).rev() {
            let j = rng.below((i + 1) as u64) as usize;
            a.swap(i, j);
            b.swap(i, j);
        }
        for i in (1..cols).rev() {
            let j = rng.below((i + 1) as u64) as usize;
            for row in &mut a {
                row.swap(i, j);
            }
        }

        let dense = solve_integer_eq_system_dense(&a, &b);
        let replay = solve_integer_eq_system(&a, &b);
        assert_eq!(replay, dense, "mismatch on A={a:?} b={b:?}");
        match &replay {
            EqSolution::Feasible(x) => verify_witness(&a, &b, x),
            EqSolution::Infeasible(core) => verify_infeasible_core(&a, &b, core),
            EqSolution::GiveUp => panic!("small system must not GiveUp: A={a:?} b={b:?}"),
        }
    }

    // 3. Wide unit cardinality sums (up to dense guard boundary cols = 447).
    for n in [1usize, 2, 7, 100, 447] {
        let row = vec![1i128; n];
        for b in [0, 1, n as i128, -3, n as i128 * 5] {
            let replay = solve_integer_eq_system(core::slice::from_ref(&row), &[b]);
            let dense = solve_integer_eq_system_dense(core::slice::from_ref(&row), &[b]);
            assert_eq!(replay, dense, "sum of {n} unit coefficients = {b}");
            if let EqSolution::Feasible(ref x) = replay {
                verify_witness(core::slice::from_ref(&row), &[b], x);
            }
        }
    }
}

/// Guard boundaries for transform storage (HNF / dense path) vs equation
/// solving (op-replay path):
/// - `DenseTransform::identity` rejects `cols² > MAX_TRANSFORM_ENTRIES`
///   and `usize` overflow cleanly.
/// - `solve_integer_eq_system` solves the two-row `n = 3,072` overlapping
///   and disjoint systems without allocating a `cols × cols` transform, and
///   still honors `rows × cols > MAX_ENTRIES`.
/// - Overflow during reverse replay returns `GiveUp` honestly.
#[test]
fn guard_boundaries_transform_vs_replay() {
    // Dense transform guard: 447² = 199,809 <= 200,000; 448² = 200,704 > 200,000.
    assert!(DenseTransform::identity(447).is_some());
    assert!(DenseTransform::identity(448).is_none());
    assert!(DenseTransform::identity(usize::MAX).is_none());
    assert!(
        HermiteNormalForm::try_compute(&[vec![1i64; 448]]).is_none(),
        "HNF must reject cols² > MAX_TRANSFORM_ENTRIES without allocating U"
    );

    // Issue #216 two-row variants at n = 3,072: overlapping and disjoint.
    let n = 3_072usize;
    let row0 = vec![1i128; n];
    let mut row1_overlap = vec![0i128; n];
    row1_overlap[0] = 1;
    row1_overlap[1] = 1;
    let a_overlap = vec![row0, row1_overlap];
    let b_overlap = vec![1i128, 0];
    match solve_integer_eq_system(&a_overlap, &b_overlap) {
        EqSolution::Feasible(x) => verify_witness(&a_overlap, &b_overlap, &x),
        other => panic!("expected Feasible for 3072-col overlapping two-row, got {other:?}"),
    }

    let mut row0_disjoint = vec![1i128; n + 2];
    row0_disjoint[n] = 0;
    row0_disjoint[n + 1] = 0;
    let mut row1_disjoint = vec![0i128; n + 2];
    row1_disjoint[n] = 1;
    row1_disjoint[n + 1] = 1;
    let a_disjoint = vec![row0_disjoint, row1_disjoint];
    let b_disjoint = vec![1i128, 0];
    match solve_integer_eq_system(&a_disjoint, &b_disjoint) {
        EqSolution::Feasible(x) => verify_witness(&a_disjoint, &b_disjoint, &x),
        other => panic!("expected Feasible for 3072-col disjoint two-row, got {other:?}"),
    }

    // Infeasible two-row wide system: all even coefficients on odd rhs.
    let mut row0_even = vec![2i128; n];
    let mut row1_even = vec![0i128; n];
    row1_even[0] = 2;
    row1_even[1] = 2;
    row0_even[n - 1] = 4;
    let a_inf = vec![row0_even, row1_even];
    let b_inf = vec![1i128, 0];
    match solve_integer_eq_system(&a_inf, &b_inf) {
        EqSolution::Infeasible(core) => verify_infeasible_core(&a_inf, &b_inf, &core),
        other => panic!("expected Infeasible for even-coeff wide system, got {other:?}"),
    }

    // Matrix entry budget guard still fires when rows × cols > MAX_ENTRIES.
    let over_budget = vec![vec![1i128; 500]; 401];
    assert_eq!(
        solve_integer_eq_system(&over_budget, &vec![0i128; 401]),
        EqSolution::GiveUp
    );

    // Reverse-replay overflow returns GiveUp instead of wrapping or panicking
    // (for [[5, 7]], ext_gcd gives m11 = 3, m12 = -2, so 3 * (i128::MAX / 2)
    // overflows i128 during replay).
    let huge = i128::MAX / 2;
    let a_overflow = vec![vec![5i128, 7]];
    assert_eq!(
        solve_integer_eq_system(&a_overflow, &[huge]),
        EqSolution::GiveUp
    );
}
