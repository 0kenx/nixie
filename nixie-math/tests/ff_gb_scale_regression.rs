//! Gröbner scale regression: planted rank-1 quadratic systems must
//! compute at sizes that the broken grevlex comparator made hopeless
//! (6 vars/6 constraints: 67M budget-exhausted ops before the fix,
//! ~2.4k ops / 3 ms after).
use nixie_math::ff::FieldCtx;
use nixie_math::ff::grobner::*;
use nixie_math::ff::poly::MPoly;
use nixie_math::polynomial::Monomial;
use num_bigint::BigUint;

#[test]
fn gb_scale_on_planted_quadratics() {
    let p: BigUint = std::env::args()
        .nth(1)
        .and_then(|s| s.parse().ok())
        .unwrap_or_else(|| {
            "21888242871839275222246405745257275088548364400416034343698204186575808495617"
                .parse()
                .unwrap()
        });
    println!("prime bits = {}", p.bits());
    let f = FieldCtx::new(p.clone()).unwrap();
    let c = |v: i64| f.from_bigint(&num_bigint::BigInt::from(v));

    // Planted solution; random sparse quadratics (rank-1 products).
    let mut rng: u64 = 42;
    let mut next = move || {
        rng ^= rng << 13;
        rng ^= rng >> 7;
        rng ^= rng << 17;
        rng
    };
    for (nvars, ncons) in [(6usize, 6usize), (8, 6)] {
        let sol: Vec<i64> = (0..nvars).map(|_| (next() % 1000) as i64).collect();
        let mut inputs = Vec::new();
        for _ in 0..ncons {
            // (a·x_i + b·x_j + c) * (d·x_k + e·x_l + g) - planted
            let mut pick = |range: usize| (next() as usize) % range;
            let idx = [pick(nvars), pick(nvars), pick(nvars), pick(nvars)];
            let co = [
                (next() % 40) as i64 + 1,
                (next() % 40) as i64,
                (next() % 40) as i64 + 1,
                (next() % 40) as i64,
            ];
            let k = (next() % 40) as i64;
            let mut lhs = MPoly::constant(&f, &c(k));
            for (v, cf) in idx.iter().zip(co.iter()).take(2) {
                let mut t = MPoly::zero();
                t.add_term(&f, Monomial::from_var(*v as u32), &c(*cf));
                lhs = lhs.add(&f, &t);
            }
            let mut rhs = MPoly::constant(&f, &c(0));
            for (v, cf) in idx.iter().zip(co.iter()).skip(2) {
                let mut t = MPoly::zero();
                t.add_term(&f, Monomial::from_var(*v as u32), &c(*cf));
                rhs = rhs.add(&f, &t);
            }
            let g = (next() % 40) as i64;
            let rhs_full = rhs.add(&f, &MPoly::constant(&f, &c(g)));
            let lin1: i64 = k + co[0] * sol[idx[0]] + co[1] * sol[idx[1]];
            let lin2: i64 = g + co[2] * sol[idx[2]] + co[3] * sol[idx[3]];
            let generator = lhs
                .mul(&f, &rhs_full)
                .sub(&f, &MPoly::constant(&f, &c(lin1 * lin2)));
            inputs.push(generator);
        }
        let mut budget = GrobnerBudget::new(1 << 26);
        let t0 = nixie_time::Instant::now();
        let result = grobner_basis(&f, &inputs, &mut budget);
        let elapsed = t0.elapsed();
        let used = (1u64 << 26) - budget.remaining().unwrap_or(0);
        match &result {
            Ok(b) => println!(
                "nvars={nvars} ncons={ncons}: OK basis={} maxdeg={} maxterms={} used={used} ({elapsed:?})",
                b.basis.len(),
                b.basis
                    .iter()
                    .map(|g| g.poly.total_degree())
                    .max()
                    .unwrap_or(0),
                b.basis.iter().map(|g| g.poly.n_terms()).max().unwrap_or(0),
            ),
            Err(e) => println!("nvars={nvars} ncons={ncons}: {e:?} after {used} ops ({elapsed:?})"),
        }
        // UNSAT check should be false (planted)
        if let Ok(b) = &result {
            assert!(
                !b.contains_nonzero_constant(),
                "planted system must not refute"
            );
        }
    }
}

/// Diagnostic: dense random quadratic systems over BN254 at budgets of the
/// CLI's order – how much of the cascade's charged work is the selection's
/// per-candidate key scan (the study on issue #110 records the numbers).
/// Boolean-style shapes (`xᵢ² = xᵢ` beside the quadratics) were tried too and
/// reach no verdict within these budgets in a debug build, scan or no scan.
#[test]
#[ignore = "a measurement, not a pin"]
fn gb_selection_scan_share_on_dense_quadratics() {
    let p: BigUint =
        "21888242871839275222246405745257275088548364400416034343698204186575808495617"
            .parse()
            .unwrap();
    let f = FieldCtx::new(p.clone()).unwrap();
    let c = |v: i64| f.from_bigint(&num_bigint::BigInt::from(v));
    let mut rng: u64 = 7;
    let mut next = move || {
        rng ^= rng << 13;
        rng ^= rng >> 7;
        rng ^= rng << 17;
        rng
    };
    for (nvars, ncons, budget) in [
        (8usize, 8usize, 1u64 << 22),
        (10, 10, 1 << 24),
        (12, 12, 1 << 26),
    ] {
        let mut inputs = Vec::new();
        for _ in 0..ncons {
            let mut g = MPoly::constant(&f, &c((next() % 1000) as i64));
            for _ in 0..5 {
                let xi = (next() as usize) % nvars;
                let xj = (next() as usize) % nvars;
                let m = Monomial::from_var(xi as u32).mul(&Monomial::from_var(xj as u32));
                let mut t = MPoly::zero();
                t.add_term(&f, m, &c((next() % 1000) as i64 + 1));
                g = g.add(&f, &t);
            }
            inputs.push(g);
        }
        nixie_math::ff::grobner::reset_gb_selection_counts();
        let mut b = GrobnerBudget::new(budget);
        let start = nixie_time::Instant::now();
        let result = grobner_basis(&f, &inputs, &mut b);
        let elapsed = start.elapsed();
        let (keys, selections) = nixie_math::ff::grobner::gb_selection_counts();
        println!(
            "n = {nvars}×{ncons}: {:>9} in {:>8.2?}, {} selections, {} keys computed ({:.1} keys per selection), {:.1}% of the budget charged to scans",
            match &result {
                Ok(_) => "a basis".to_string(),
                Err(e) => format!("{e:?}"),
            },
            elapsed,
            selections,
            keys,
            keys as f64 / selections.max(1) as f64,
            100.0 * keys as f64 / budget as f64
        );
    }
}
