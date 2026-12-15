//! `tests`: the RC2 engine against brute-force enumeration (issue #175),
//! kept in a file of their own so the production module holds no test code
//! (issue #64).

use super::super::{
    MaxSatAlgorithm, MaxSatConfig, MaxSatError, MaxSatResult, MaxSatSolver, Rc2Options, Weight,
};
use nixie_sat::{Lit, Var};
use num_bigint::BigInt;
use num_rational::BigRational;

struct Rng(u64);

impl Rng {
    fn next(&mut self) -> u64 {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        self.0
    }
    fn below(&mut self, n: u64) -> u64 {
        self.next() % n
    }
}

/// One instance: `(num_vars, hard, soft with weights)`.
struct Instance {
    n: u32,
    hard: Vec<Vec<Lit>>,
    soft: Vec<(Vec<Lit>, Weight)>,
}

fn random_clause(rng: &mut Rng, n: u32, max_len: u64) -> Vec<Lit> {
    let len = rng.below(max_len + 1) as usize;
    (0..len)
        .map(|_| {
            let v = Var(rng.below(u64::from(n)) as u32);
            if rng.below(2) == 0 {
                Lit::pos(v)
            } else {
                Lit::neg(v)
            }
        })
        .collect()
}

fn random_weight(rng: &mut Rng, family: u64) -> Weight {
    match family {
        0 => Weight::Int(BigInt::from(1)),
        1 => Weight::Int(BigInt::from(1 + rng.below(9))),
        2 => Weight::Int(BigInt::from(10_000 + rng.below(1_000_000_000_000))),
        3 => Weight::Rational(BigRational::new(
            BigInt::from(1 + rng.below(20)),
            BigInt::from(1 + rng.below(6)),
        )),
        _ => {
            // A few weight classes far apart: what stratification is for.
            let class = [1u64, 7, 100, 5_000][rng.below(4) as usize];
            Weight::Int(BigInt::from(class * (1 + rng.below(3))))
        }
    }
}

fn random_instance(seed: u64) -> Instance {
    let mut rng = Rng(seed.wrapping_mul(0x9E37_79B9_7F4A_7C15) | 1);
    let n = 1 + rng.below(9) as u32;
    let family = rng.below(5);
    let mut hard = Vec::new();
    for _ in 0..rng.below(2 * u64::from(n) + 1) {
        let c = random_clause(&mut rng, n, 3);
        // An empty hard clause now and then: the unsatisfiable verdict.
        if !c.is_empty() || rng.below(40) == 0 {
            hard.push(c);
        }
    }
    let soft = (0..1 + rng.below(3 * u64::from(n) + 2))
        .map(|_| {
            let max_len = if rng.below(2) == 0 { 1 } else { 3 };
            (
                random_clause(&mut rng, n, max_len),
                random_weight(&mut rng, family),
            )
        })
        .collect();
    Instance { n, hard, soft }
}

fn holds(assign: u32, lit: Lit) -> bool {
    let v = (assign >> lit.var().0) & 1 == 1;
    if lit.is_pos() { v } else { !v }
}

/// The optimum by enumeration, `None` when the hard clauses are unsatisfiable.
fn brute_force(inst: &Instance) -> Option<BigRational> {
    let mut best: Option<BigRational> = None;
    for assign in 0..(1u32 << inst.n) {
        if !inst
            .hard
            .iter()
            .all(|c| c.iter().any(|&l| holds(assign, l)))
        {
            continue;
        }
        let mut cost = BigRational::from_integer(BigInt::from(0));
        for (c, w) in &inst.soft {
            if !c.iter().any(|&l| holds(assign, l)) {
                cost += w.to_rational().expect("finite weight");
            }
        }
        if best.as_ref().is_none_or(|b| cost < *b) {
            best = Some(cost);
        }
    }
    best
}

fn solve(
    inst: &Instance,
    config: MaxSatConfig,
) -> (Result<MaxSatResult, MaxSatError>, MaxSatSolver) {
    let mut solver = MaxSatSolver::with_config(config);
    for c in &inst.hard {
        solver.add_hard(c.iter().copied());
    }
    for (c, w) in &inst.soft {
        solver.add_soft_weighted(c.iter().copied(), w.clone());
    }
    let r = solver.solve();
    (r, solver)
}

/// Every switch combination worth telling apart.
fn configs() -> Vec<MaxSatConfig> {
    let mut out = Vec::new();
    for mask in 0u32..256 {
        let mut c = MaxSatConfig {
            algorithm: MaxSatAlgorithm::Rc2,
            stratified: mask & 1 != 0,
            core_minimization: mask & 2 != 0,
            rc2: Rc2Options {
                harden: mask & 4 != 0,
                exhaust: mask & 8 != 0,
                trim: if mask & 16 != 0 { 5 } else { 0 },
                initial_model_budget: if mask & 1 != 0 { 10_000 } else { 0 },
                am1: mask & 32 != 0,
                wce: mask & 64 != 0,
                // Linear search from the first model, or after a few cores.
                lsu_after: (mask & 128 != 0).then_some(if mask & 1 != 0 { 0 } else { 20 }),
                // Small: the large weighted encodings exercise the
                // fallback, and the matrix stays fast.
                lsu_max_clauses: 2_000,
                verify_cores: true,
                ..Rc2Options::default()
            },
            ..MaxSatConfig::default()
        };
        // Tiny budgets also exercise the "probe ran out" arms.
        if mask % 32 == 31 {
            c.rc2.minimize_budget = 1;
            c.rc2.exhaust_budget = 1;
        }
        // A detection cut short keeps what it found.
        if mask % 64 == 62 {
            c.rc2.am1_budget = 3;
        }
        // An encoding past its limit: the core phase carries on.
        if mask == 255 {
            c.rc2.lsu_max_clauses = 4;
        }
        out.push(c);
    }
    out
}

fn check(inst: &Instance, seed: u64, config: MaxSatConfig) {
    let expected = brute_force(inst);
    let (result, solver) = solve(inst, config.clone());
    match expected {
        None => assert!(
            matches!(result, Err(MaxSatError::Unsatisfiable)),
            "seed {seed}: hard clauses unsatisfiable, got {result:?} ({config:?})"
        ),
        Some(opt) => {
            assert_eq!(
                result.as_ref().ok(),
                Some(&MaxSatResult::Optimal),
                "seed {seed}: expected optimal {opt} ({config:?})"
            );
            assert_eq!(
                solver.cost().to_rational(),
                Some(opt.clone()),
                "seed {seed}: wrong optimum ({config:?})"
            );
            // The model has the reported cost and satisfies the hard clauses.
            let model = solver.best_model().expect("model");
            let value = |l: Lit| {
                let v = model.get(l.var().index()).is_some_and(|b| b.is_true());
                if l.is_pos() { v } else { !v }
            };
            assert!(inst.hard.iter().all(|c| c.iter().any(|&l| value(l))));
            let mut cost = BigRational::from_integer(BigInt::from(0));
            for (c, w) in &inst.soft {
                if !c.iter().any(|&l| value(l)) {
                    cost += w.to_rational().expect("finite");
                }
            }
            assert_eq!(
                cost, opt,
                "seed {seed}: model cost differs from the optimum"
            );
            assert_eq!(solver.lower_bound(), solver.upper_bound());
        }
    }
}

#[test]
fn rc2_matches_brute_force_under_every_switch_combination() {
    let configs = configs();
    for seed in 0..400u64 {
        let inst = random_instance(seed);
        for config in &configs {
            check(&inst, seed, config.clone());
        }
    }
}

#[test]
fn rc2_matches_brute_force_with_default_switches() {
    let config = MaxSatConfig {
        rc2: Rc2Options {
            verify_cores: true,
            ..Rc2Options::default()
        },
        ..MaxSatConfig::default()
    };
    for seed in 1000..4000u64 {
        check(&random_instance(seed), seed, config.clone());
    }
}

/// A weighted independent set on a random graph, with a few random
/// clauses on top: the structure at-most-one detection is for (every edge
/// `¬a ∨ ¬b` excludes two soft selectors). Some soft literals are negated
/// and some softs are wider than one literal, so the selectors include
/// fresh variables whose exclusions only propagation through the soft
/// clause's definition shows.
fn independent_set_instance(seed: u64) -> Instance {
    let mut rng = Rng(seed.wrapping_mul(0xD1B5_4A32_D192_ED03) | 1);
    let n = 3 + rng.below(8) as u32;
    let family = rng.below(5);
    let mut hard = Vec::new();
    for a in 0..n {
        for b in a + 1..n {
            if rng.below(100) < 45 {
                hard.push(vec![Lit::neg(Var(a)), Lit::neg(Var(b))]);
            }
        }
    }
    for _ in 0..rng.below(3) {
        let c = random_clause(&mut rng, n, 3);
        if !c.is_empty() {
            hard.push(c);
        }
    }
    let mut soft: Vec<(Vec<Lit>, Weight)> = (0..n)
        .map(|v| {
            let lit = if rng.below(8) == 0 {
                Lit::neg(Var(v))
            } else {
                Lit::pos(Var(v))
            };
            (vec![lit], random_weight(&mut rng, family))
        })
        .collect();
    // Now and then both polarities soft: an exclusion without propagation.
    for v in 0..n {
        if rng.below(6) == 0 {
            soft.push((vec![Lit::neg(Var(v))], random_weight(&mut rng, family)));
        }
    }
    for _ in 0..rng.below(3) {
        let a = Var(rng.below(u64::from(n)) as u32);
        let b = Var(rng.below(u64::from(n)) as u32);
        soft.push((
            vec![Lit::pos(a), Lit::pos(b)],
            random_weight(&mut rng, family),
        ));
    }
    Instance { n, hard, soft }
}

#[test]
fn rc2_at_most_one_detection_matches_brute_force() {
    let configs = configs();
    let mut found = 0u32;
    for seed in 0..300u64 {
        let inst = independent_set_instance(seed);
        for config in &configs {
            check(&inst, seed, config.clone());
        }
        let (_, solver) = solve(&inst, MaxSatConfig::default());
        found += solver.stats().am1s;
    }
    assert!(found > 100, "detection found {found} groups");
}

/// Linear search from the first model: it must start on most instances,
/// find models, and still prove every optimum (by refutation) or carry on
/// with the cores when its encoding is too large.
#[test]
fn rc2_linear_search_proves_optimality() {
    let config = MaxSatConfig {
        rc2: Rc2Options {
            lsu_after: Some(0),
            verify_cores: true,
            ..Rc2Options::default()
        },
        ..MaxSatConfig::default()
    };
    let (mut started, mut models) = (0u32, 0u32);
    for seed in 5000..6500u64 {
        let inst = if seed % 2 == 0 {
            random_instance(seed)
        } else {
            independent_set_instance(seed)
        };
        check(&inst, seed, config.clone());
        let (_, solver) = solve(&inst, config.clone());
        started += solver.stats().lsu_started;
        models += solver.stats().lsu_models;
    }
    assert!(started > 300, "linear search started {started} times");
    assert!(models > 100, "linear search found {models} models");
}

/// "At least `k` of `n` true, each preferred false", weighted: cores of up
/// to `n − k + 1` members whose violation counts run far above 2, so the
/// linear search must charge the totalizer levels the core phase has not
/// introduced yet (a model charged only for the live selectors can cost
/// more than the bound it was asked to beat).
#[test]
fn rc2_linear_search_charges_every_totalizer_level() {
    let mut rng = Rng(0x5eed);
    for n in 4u32..=9 {
        for k in 2..n {
            let mut hard = Vec::new();
            // Every `n − k + 1` variables contain a true one.
            let m = n - k + 1;
            for mask in 0u32..(1 << n) {
                if mask.count_ones() == m {
                    hard.push(
                        (0..n)
                            .filter(|v| mask >> v & 1 == 1)
                            .map(|v| Lit::pos(Var(v)))
                            .collect(),
                    );
                }
            }
            let soft = (0..n)
                .map(|v| {
                    let w = if rng.below(2) == 0 {
                        1
                    } else {
                        1 + rng.below(4)
                    };
                    (vec![Lit::neg(Var(v))], Weight::Int(BigInt::from(w)))
                })
                .collect();
            let inst = Instance { n, hard, soft };
            for after in [0u64, 1, 3, 10, 30] {
                for stratified in [false, true] {
                    let config = MaxSatConfig {
                        stratified,
                        rc2: Rc2Options {
                            lsu_after: Some(after),
                            am1: false,
                            verify_cores: true,
                            ..Rc2Options::default()
                        },
                        ..MaxSatConfig::default()
                    };
                    check(&inst, u64::from(n * 100 + k), config);
                }
            }
        }
    }
}

/// The case that sank the old incremental Fu-Malik loop
/// (`OPT-FUMALIK-HARDONLY`): at least 3 of 5 true, each preferred false.
#[test]
fn rc2_at_least_three_of_five() {
    let n = 5u32;
    let mut hard = Vec::new();
    // At most 2 false: every 3 variables contain a true one.
    for a in 0..n {
        for b in a + 1..n {
            for c in b + 1..n {
                hard.push(vec![Lit::pos(Var(a)), Lit::pos(Var(b)), Lit::pos(Var(c))]);
            }
        }
    }
    let soft = (0..n)
        .map(|v| (vec![Lit::neg(Var(v))], Weight::Int(BigInt::from(1))))
        .collect();
    let inst = Instance { n, hard, soft };
    for config in configs() {
        check(&inst, 0, config);
    }
}

/// Weights far past the old route's 200 000-copy cap.
#[test]
fn rc2_solves_huge_weights() {
    let mut rng = Rng(77);
    let n = 14u32;
    let hard = (0..20)
        .map(|_| random_clause(&mut rng, n, 3))
        .filter(|c| !c.is_empty())
        .collect();
    let soft = (0..n)
        .map(|v| {
            (
                vec![if rng.below(2) == 0 {
                    Lit::pos(Var(v))
                } else {
                    Lit::neg(Var(v))
                }],
                Weight::Int(BigInt::from(1u64 << 40) * BigInt::from(1 + rng.below(1000))),
            )
        })
        .collect();
    let inst = Instance { n, hard, soft };
    check(&inst, 77, MaxSatConfig::default());
}

/// A deadline already past: no `Optimal` claim without the proof.
#[test]
fn rc2_deadline_never_claims_optimality_it_did_not_prove() {
    let inst = random_instance(5);
    let config = MaxSatConfig {
        deadline: Some(nixie_time::Instant::now()),
        ..MaxSatConfig::default()
    };
    let (result, solver) = solve(&inst, config);
    if let Ok(MaxSatResult::Optimal) = result {
        // Only acceptable when the instance was settled without search.
        assert_eq!(solver.lower_bound(), solver.upper_bound());
    }
}

/// n copies of each of four binary clauses over two variables: every
/// assignment violates exactly one clause of each group, so the optimum is
/// n.  One clause of weight n is the same objective as n copies of weight 1,
/// and it is one core member instead of n: with 512 copies the engine took
/// 3,073 SAT calls over 512 cores before the groups, and 7 over 1 after.
#[test]
fn copies_of_one_soft_clause_take_one_selector_and_one_core() {
    for lsu_after in [None, Some(0)] {
        let config = MaxSatConfig {
            rc2: Rc2Options {
                verify_cores: true,
                lsu_after,
                ..Rc2Options::default()
            },
            ..MaxSatConfig::default()
        };
        let mut solver = MaxSatSolver::with_config(config);
        for _ in 0..512 {
            for (x, y) in [(1, 2), (-1, 2), (1, -2), (-1, -2)] {
                solver.add_soft([Lit::from_dimacs(x), Lit::from_dimacs(y)]);
            }
        }
        assert_eq!(
            solver.solve().as_ref().ok(),
            Some(&MaxSatResult::Optimal),
            "{lsu_after:?}"
        );
        assert_eq!(
            solver.cost().to_rational(),
            Some(BigRational::from_integer(BigInt::from(512)))
        );
        assert_eq!(solver.stats().relax_vars_added, 4, "{lsu_after:?}");
        if lsu_after.is_none() {
            assert_eq!(solver.stats().cores_extracted, 1);
            assert!(solver.stats().sat_calls <= 10, "{:?}", solver.stats());
        }
    }
}

/// A soft clause a hard clause already satisfies is never violated, however
/// many copies of it there are; the optimum is the other clause's weight,
/// and the two copies take one selector between them.
#[test]
fn a_soft_clause_a_hard_clause_satisfies_costs_nothing() {
    let x = Var(0);
    let mut solver = MaxSatSolver::default();
    solver.add_hard([Lit::pos(x)]);
    solver.add_soft_weighted([Lit::pos(x)], Weight::Int(BigInt::from(5)));
    solver.add_soft_weighted([Lit::pos(x), Lit::pos(x)], Weight::Int(BigInt::from(5)));
    solver.add_soft_weighted([Lit::neg(x)], Weight::Int(BigInt::from(1)));
    assert_eq!(solver.solve().as_ref().ok(), Some(&MaxSatResult::Optimal));
    assert_eq!(
        solver.cost().to_rational(),
        Some(BigRational::from_integer(BigInt::from(1)))
    );
    assert_eq!(solver.stats().relax_vars_added, 2);
}

/// A tautological soft clause holds in every model and costs nothing; an
/// empty one is violated in every model and costs its weight, and a clause
/// whose only repeat-free form is satisfiable is satisfied.  One selector
/// for the forced clause, one for the satisfiable one, none for the other
/// two.
#[test]
fn a_tautological_soft_clause_costs_nothing_and_an_empty_one_its_weight() {
    let (x, y, z) = (Var(0), Var(1), Var(2));
    let mut solver = MaxSatSolver::default();
    solver.add_hard([Lit::neg(y)]);
    solver.add_soft_weighted([Lit::pos(x), Lit::neg(x)], Weight::Int(BigInt::from(7)));
    solver.add_soft_weighted([], Weight::Int(BigInt::from(3)));
    solver.add_soft_weighted([Lit::pos(y)], Weight::Int(BigInt::from(2)));
    solver.add_soft_weighted(
        [Lit::pos(x), Lit::pos(x), Lit::neg(z)],
        Weight::Int(BigInt::from(4)),
    );
    assert_eq!(solver.solve().as_ref().ok(), Some(&MaxSatResult::Optimal));
    assert_eq!(
        solver.cost().to_rational(),
        Some(BigRational::from_integer(BigInt::from(5)))
    );
    assert_eq!(solver.stats().relax_vars_added, 2);
}

/// Two copies of a clause whose weights fill `u128` to the last two units:
/// the folded weight is exact.  Three do not fit, and the engine is not
/// reached: the caller routes the instance away, and answers without
/// panicking.
#[test]
fn merged_weights_that_fill_u128_stay_exact() {
    let half = (1u128 << 127) - 1;
    for copies in [2, 3] {
        let x = Var(0);
        let mut solver = MaxSatSolver::default();
        solver.add_hard([Lit::neg(x)]);
        for _ in 0..copies {
            solver.add_soft_weighted([Lit::pos(x)], Weight::Int(BigInt::from(half)));
        }
        let r = solver.solve();
        match r {
            Ok(MaxSatResult::Optimal) => assert_eq!(
                solver.cost().to_int(),
                Some(BigInt::from(half) * BigInt::from(copies))
            ),
            Ok(MaxSatResult::Unknown) => assert_eq!(copies, 3),
            other => panic!("copies {copies}: {other:?}"),
        }
    }
}

/// An instance whose soft clauses repeat: a pool of a few clauses, each
/// repeated with its literals shuffled, a literal repeated inside it, a
/// tautology now and then, an empty clause now and then.
fn repeated_instance(seed: u64) -> Instance {
    let mut rng = Rng(seed.wrapping_mul(0xA24B_0ED1_5C3F_7777) | 1);
    let n = 2 + rng.below(5) as u32;
    let pool: Vec<Vec<Lit>> = (0..1 + rng.below(4))
        .map(|_| random_clause(&mut rng, n, 3))
        .collect();
    let hard: Vec<Vec<Lit>> = (0..rng.below(3))
        .map(|_| random_clause(&mut rng, n, 2))
        .filter(|c| !c.is_empty())
        .collect();
    let soft = (0..25)
        .map(|_| {
            let mut lits = pool[rng.below(pool.len() as u64) as usize].clone();
            for i in (1..lits.len()).rev() {
                let j = rng.below((i + 1) as u64) as usize;
                lits.swap(i, j);
            }
            if !lits.is_empty() && rng.below(3) == 0 {
                let k = rng.below(lits.len() as u64) as usize;
                lits.push(lits[k]);
            }
            if rng.below(8) == 0 {
                let v = Var(rng.below(u64::from(n)) as u32);
                lits.push(Lit::pos(v));
                lits.push(Lit::neg(v));
            }
            if rng.below(10) == 0 {
                lits.clear();
            }
            (lits, Weight::Int(BigInt::from(1 + rng.below(9))))
        })
        .collect();
    Instance { n, hard, soft }
}

/// Repeated, shuffled, tautological and empty soft clauses under every
/// switch combination: the optimum and the model's cost are the ones
/// enumeration gives over the clauses as written.
#[test]
fn repeated_soft_clauses_match_brute_force_under_every_switch_combination() {
    let configs = configs();
    for seed in 0..300u64 {
        let inst = repeated_instance(seed);
        for config in &configs {
            check(&inst, seed, config.clone());
        }
    }
}

/// The same instances with the groups off: one selector per clause as
/// written is the same objective, and enumeration still agrees.
#[test]
fn repeated_soft_clauses_ungrouped_match_brute_force() {
    let config = MaxSatConfig {
        rc2: Rc2Options {
            group_softs: false,
            verify_cores: true,
            ..Rc2Options::default()
        },
        ..MaxSatConfig::default()
    };
    for seed in 0..600u64 {
        check(&repeated_instance(seed), seed, config.clone());
    }
    let with_lsu = MaxSatConfig {
        rc2: Rc2Options {
            group_softs: false,
            verify_cores: true,
            lsu_after: Some(0),
            ..Rc2Options::default()
        },
        ..MaxSatConfig::default()
    };
    for seed in 0..200u64 {
        check(&repeated_instance(seed), seed, with_lsu.clone());
    }
}
