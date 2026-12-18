//! Soundness regressions for the gate-congruence closure
//! (`solver/congruence/closure.rs`), in the solver's own detection path.

use nixie_sat::{Solver, SolverConfig, SolverResult};

/// The pre-search equivalence round, where the closure runs.
fn closure_solver() -> Solver {
    Solver::with_config(SolverConfig {
        enable_equiv_substitution: true,
        els_presearch: true,
        enable_lucky: false,
        ..SolverConfig::default()
    })
}

/// The clauses of `o = a ⊕ b ⊕ c`: one per assignment that falsifies it.
fn add_parity3(solver: &mut Solver, a: i32, b: i32, c: i32, o: i32) {
    for bits in 0..8u32 {
        let (va, vb, vc) = (bits & 1, bits >> 1 & 1, bits >> 2 & 1);
        let vo = (va ^ vb ^ vc) ^ 1;
        let lit = |var: i32, value: u32| {
            if value == 0 { var } else { -var }
        };
        solver.add_clause_dimacs(&[lit(a, va), lit(b, vb), lit(c, vc), lit(o, vo)]);
    }
}

/// A parity over three inputs reaches the closure as a gate with three
/// inputs.  The first version of the rewritten branch only put two-input
/// parities into the congruence table and let a wider one fall through to
/// the "one input left" case, merging the output with its first input:
/// `bench_13449.smt2` (sat) came out `unsat`.  Here `o = a ⊕ b ⊕ c` with
/// `a ≠ b` – through ternary clauses and a unit, so that no binary
/// equivalence collapses the gate before the closure sees it whole – is
/// satisfiable (`a = 0`, `b = 1`, `c = 0`, `o = 1`); the readings are
/// processed with `a` as the first output, and the merge the bug makes
/// first, `a ≡ b`, contradicts the two clauses.
#[test]
fn a_three_input_parity_keeps_its_output_apart_from_its_inputs() {
    let mut solver = closure_solver();
    for _ in 0..5 {
        solver.new_var();
    }
    // `a` 1, `b` 2, `c` 3, `o` 4, `d` 5.
    add_parity3(&mut solver, 1, 2, 3, 4);
    solver.add_clause_dimacs(&[5]);
    solver.add_clause_dimacs(&[1, 2, -5]);
    solver.add_clause_dimacs(&[-1, -2, -5]);
    assert_eq!(solver.solve(), SolverResult::Sat);
    assert!(
        solver.stats().congruence_merges > 0,
        "the closure ran on the parity"
    );
}

/// xorshift64*, so the circuits are the same on every run.
struct Rng(u64);
impl Rng {
    fn next(&mut self) -> u64 {
        let mut x = self.0;
        x ^= x >> 12;
        x ^= x << 25;
        x ^= x >> 27;
        self.0 = x;
        x.wrapping_mul(0x2545_F491_4F6C_DD1D)
    }
    fn below(&mut self, n: u64) -> u64 {
        self.next() % n
    }
}

/// The clauses that define `o` as the gate of `ins` (DIMACS literals).
fn define(kind: &str, o: i32, ins: &[i32]) -> Vec<Vec<i32>> {
    let n = |l: i32| -l;
    match kind {
        "and" => vec![
            vec![n(ins[0]), n(ins[1]), o],
            vec![n(o), ins[0]],
            vec![n(o), ins[1]],
        ],
        "or" => vec![
            vec![ins[0], ins[1], n(o)],
            vec![o, n(ins[0])],
            vec![o, n(ins[1])],
        ],
        "and3" => vec![
            vec![n(ins[0]), n(ins[1]), n(ins[2]), o],
            vec![n(o), ins[0]],
            vec![n(o), ins[1]],
            vec![n(o), ins[2]],
        ],
        "xor" => vec![
            vec![n(o), ins[0], ins[1]],
            vec![n(o), n(ins[0]), n(ins[1])],
            vec![o, n(ins[0]), ins[1]],
            vec![o, ins[0], n(ins[1])],
        ],
        "xor3" => {
            // `o = i0 ⊕ i1 ⊕ i2`: one clause per falsifying assignment.
            let mut c = Vec::new();
            for bits in 0..8u32 {
                let (a, b, d) = (bits & 1, bits >> 1 & 1, bits >> 2 & 1);
                // The clause is falsified where the signed inputs carry the
                // pattern and `o` carries the parity.
                let oo = a ^ b ^ d ^ 1;
                let lit = |var: i32, value: u32| if value == 0 { var } else { -var };
                let sgn = |l: i32| u32::from(l < 0);
                c.push(vec![
                    lit(ins[0].abs(), a ^ sgn(ins[0])),
                    lit(ins[1].abs(), b ^ sgn(ins[1])),
                    lit(ins[2].abs(), d ^ sgn(ins[2])),
                    lit(o.abs(), oo ^ sgn(o)),
                ]);
            }
            c
        }
        "ite" => vec![
            vec![n(o), n(ins[0]), ins[1]],
            vec![n(o), ins[0], ins[2]],
            vec![o, n(ins[0]), n(ins[1])],
            vec![o, ins[0], n(ins[2])],
        ],
        _ => unreachable!(),
    }
}

struct Circuit {
    n: usize,
    clauses: Vec<Vec<i32>>,
}

/// A random circuit of two- and three-input gates, some with a defining
/// clause removed, some with extra clauses – the family of the closure's
/// own property test, through the solver's clause scan instead of fed to
/// the engine as gates.
fn circuit(seed: u64) -> Circuit {
    let mut rng = Rng(seed.wrapping_mul(0x9E37_79B9_7F4A_7C15) | 1);
    let n_in = 2 + rng.below(3) as usize;
    let n_gates = 1 + rng.below(6) as usize;
    let n = n_in + n_gates;
    let mut clauses = Vec::new();
    for g in 0..n_gates {
        let o = (n_in + g + 1) as i32;
        let mut kind =
            ["and", "xor", "ite", "or", "and", "xor", "xor3", "and3"][rng.below(8) as usize];
        if matches!(kind, "ite" | "xor3" | "and3") && n_in + g < 3 {
            kind = "and";
        }
        let arity = if matches!(kind, "ite" | "xor3" | "and3") {
            3
        } else {
            2
        };
        let mut ins: Vec<i32> = Vec::new();
        while ins.len() < arity {
            let cand = (1 + rng.below((n_in + g) as u64)) as i32;
            let cand = if rng.below(100) < 30 { -cand } else { cand };
            if ins.iter().all(|&l| l.abs() != cand.abs()) {
                ins.push(cand);
            }
        }
        clauses.extend(define(kind, o, &ins));
    }
    if rng.below(100) < 20 && !clauses.is_empty() {
        let i = rng.below(clauses.len() as u64) as usize;
        clauses.remove(i);
    }
    for _ in 0..rng.below(4) {
        let k = 1 + rng.below(3);
        let mut c: Vec<i32> = Vec::new();
        while c.len() < k as usize {
            let cand = (1 + rng.below(n as u64)) as i32;
            let cand = if rng.below(100) < 50 { -cand } else { cand };
            if c.iter().all(|&l| l.abs() != cand.abs()) {
                c.push(cand);
            }
        }
        clauses.push(c);
    }
    Circuit { n, clauses }
}

/// Every assignment satisfying all the clauses.
fn models(c: &Circuit) -> Vec<Vec<bool>> {
    let mut out = Vec::new();
    for bits in 0..(1u32 << c.n) {
        let asg: Vec<bool> = (0..c.n).map(|v| bits >> v & 1 == 1).collect();
        if c.clauses.iter().all(|cl| {
            cl.iter()
                .any(|&l| asg[(l.unsigned_abs() - 1) as usize] == (l > 0))
        }) {
            out.push(asg);
        }
    }
    out
}

/// Through the solver's own clause scan – parity classes, wide ANDs, ITEs –
/// the closure's verdict is brute force's verdict, and a returned model
/// satisfies every clause.  (The engine's own property test feeds it gates;
/// this one checks that the gates the scan finds deserve the name.)
#[test]
fn random_circuits_agree_with_brute_force_through_the_clause_scan() {
    let mut refuted = 0usize;
    let mut with_model = 0usize;
    for seed in 0..20_000u64 {
        let cir = circuit(seed);
        let models = models(&cir);
        let mut solver = closure_solver();
        for _ in 0..cir.n {
            solver.new_var();
        }
        for cl in &cir.clauses {
            solver.add_clause_dimacs(cl);
        }
        let result = solver.solve();
        match (models.is_empty(), result) {
            (true, SolverResult::Unsat) => refuted += 1,
            (true, SolverResult::Sat) => {
                panic!(
                    "seed {seed}: sat on an unsatisfiable circuit: {:?}",
                    cir.clauses
                )
            }
            (true, SolverResult::Unknown) => {}
            (false, SolverResult::Unsat) => {
                panic!(
                    "seed {seed}: unsat on a satisfiable circuit: {:?}",
                    cir.clauses
                )
            }
            (false, SolverResult::Sat) => {
                with_model += 1;
                for cl in &cir.clauses {
                    assert!(
                        cl.iter().any(|&l| {
                            let v = nixie_sat::Var::new(l.unsigned_abs() - 1);
                            let value = solver.model_value(v);
                            value
                                == if l > 0 {
                                    nixie_sat::LBool::True
                                } else {
                                    nixie_sat::LBool::False
                                }
                        }),
                        "seed {seed}: clause {cl:?} fails in the model"
                    );
                }
            }
            (false, SolverResult::Unknown) => {}
        }
    }
    assert!(
        refuted > 100 && with_model > 1_000,
        "refuted {refuted}, with model {with_model}"
    );
}
