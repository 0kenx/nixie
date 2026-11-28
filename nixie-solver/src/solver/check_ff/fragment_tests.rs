//! `fragment_tests`: tests for `check_ff`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;

#[test]
fn completion_never_uses_the_modulus_as_a_fresh_field_value() {
    let mut manager = TermManager::new();
    let commands = nixie_core::smtlib::parse_script(
        "(declare-fun f ((_ FiniteField 2)) (_ FiniteField 2))
             (declare-const x (_ FiniteField 2))
             (declare-const y (_ FiniteField 2))
             (assert (distinct (f x) (f y)))",
        &mut manager,
    )
    .expect("script");
    let root = commands
        .into_iter()
        .find_map(|command| match command {
            nixie_core::smtlib::Command::Assert(term) => Some(term),
            _ => None,
        })
        .expect("assertion");
    let TermKind::Distinct(args) = &manager.get(root).expect("root").kind else {
        panic!("distinct");
    };
    let mut model = UfffModel::default();
    let mut values = FxHashMap::default();
    for (index, &term) in args.iter().enumerate() {
        let TermKind::Apply { func, args } = &manager.get(term).expect("app").kind else {
            panic!("application");
        };
        model.apps.push((term, *func, args.clone()));
        values.insert(term, BigUint::from(index));
    }
    let field = ff_sort_field(&manager, args[0]).expect("field");
    model.per_field.push((field, values));
    assert!(ufff_complete(&manager, &[root], model).is_none());
}

/// One script's single assertion.
fn assertion_of(script: &str) -> (TermManager, TermId) {
    let mut manager = TermManager::new();
    let commands = nixie_core::smtlib::parse_script(script, &mut manager).expect("script");
    let root = commands
        .into_iter()
        .find_map(|command| match command {
            nixie_core::smtlib::Command::Assert(term) => Some(term),
            _ => None,
        })
        .expect("assertion");
    (manager, root)
}

/// Whether a kind is a Boolean connective the skeleton gives a gate to.
fn is_gate(kind: &TermKind) -> bool {
    matches!(
        kind,
        TermKind::Not(_)
            | TermKind::And(_)
            | TermKind::Or(_)
            | TermKind::Xor(_, _)
            | TermKind::Implies(_, _)
            | TermKind::Ite(_, _, _)
            | TermKind::Distinct(_)
    )
}

/// The distinct gate subterms of a DAG (a visited walk), and how many
/// gate occurrences its spelling as a tree has.
fn gates_dag_and_tree(manager: &TermManager, root: TermId) -> (usize, usize) {
    let mut distinct: FxHashSet<TermId> = FxHashSet::default();
    let mut occurrences = 0usize;
    let mut stack = vec![root];
    while let Some(t) = stack.pop() {
        let Some(term) = manager.get(t) else {
            continue;
        };
        if is_gate(&term.kind) {
            occurrences += 1;
            distinct.insert(t);
        }
        stack.extend(nixie_core::ast::get_children(&term.kind));
    }
    (distinct.len(), occurrences)
}

/// A shared subterm is encoded once. A diamond of fourteen levels –
/// three gates per level, each over gates of the level below and none
/// under its own operator, the top level's `ite` the root – has 40
/// distinct gates below it and three atoms; the encoder mints one
/// variable for each, where the walk that expanded every occurrence
/// minted one per occurrence (exponential in the depth).
#[test]
fn a_shared_subterm_is_encoded_once() {
    let mut a = "(= x #f0m7)".to_string();
    let mut b = "(= y #f0m7)".to_string();
    let mut c = "(= x #f1m7)".to_string();
    for _ in 0..14 {
        let next_a = format!("(and {b} {c})");
        let next_b = format!("(or {a} {c})");
        let next_c = format!("(ite {a} {b} {c})");
        a = next_a;
        b = next_b;
        c = next_c;
    }
    let (mut manager, root) = assertion_of(&format!(
        "(declare-const x (_ FiniteField 7))
             (declare-const y (_ FiniteField 7))
             (assert {c})"
    ));
    let (gates, occurrences) = gates_dag_and_tree(&manager, root);
    assert_eq!(
        gates, 40,
        "three gates per level, less the two the root leaves unused"
    );
    assert!(
        occurrences > 40_000,
        "the tree spelling is where the cost was: {occurrences}"
    );

    let mut sat = SatSolver::new();
    let mut atoms = FxHashMap::default();
    let root_lit = {
        let mut encoder = FfTseitin {
            sat: &mut sat,
            atom_var: &mut atoms,
            encoded: FxHashMap::default(),
        };
        let lit = encoder.encode(root, &mut manager).expect("encoded");
        assert_eq!(
            encoder.encoded.len(),
            gates,
            "one literal per distinct gate"
        );
        lit
    };
    assert_eq!(atoms.len(), 3);
    assert_eq!(sat.num_vars(), 3 + gates);

    // The skeleton still denotes the term: every gate is true when every
    // atom is, and false when every atom is.
    sat.add_clause([root_lit]);
    assert_eq!(sat.solve(), nixie_sat::SolverResult::Sat);
    for &var in atoms.values() {
        sat.add_clause([Lit::neg(var)]);
    }
    assert_eq!(sat.solve(), nixie_sat::SolverResult::Unsat);
}

/// The Boolean term `t` under `value_of` (an FF term of the formula is a
/// variable or a constant of one field; the connectives are the
/// skeleton's own).
fn eval_bool(manager: &TermManager, t: TermId, value_of: &dyn Fn(TermId) -> BigUint) -> bool {
    match &manager.get(t).expect("term").kind {
        TermKind::True => true,
        TermKind::False => false,
        TermKind::Eq(a, b) => value_of(*a) == value_of(*b),
        TermKind::Not(inner) => !eval_bool(manager, *inner, value_of),
        TermKind::And(args) => args.iter().all(|&x| eval_bool(manager, x, value_of)),
        TermKind::Or(args) => args.iter().any(|&x| eval_bool(manager, x, value_of)),
        TermKind::Xor(a, b) => eval_bool(manager, *a, value_of) ^ eval_bool(manager, *b, value_of),
        TermKind::Implies(a, b) => {
            !eval_bool(manager, *a, value_of) || eval_bool(manager, *b, value_of)
        }
        TermKind::Ite(c, a, b) => {
            if eval_bool(manager, *c, value_of) {
                eval_bool(manager, *a, value_of)
            } else {
                eval_bool(manager, *b, value_of)
            }
        }
        TermKind::Distinct(args) => {
            let values: Vec<BigUint> = args.iter().map(|&x| value_of(x)).collect();
            (0..values.len()).all(|i| (i + 1..values.len()).all(|j| values[i] != values[j]))
        }
        other => panic!("not a Boolean term of the skeleton: {other:?}"),
    }
}

/// The encoded skeleton denotes the term over its atoms on every
/// assignment of the field: for each pair of values of the two variables
/// the skeleton, under those atom truths as assumptions, is satisfiable
/// exactly when the term is true. The formulas are random DAGs – a
/// later connective takes earlier terms of the pool as operands, so
/// subterms are shared, which is where an encoding that answered a
/// shared subterm with anything but its own literal would go wrong.
#[test]
fn the_encoded_skeleton_denotes_the_term_over_the_atoms() {
    struct Lcg(u64);
    impl Lcg {
        fn next(&mut self) -> u64 {
            self.0 = self
                .0
                .wrapping_mul(6364136223846793005)
                .wrapping_add(1442695040888963407);
            self.0 >> 33
        }
    }
    let mut rng = Lcg(0x7f5e_1711_0000);
    for _round in 0..400 {
        let mut manager = TermManager::new();
        let sort = manager
            .sorts
            .finite_field(num_bigint::BigUint::from(5u32))
            .expect("prime modulus");
        let field = match manager.sorts.get(sort).map(|s| s.kind.clone()) {
            Some(SortKind::FiniteField(id)) => id,
            _ => panic!("field sort"),
        };
        let x = manager.mk_var("x", sort);
        let y = manager.mk_var("y", sort);
        let consts: Vec<TermId> = (0..3i32)
            .map(|v| manager.mk_ff_const(field, v.into()).expect("constant"))
            .collect();
        let mut ff_terms: Vec<TermId> = vec![x, y];
        ff_terms.extend(consts.iter().copied());
        let pick_ff = |rng: &mut Lcg| ff_terms[(rng.next() % ff_terms.len() as u64) as usize];

        let mut pool: Vec<TermId> = Vec::new();
        for _ in 0..3 {
            let (a, b) = (pick_ff(&mut rng), pick_ff(&mut rng));
            pool.push(manager.mk_eq(a, b));
        }
        pool.push(manager.mk_true());
        pool.push(manager.mk_false());
        let steps = 2 + (rng.next() % 12) as usize;
        for _ in 0..steps {
            let pick = |rng: &mut Lcg| pool[(rng.next() % pool.len() as u64) as usize];
            let count = 1 + (rng.next() % 3) as usize;
            let operands: Vec<TermId> = (0..count).map(|_| pick(&mut rng)).collect();
            let second = operands[count.min(2) - 1];
            let term = match rng.next() % 7 {
                0 => manager.mk_not(operands[0]),
                1 => manager.mk_and(operands.iter().copied()),
                2 => manager.mk_or(operands.iter().copied()),
                3 => manager.mk_xor(operands[0], second),
                4 => manager.mk_implies(operands[0], second),
                5 => manager.mk_ite(operands[0], second, pick(&mut rng)),
                _ => {
                    let args: Vec<TermId> = (0..=count).map(|_| pick_ff(&mut rng)).collect();
                    manager.mk_distinct(args)
                }
            };
            pool.push(term);
        }
        let root = *pool.last().expect("a term");

        let mut sat = SatSolver::new();
        let mut atoms: FxHashMap<TermId, Var> = FxHashMap::default();
        let root_lit = {
            let mut encoder = FfTseitin {
                sat: &mut sat,
                atom_var: &mut atoms,
                encoded: FxHashMap::default(),
            };
            encoder.encode(root, &mut manager).expect("encodable")
        };
        for vx in 0..5u32 {
            for vy in 0..5u32 {
                // Every atom names FF terms: a variable takes its assigned
                // value, anything else is a constant.
                let value_of = |t: TermId| -> BigUint {
                    if t == x {
                        vx.into()
                    } else if t == y {
                        vy.into()
                    } else {
                        match &manager.get(t).expect("ff term").kind {
                            TermKind::FfConst { value, .. } => value.magnitude().clone(),
                            other => panic!("unexpected FF term {other:?}"),
                        }
                    }
                };
                let mut assumptions: Vec<Lit> = atoms
                    .iter()
                    .map(|(&atom, &var)| {
                        if eval_bool(&manager, atom, &value_of) {
                            Lit::pos(var)
                        } else {
                            Lit::neg(var)
                        }
                    })
                    .collect();
                assumptions.push(root_lit);
                let (result, _) = sat.solve_with_assumptions(&assumptions);
                let expected = eval_bool(&manager, root, &value_of);
                assert_eq!(
                    matches!(result, nixie_sat::SolverResult::Sat),
                    expected,
                    "round {_round}: the skeleton disagrees with the term at x = {vx}, y = {vy}"
                );
            }
        }
    }
}

/// Every gate of the skeleton denotes its connective on all operand
/// values: for each connective and each assignment of the atoms (as
/// assumptions), the skeleton is satisfiable with the gate's literal
/// true exactly when the connective is, and with it false exactly when
/// it is not. The three gates that used to be wrong – `xor` (clauses
/// unsatisfiable together), `=>` (its own negation), `ite` (a negated
/// else-branch) – are pinned here by name, independently of the random
/// oracle above.
#[test]
fn every_gate_of_the_skeleton_denotes_its_connective() {
    let mut manager = TermManager::new();
    let sort = manager
        .sorts
        .finite_field(num_bigint::BigUint::from(5u32))
        .expect("prime modulus");
    let field = match manager.sorts.get(sort).map(|s| s.kind.clone()) {
        Some(SortKind::FiniteField(id)) => id,
        _ => panic!("field sort"),
    };
    let x = manager.mk_var("x", sort);
    let y = manager.mk_var("y", sort);
    let zero = manager.mk_ff_const(field, 0.into()).expect("constant");
    let one = manager.mk_ff_const(field, 1.into()).expect("constant");
    let p = manager.mk_eq(x, zero);
    let q = manager.mk_eq(y, zero);
    let r = manager.mk_eq(x, one);
    let gates: [(&str, TermId); 7] = [
        ("not", manager.mk_not(p)),
        ("and", manager.mk_and([p, q])),
        ("or", manager.mk_or([p, q, r])),
        ("xor", manager.mk_xor(p, q)),
        ("=>", manager.mk_implies(p, q)),
        ("ite", manager.mk_ite(p, q, r)),
        // distinct(x, 1, 0) is ¬(x = 1) ∧ ¬(x = 0); 1 ≠ 0 folds away.
        ("distinct", manager.mk_distinct([x, one, zero])),
    ];
    let truth = |gate: &str, p: bool, q: bool, r: bool| match gate {
        "not" => !p,
        "and" => p && q,
        "or" => p || q || r,
        "xor" => p ^ q,
        "=>" => !p || q,
        "ite" => {
            if p {
                q
            } else {
                r
            }
        }
        "distinct" => !p && !r,
        _ => unreachable!(),
    };
    for (name, gate) in gates {
        for bits in 0..8u32 {
            let (pv, qv, rv) = (bits & 1 != 0, bits & 2 != 0, bits & 4 != 0);
            let mut sat = SatSolver::new();
            let mut atoms: FxHashMap<TermId, Var> = FxHashMap::default();
            let gate_lit = {
                let mut encoder = FfTseitin {
                    sat: &mut sat,
                    atom_var: &mut atoms,
                    encoded: FxHashMap::default(),
                };
                encoder.encode(gate, &mut manager).expect("encodable")
            };
            // Every atom of the gate, at its assigned truth.
            let assumptions: Vec<Lit> = atoms
                .iter()
                .map(|(&atom, &var)| {
                    let value = if atom == p {
                        pv
                    } else if atom == q {
                        qv
                    } else {
                        assert_eq!(atom, r, "{name}: an atom the table does not cover");
                        rv
                    };
                    if value { Lit::pos(var) } else { Lit::neg(var) }
                })
                .collect();
            let mut with_true = assumptions.clone();
            with_true.push(gate_lit);
            let (sat_true, _) = sat.solve_with_assumptions(&with_true);
            let mut with_false = assumptions;
            with_false.push(gate_lit.negate());
            let (sat_false, _) = sat.solve_with_assumptions(&with_false);
            let expected = truth(name, pv, qv, rv);
            assert_eq!(
                matches!(sat_true, nixie_sat::SolverResult::Sat),
                expected,
                "{name} with p = {pv}, q = {qv}, r = {rv}: the gate literal true"
            );
            assert_eq!(
                matches!(sat_false, nixie_sat::SolverResult::Sat),
                !expected,
                "{name} with p = {pv}, q = {qv}, r = {rv}: the gate literal false"
            );
        }
    }
}

#[test]
fn field_boolean_encoder_rejects_foreign_atoms_without_a_dispatch_guard() {
    let mut manager = TermManager::new();
    let i = manager.mk_var("i", manager.sorts.int_sort);
    let one = manager.mk_int(1);
    let foreign = manager.mk_eq(i, one);
    let distinct = manager.mk_distinct([i, one]);
    for root in [foreign, distinct] {
        let mut sat = SatSolver::new();
        let mut atoms = FxHashMap::default();
        let mut encoder = FfTseitin {
            sat: &mut sat,
            atom_var: &mut atoms,
            encoded: FxHashMap::default(),
        };
        assert!(encoder.encode(root, &mut manager).is_none());
        assert!(atoms.is_empty());
    }
}
