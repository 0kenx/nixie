//! `tests`: tests for `witness_algebraic`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;
use crate::solver::SolverResult;
use num_bigint::BigInt;
use num_rational::BigRational;

fn rat(n: i64) -> BigRational {
    BigRational::from_integer(BigInt::from(n))
}

/// `x` as a polynomial over variable index 0.
fn x_squared_minus_two() -> Polynomial {
    Polynomial::univariate(0, &[rat(-2), rat(0), rat(1)])
}

/// Assert `x² = 2` (as a unit clause) on a fresh solver and return it.
fn solver_with_sqrt2() -> (NlsatSolver, Var) {
    let mut solver = NlsatSolver::new();
    let x = solver.new_arith_var();
    let atom = solver.new_ineq_atom(x_squared_minus_two(), AtomKind::Eq);
    let lit = solver.atom_literal(atom, true);
    solver.add_clause(vec![lit]);
    (solver, x)
}

/// A two-literal Eq disjunction is satisfiable by either disjunct.
/// Regression for multi-literal clause support: the dispatcher
/// historically only ever added units, and the model gate trusted every
/// rational model unconditionally, so nothing exercised (or protected)
/// clauses whose Booleans `decide` picks freely.
#[test]
fn eq_disjunction_clause_is_sat() {
    let mut s = NlsatSolver::new();
    let _x = s.new_arith_var();
    let a = s.new_ineq_atom(Polynomial::univariate(0, &[rat(-2), rat(1)]), AtomKind::Eq);
    let b = s.new_ineq_atom(Polynomial::univariate(0, &[rat(-3), rat(1)]), AtomKind::Eq);
    let la = s.atom_literal(a, true);
    let lb = s.atom_literal(b, true);
    s.add_clause(vec![la, lb]); // x = 2 ∨ x = 3
    assert_eq!(s.solve(), SolverResult::Sat);
}

/// The unsat shape behind the real-division encoding's defining clause:
/// a pinned divisor makes the guard disjunct false, and the identity
/// `2·t − x = 0` contradicts the pinned `t = 5`, `x = 9`. The verdict
/// may be `Unsat` (propagation finds it) or `Unknown` (the Eq-distrust
/// decline) – but NEVER `Sat`: with the guard's polarity inverted, this
/// exact shape produced a wrong `sat` (a rational model trusted on the
/// search's word alone).
#[test]
fn division_shaped_clause_set_never_reports_wrong_sat() {
    let mut s = NlsatSolver::new();
    // Vars: 0 = y, 1 = x, 2 = t.
    let _y = s.new_arith_var();
    let _x = s.new_arith_var();
    let _t = s.new_arith_var();
    let y2 = s.new_ineq_atom(Polynomial::univariate(0, &[rat(-2), rat(1)]), AtomKind::Eq);
    let t5 = s.new_ineq_atom(Polynomial::univariate(2, &[rat(-5), rat(1)]), AtomKind::Eq);
    let x9 = s.new_ineq_atom(Polynomial::univariate(1, &[rat(-9), rat(1)]), AtomKind::Eq);
    // guard disjunct: y = 0
    let y0 = s.new_ineq_atom(Polynomial::univariate(0, &[rat(0), rat(1)]), AtomKind::Eq);
    // identity disjunct: 2·t − x = 0
    let mut id = Polynomial::univariate(2, &[rat(0), rat(2)]);
    // subtract x: coefficient −1 on var 1 – build via arithmetic on polys
    id = Polynomial::sub(&id, &Polynomial::univariate(1, &[rat(0), rat(1)]));
    let ident = s.new_ineq_atom(id, AtomKind::Eq);
    s.add_clause(vec![s.atom_literal(y2, true)]);
    s.add_clause(vec![s.atom_literal(t5, true)]);
    s.add_clause(vec![s.atom_literal(x9, true)]);
    s.add_clause(vec![s.atom_literal(y0, true), s.atom_literal(ident, true)]);
    let verdict = s.solve();
    assert_ne!(
        verdict,
        SolverResult::Sat,
        "y=2, t=5, x=9 falsifies both disjuncts"
    );
}

/// Contradictory Eq units: level-0 theory conflict, `Unsat`.
#[test]
fn contradictory_eq_units_are_unsat() {
    let mut s = NlsatSolver::new();
    let _x = s.new_arith_var();
    let a = s.new_ineq_atom(Polynomial::univariate(0, &[rat(-2), rat(1)]), AtomKind::Eq);
    let b = s.new_ineq_atom(Polynomial::univariate(0, &[rat(-3), rat(1)]), AtomKind::Eq);
    s.add_clause(vec![s.atom_literal(a, true)]);
    s.add_clause(vec![s.atom_literal(b, true)]);
    assert_eq!(s.solve(), SolverResult::Unsat);
}

/// `x² = 2` alone is satisfiable, and the witness the search commits to is
/// an exact algebraic point that really is a root.
#[test]
fn sqrt2_alone_is_sat_with_an_algebraic_witness() {
    let (mut solver, x) = solver_with_sqrt2();
    assert_eq!(solver.solve(), SolverResult::Sat);

    let model = solver
        .get_model()
        .expect("a Sat verdict must carry a model");
    let point = model
        .arith_point(x)
        .expect("x must hold an exact point in the model");
    assert!(
        !point.is_rational(),
        "no rational squares to 2, so the witness must be algebraic: {point:?}"
    );
    assert_eq!(
        point.try_sign_of(&x_squared_minus_two(), x),
        Some(0),
        "the witness must be an exact root of x^2 - 2"
    );
    assert!(
        model.arith_value(x).is_none(),
        "an algebraic witness has no rational value to report"
    );
}

/// `x² = 2 ∧ x > 0` must pick the *right* root: √2, the second (1-based)
/// real root of `x² − 2`, whose isolating bracket contains 1.414.
#[test]
fn sqrt2_positive_branch() {
    let (mut solver, x) = solver_with_sqrt2();
    // x > 0
    let gt = solver.new_ineq_atom(Polynomial::univariate(0, &[rat(0), rat(1)]), AtomKind::Gt);
    let lit = solver.atom_literal(gt, true);
    solver.add_clause(vec![lit]);

    assert_eq!(solver.solve(), SolverResult::Sat);
    let model = solver.get_model().expect("Sat must carry a model");
    let point = model.arith_point(x).expect("x must be pinned");
    let CadPoint::Algebraic { lo, hi, index, .. } = point else {
        panic!("expected an algebraic witness for +√2, got {point:?}");
    };
    assert_eq!(*index, 2, "+√2 is the second real root of x^2 - 2");
    let approx = BigRational::new(BigInt::from(1414), BigInt::from(1000));
    assert!(
        *lo <= approx && approx <= *hi,
        "the isolating bracket [{lo}, {hi}] must contain 1.414"
    );
    assert_eq!(point.try_sign_of(&x_squared_minus_two(), x), Some(0));
}

/// The mirrored branch must pick the *first* root, −√2.
#[test]
fn sqrt2_negative_branch() {
    let (mut solver, x) = solver_with_sqrt2();
    // x < 0
    let lt = solver.new_ineq_atom(Polynomial::univariate(0, &[rat(0), rat(1)]), AtomKind::Lt);
    let lit = solver.atom_literal(lt, true);
    solver.add_clause(vec![lit]);

    assert_eq!(solver.solve(), SolverResult::Sat);
    let model = solver.get_model().expect("Sat must carry a model");
    let point = model.arith_point(x).expect("x must be pinned");
    let CadPoint::Algebraic { lo, hi, index, .. } = point else {
        panic!("expected an algebraic witness for -√2, got {point:?}");
    };
    assert_eq!(*index, 1, "-√2 is the first real root of x^2 - 2");
    let approx = -BigRational::new(BigInt::from(1414), BigInt::from(1000));
    assert!(
        *lo <= approx && approx <= *hi,
        "the isolating bracket [{lo}, {hi}] must contain -1.414"
    );
    assert!(*hi <= rat(0), "the bracket must not reach past 0");
    assert_eq!(point.try_sign_of(&x_squared_minus_two(), x), Some(0));
}

/// `x² = 2 ∧ x = 1` has no real solution at all. The algebraic sampler must
/// never call it `Sat`.
#[test]
fn sqrt2_conflicting_with_a_rational_equality_is_never_sat() {
    let (mut solver, _x) = solver_with_sqrt2();
    // x - 1 = 0
    let eq = solver.new_ineq_atom(Polynomial::univariate(0, &[rat(-1), rat(1)]), AtomKind::Eq);
    let lit = solver.atom_literal(eq, true);
    solver.add_clause(vec![lit]);

    assert_ne!(
        solver.solve(),
        SolverResult::Sat,
        "x^2 = 2 and x = 1 cannot both hold"
    );
}

/// The open cell `(−√2, 0)` is non-empty, and the candidate walk must have
/// a representative *inside* it. This is the end-to-end guard on the
/// touching-bracket bug fixed in `crate::cad_algebraic`: `−√2`'s isolating
/// bracket can end exactly at the rational root `0` contributed by `x < 0`,
/// and an "open sample" taken at that shared endpoint is the root itself,
/// leaving the cell unrepresented and its solutions unfindable.
#[test]
fn an_open_cell_between_an_irrational_and_a_rational_root_is_reachable() {
    let mut solver = NlsatSolver::new();
    // x^2 - 2 < 0
    let lt = solver.new_ineq_atom(x_squared_minus_two(), AtomKind::Lt);
    let l1 = solver.atom_literal(lt, true);
    solver.add_clause(vec![l1]);
    // x < 0
    let neg = solver.new_ineq_atom(Polynomial::from_var(0), AtomKind::Lt);
    let l2 = solver.atom_literal(neg, true);
    solver.add_clause(vec![l2]);

    assert_eq!(
        solver.solve(),
        SolverResult::Sat,
        "every x in (-√2, 0) satisfies both constraints"
    );
}

/// A pure but genuinely infeasible constraint set must come back as a
/// *proof* (`NoRealPoint`), which the caller turns into a theory lemma –
/// not as `Inconclusive`.
#[test]
fn pure_infeasible_set_is_proved_empty_not_inconclusive() {
    let mut solver = NlsatSolver::new();
    let x = solver.new_arith_var();
    // x^2 - 2 = 0
    let eq = solver.new_ineq_atom(x_squared_minus_two(), AtomKind::Eq);
    let lit = solver.atom_literal(eq, true);
    solver.add_clause(vec![lit]);
    // x - 1 = 0
    let eq2 = solver.new_ineq_atom(Polynomial::univariate(0, &[rat(-1), rat(1)]), AtomKind::Eq);
    let lit2 = solver.atom_literal(eq2, true);
    solver.add_clause(vec![lit2]);
    // Assign both atoms true without running the search.
    solver
        .assignment
        .assign(lit, crate::assignment::Justification::Unit);
    solver
        .assignment
        .assign(lit2, crate::assignment::Justification::Unit);

    match solver.sample_algebraic_witness(x) {
        AlgebraicWitness::NoRealPoint(lemma) => {
            assert_eq!(lemma.len(), 2, "both atoms belong to the lemma: {lemma:?}");
        }
        AlgebraicWitness::Found(point) => {
            panic!("no real x satisfies both, yet {point:?} was accepted")
        }
        AlgebraicWitness::Inconclusive => {
            panic!("both constraints are pure and exactly decidable – this is a proof")
        }
    }
}

/// The point checker must *refute* a point that violates an assigned atom,
/// rather than shrugging with "undecided".
#[test]
fn point_check_rejects_a_violating_point() {
    let mut solver = NlsatSolver::new();
    let x = solver.new_arith_var();
    let eq = solver.new_ineq_atom(x_squared_minus_two(), AtomKind::Eq);
    let lit = solver.atom_literal(eq, true);
    solver.add_clause(vec![lit]);
    solver
        .assignment
        .assign(lit, crate::assignment::Justification::Unit);

    // 1 is not a root of x^2 - 2.
    assert_eq!(
        solver.point_satisfies_assigned_atoms(x, &CadPoint::rational(rat(1))),
        Some(false)
    );
    // Its actual roots are.
    let roots = isolate_root_samples(&[x_squared_minus_two()], x);
    for root in &roots {
        assert_eq!(
            solver.point_satisfies_assigned_atoms(x, &root.to_point()),
            Some(true),
            "±√2 satisfy x^2 = 2"
        );
    }
}

/// Regression: `x² = 2 ∧ x·y = 1 ∧ y = 1`. The coupled atom is invisible
/// while `y` is unassigned, so `x` may take √2; once `y = 1` lands, the
/// product is `√2 ≠ 1`. Answering `Sat` here would be a wrong verdict, and
/// the exact-evaluation net exists precisely to stop it.
#[test]
fn coupled_rational_variable_cannot_produce_a_wrong_sat() {
    let mut solver = NlsatSolver::new();
    let x = solver.new_arith_var();
    let y = solver.new_arith_var();

    let eq = solver.new_ineq_atom(x_squared_minus_two(), AtomKind::Eq);
    let l1 = solver.atom_literal(eq, true);
    solver.add_clause(vec![l1]);

    // x*y - 1 = 0
    let xy = Polynomial::sub(
        &Polynomial::mul(&Polynomial::from_var(x), &Polynomial::from_var(y)),
        &Polynomial::constant(rat(1)),
    );
    let eq2 = solver.new_ineq_atom(xy, AtomKind::Eq);
    let l2 = solver.atom_literal(eq2, true);
    solver.add_clause(vec![l2]);

    // y - 1 = 0
    let eq3 = solver.new_ineq_atom(
        Polynomial::sub(&Polynomial::from_var(y), &Polynomial::constant(rat(1))),
        AtomKind::Eq,
    );
    let l3 = solver.atom_literal(eq3, true);
    solver.add_clause(vec![l3]);

    assert_ne!(
        solver.solve(),
        SolverResult::Sat,
        "x^2 = 2, x*y = 1 and y = 1 force x = 1, contradicting x^2 = 2"
    );
}

/// Regression: `x² = 2 ∧ y² = 3 ∧ x·y = 1`. Two algebraic values would
/// leave `x·y − 1` undecidable, so the second one must be refused.
#[test]
fn two_algebraic_variables_cannot_produce_a_wrong_sat() {
    let mut solver = NlsatSolver::new();
    let x = solver.new_arith_var();
    let y = solver.new_arith_var();

    let eq = solver.new_ineq_atom(x_squared_minus_two(), AtomKind::Eq);
    let l1 = solver.atom_literal(eq, true);
    solver.add_clause(vec![l1]);

    // y^2 - 3 = 0
    let y2 = Polynomial::sub(
        &Polynomial::mul(&Polynomial::from_var(y), &Polynomial::from_var(y)),
        &Polynomial::constant(rat(3)),
    );
    let eq2 = solver.new_ineq_atom(y2, AtomKind::Eq);
    let l2 = solver.atom_literal(eq2, true);
    solver.add_clause(vec![l2]);

    // x*y - 1 = 0
    let xy = Polynomial::sub(
        &Polynomial::mul(&Polynomial::from_var(x), &Polynomial::from_var(y)),
        &Polynomial::constant(rat(1)),
    );
    let eq3 = solver.new_ineq_atom(xy, AtomKind::Eq);
    let l3 = solver.atom_literal(eq3, true);
    solver.add_clause(vec![l3]);

    assert_ne!(
        solver.solve(),
        SolverResult::Sat,
        "√2 · √3 = √6 ≠ 1, so this must never be reported satisfiable"
    );
}
