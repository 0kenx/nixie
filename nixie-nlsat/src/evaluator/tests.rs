//! `tests`: tests for `evaluator`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;

fn rat(n: i64) -> BigRational {
    BigRational::from_integer(BigInt::from(n))
}

/// Small inputs are still enumerated exactly.
#[test]
fn test_pos_divisors_small() {
    let divisors = pos_divisors(BigInt::from(12)).expect("12 is within the budget");
    let mut sorted = divisors;
    sorted.sort();
    assert_eq!(
        sorted,
        vec![1, 2, 3, 4, 6, 12]
            .into_iter()
            .map(BigInt::from)
            .collect::<Vec<_>>()
    );
}

/// A 40-digit prime coefficient used to make this trial-divide ~10²⁰
/// times, i.e. never return. It must now report "cannot enumerate"
/// quickly instead of hanging.
#[test]
fn test_pos_divisors_huge_prime_reports_budget_exhaustion() {
    // 2^127 - 1 (a Mersenne prime): sqrt is ~1.3e19 trial divisions.
    let mersenne = (BigInt::from(1u8) << 127) - BigInt::from(1u8);
    assert_eq!(pos_divisors(mersenne), None);
}

/// Semantic pin: rational roots are still found for ordinary input,
/// and the deflation of a root at zero is exhaustive.
#[test]
fn test_rational_roots_with_multiplicity_at_zero() {
    // x^3 * (x - 2) = x^4 - 2x^3, roots 0 (multiplicity 3) and 2.
    let int_coeffs: Vec<BigInt> = vec![0, 0, 0, -2, 1].into_iter().map(BigInt::from).collect();
    let poly = Polynomial::from_coeffs_int(&[(1, &[(0, 4)]), (-2, &[(0, 3)])]);
    let roots = rational_roots_from_int_coeffs(&poly, 0, &int_coeffs);
    assert_eq!(roots, vec![rat(0), rat(2)]);
}

#[test]
fn test_sign() {
    assert_eq!(Sign::from_value(&rat(5)), Sign::Positive);
    assert_eq!(Sign::from_value(&rat(0)), Sign::Zero);
    assert_eq!(Sign::from_value(&rat(-3)), Sign::Negative);

    assert_eq!(Sign::Positive.to_i8(), Some(1));
    assert_eq!(Sign::Zero.to_i8(), Some(0));
    assert_eq!(Sign::Negative.to_i8(), Some(-1));
    assert_eq!(Sign::Unknown.to_i8(), None);
}

#[test]
fn test_sign_satisfies() {
    assert_eq!(Sign::Zero.satisfies(AtomKind::Eq), Some(true));
    assert_eq!(Sign::Positive.satisfies(AtomKind::Eq), Some(false));
    assert_eq!(Sign::Negative.satisfies(AtomKind::Lt), Some(true));
    assert_eq!(Sign::Positive.satisfies(AtomKind::Gt), Some(true));
    assert_eq!(Sign::Unknown.satisfies(AtomKind::Eq), None);
}

#[test]
fn test_evaluator_basic() {
    let mut eval = Evaluator::new();

    // p(x) = x - 2 using from_coeffs_int: [(coeff, [(var, power)])]
    let poly = Polynomial::from_coeffs_int(&[(1, &[(0, 1)]), (-2, &[])]);

    let mut assignment = FxHashMap::default();
    assignment.insert(0, rat(5));

    let result = eval.evaluate(&poly, &assignment);
    assert_eq!(result, Some(rat(3)));

    assert_eq!(eval.sign(&poly, &assignment), Sign::Positive);
}

#[test]
fn test_evaluator_missing_var() {
    let mut eval = Evaluator::new();

    // p(x, y) = x + y
    let poly = Polynomial::from_coeffs_int(&[(1, &[(0, 1)]), (1, &[(1, 1)])]);

    let mut assignment = FxHashMap::default();
    assignment.insert(0, rat(5));
    // y is not assigned

    let result = eval.evaluate(&poly, &assignment);
    assert_eq!(result, None);
    assert_eq!(eval.sign(&poly, &assignment), Sign::Unknown);
}

#[test]
fn test_find_linear_root() {
    let eval = Evaluator::new();

    // p(x) = 2x - 6 = 0 => x = 3
    let poly = Polynomial::from_coeffs_int(&[(2, &[(0, 1)]), (-6, &[])]);

    let roots = eval.find_roots(&poly, 0);
    assert_eq!(roots.len(), 1);
    assert_eq!(roots[0], rat(3));
}

#[test]
fn test_find_quadratic_roots() {
    let eval = Evaluator::new();

    // p(x) = x^2 - 4 = 0 => x = -2, 2
    let poly = Polynomial::from_coeffs_int(&[(1, &[(0, 2)]), (-4, &[])]);

    let roots = eval.find_roots(&poly, 0);
    assert_eq!(roots.len(), 2);
    assert_eq!(roots[0], rat(-2));
    assert_eq!(roots[1], rat(2));
}

#[test]
fn test_find_quadratic_roots_one_root() {
    let eval = Evaluator::new();

    // p(x) = x^2 - 2x + 1 = (x-1)^2 = 0 => x = 1
    let poly = Polynomial::from_coeffs_int(&[(1, &[(0, 2)]), (-2, &[(0, 1)]), (1, &[])]);

    let roots = eval.find_roots(&poly, 0);
    assert_eq!(roots.len(), 1);
    assert_eq!(roots[0], rat(1));
}

#[test]
fn test_find_quadratic_roots_no_roots() {
    let eval = Evaluator::new();

    // p(x) = x^2 + 1 = 0 => no real roots
    let poly = Polynomial::from_coeffs_int(&[(1, &[(0, 2)]), (1, &[])]);

    let roots = eval.find_roots(&poly, 0);
    assert_eq!(roots.len(), 0);
}

// ======== atom_constraint / feasible_region (previously an all-reals stub) ========

fn ineq_atom(poly: Polynomial, kind: AtomKind) -> Atom {
    let max_var = poly.vars().into_iter().max().unwrap_or(0);
    Atom::Ineq(IneqAtom {
        kind,
        factors: vec![crate::types::PolyFactor {
            poly,
            is_even: false,
        }],
        max_var,
        bool_var: 0,
    })
}

#[test]
fn test_atom_constraint_linear_gt_is_open_ray() {
    let mut eval = Evaluator::new();
    // x - 2 > 0  ⇔  x > 2.
    let atom = ineq_atom(
        Polynomial::from_coeffs_int(&[(1, &[(0, 1)]), (-2, &[])]),
        AtomKind::Gt,
    );
    let assignment = FxHashMap::default();
    let region = eval.feasible_region(0, &[&atom], &[true], &assignment);

    // Previously this returned all reals (unconstrained); it must now be
    // the open ray (2, ∞).
    assert!(!region.is_reals(), "x > 2 must actually constrain x");
    assert!(region.contains(&rat(3)), "3 satisfies x > 2");
    assert!(
        !region.contains(&rat(2)),
        "2 does not satisfy x > 2 (strict)"
    );
    assert!(!region.contains(&rat(1)), "1 does not satisfy x > 2");
}

#[test]
fn test_atom_constraint_intersection_bounds_variable() {
    let mut eval = Evaluator::new();
    // x > 0  and  x - 4 < 0  ⇒  0 < x < 4.
    let gt = ineq_atom(Polynomial::from_coeffs_int(&[(1, &[(0, 1)])]), AtomKind::Gt);
    let lt = ineq_atom(
        Polynomial::from_coeffs_int(&[(1, &[(0, 1)]), (-4, &[])]),
        AtomKind::Lt,
    );
    let assignment = FxHashMap::default();
    let region = eval.feasible_region(0, &[&gt, &lt], &[true, true], &assignment);

    assert!(region.contains(&rat(2)), "2 ∈ (0, 4)");
    assert!(!region.contains(&rat(0)), "0 ∉ (0, 4)");
    assert!(!region.contains(&rat(4)), "4 ∉ (0, 4)");
    assert!(!region.contains(&rat(5)), "5 ∉ (0, 4)");
}

#[test]
fn test_atom_constraint_negated_polarity() {
    let mut eval = Evaluator::new();
    // ¬(x - 2 > 0)  ⇔  x ≤ 2.
    let atom = ineq_atom(
        Polynomial::from_coeffs_int(&[(1, &[(0, 1)]), (-2, &[])]),
        AtomKind::Gt,
    );
    let assignment = FxHashMap::default();
    let region = eval.feasible_region(0, &[&atom], &[false], &assignment);

    assert!(region.contains(&rat(2)), "2 satisfies x ≤ 2");
    assert!(region.contains(&rat(1)), "1 satisfies x ≤ 2");
    assert!(!region.contains(&rat(3)), "3 does not satisfy x ≤ 2");
}

#[test]
fn test_atom_constraint_irrational_root_is_sound_overapprox() {
    let mut eval = Evaluator::new();
    // x^2 - 2 > 0 has irrational roots ±√2; the exact rational-root path
    // cannot place the boundaries, so the region must stay a sound
    // over-approximation (all reals) rather than wrongly excluding, say, 2.
    let atom = ineq_atom(
        Polynomial::from_coeffs_int(&[(1, &[(0, 2)]), (-2, &[])]),
        AtomKind::Gt,
    );
    let assignment = FxHashMap::default();
    let region = eval.feasible_region(0, &[&atom], &[true], &assignment);
    assert!(
        region.contains(&rat(2)),
        "x = 2 satisfies x^2 > 2 and must remain feasible"
    );
}

#[test]
fn test_integer_sqrt() {
    assert_eq!(integer_sqrt(&BigInt::from(0)), Some(BigInt::from(0)));
    assert_eq!(integer_sqrt(&BigInt::from(1)), Some(BigInt::from(1)));
    assert_eq!(integer_sqrt(&BigInt::from(4)), Some(BigInt::from(2)));
    assert_eq!(integer_sqrt(&BigInt::from(9)), Some(BigInt::from(3)));
    assert_eq!(integer_sqrt(&BigInt::from(16)), Some(BigInt::from(4)));
    assert_eq!(integer_sqrt(&BigInt::from(25)), Some(BigInt::from(5)));
    assert_eq!(integer_sqrt(&BigInt::from(100)), Some(BigInt::from(10)));

    // Not perfect squares
    assert_eq!(integer_sqrt(&BigInt::from(2)), None);
    assert_eq!(integer_sqrt(&BigInt::from(3)), None);
    assert_eq!(integer_sqrt(&BigInt::from(5)), None);
    assert_eq!(integer_sqrt(&BigInt::from(10)), None);

    // Negative
    assert_eq!(integer_sqrt(&BigInt::from(-1)), None);
}
