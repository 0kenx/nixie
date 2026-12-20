//! `tests`: tests for `lia`, kept in a file of their own so the production
//! module holds no test code (issue #64).

use super::*;
use nixie_core::sort::SortKind;
use nixie_proof::farkas::Certificate;
use num_bigint::BigUint;
use num_traits::Zero;
use std::collections::BTreeMap;

fn setup() -> (TermManager, TermId, TermId, TermId) {
    let mut manager = TermManager::new();
    let x = manager.mk_var("x", manager.sorts.int_sort);
    let y = manager.mk_var("y", manager.sorts.int_sort);
    let z = manager.mk_var("z", manager.sorts.int_sort);
    (manager, x, y, z)
}

/// The certificates of a lemma, each re-checked here: the constraint count
/// and the summand count, summed over the branches.
fn checked(lemma: &[(TermId, bool)], manager: &TermManager) -> Option<(usize, usize)> {
    let certificates = lia_lemma_certificates(lemma, manager)?;
    let mut constraints = 0;
    let mut summands = 0;
    for (problem, certificate) in &certificates {
        assert_eq!(verify(problem, certificate), Ok(()));
        constraints += problem.constraints.len();
        summands += certificate.terms.len();
    }
    Some((constraints, summands))
}

/// Entries are (atom, clause-literal polarity): polarity `false` asserts the
/// atom in the negated conjunction.
#[test]
fn a_bound_collision_refutes_by_a_checked_certificate() {
    let (mut m, x, _, _) = setup();
    let three = m.mk_int(3);
    let one = m.mk_int(1);
    let ge = m.mk_ge(x, three);
    let le = m.mk_le(x, one);
    // Clause ¬(x ≥ 3) ∨ ¬(x ≤ 1): conjunction `x ≥ 3 ∧ x ≤ 1`.
    assert_eq!(checked(&[(ge, false), (le, false)], &m), Some((2, 2)));
    assert!(verify_lia_lemma(&[(ge, false), (le, false)], &m));
}

#[test]
fn a_feasible_conjunction_has_no_certificate() {
    let (mut m, x, _, _) = setup();
    let zero = m.mk_int(0);
    let five = m.mk_int(5);
    let ge = m.mk_ge(x, zero);
    let le = m.mk_le(x, five);
    assert_eq!(checked(&[(ge, false), (le, false)], &m), None);
}

#[test]
fn an_equality_is_taken_through_the_half_the_sum_needs() {
    let (mut m, x, _, _) = setup();
    let one = m.mk_int(1);
    let two = m.mk_int(2);
    let four = m.mk_int(4);
    let five = m.mk_int(5);
    let six = m.mk_int(6);
    let e1 = m.mk_eq(x, one);
    let e2 = m.mk_eq(x, two);
    // `x = 1 ∧ x = 2`: four facts (two per equality), two in the sum.
    assert_eq!(checked(&[(e1, false), (e2, false)], &m), Some((4, 2)));
    // A positive equality literal negates to a disequality, beside two
    // negated bounds: `x ≠ 5 ∧ x ≤ 4 ∧ x ≥ 6` is unsatisfiable on both
    // branches of `x ≠ 5` – three facts per branch, two in each sum.
    let ne = m.mk_eq(x, five);
    let le = m.mk_le(x, four);
    let ge = m.mk_ge(x, six);
    assert_eq!(
        checked(&[(ne, true), (le, false), (ge, false)], &m),
        Some((6, 4))
    );
    // `x ≠ 5 ∧ x ≤ 4` has the solution `x = 4` on the low branch.
    assert_eq!(checked(&[(ne, true), (le, false)], &m), None);
}

#[test]
fn a_strict_bound_tightens_over_the_integers_and_stays_strict_over_the_reals() {
    // `x < 1 ∧ x ≥ 1` over the integers: `x − 1 < 0` tightens to `x ≤ 0`.
    let (mut m, x, _, _) = setup();
    let one = m.mk_int(1);
    let lt = m.mk_lt(x, one);
    let ge = m.mk_ge(x, one);
    assert_eq!(checked(&[(lt, false), (ge, false)], &m), Some((2, 2)));
    // Over the reals the same two atoms are refuted by strictness alone:
    // the sum is the strict `0 < 0`.
    let mut real = TermManager::new();
    let r = real.mk_var("r", real.sorts.real_sort);
    let one = real.mk_int(1);
    let lt = real.mk_lt(r, one);
    let gt = real.mk_gt(r, one);
    assert_eq!(checked(&[(lt, false), (gt, false)], &real), Some((2, 2)));
    // Control: closed bounds over the reals meet at `r = 1`.
    let le = real.mk_le(r, one);
    let ge = real.mk_ge(r, one);
    assert_eq!(checked(&[(le, false), (ge, false)], &real), None);
}

#[test]
fn a_substituted_equality_joins_the_sum_with_either_sign() {
    let (mut m, x, y, z) = setup();
    let one = m.mk_int(1);
    let two = m.mk_int(2);
    let five = m.mk_int(5);
    let six = m.mk_int(6);
    // `y ≥ x + 2 ∧ x ≥ 5 ∧ y ≤ 6`: after `x` goes, `y ≥ 7 ∧ y ≤ 6`.
    let x_plus_2 = m.mk_add([x, two]);
    let ge1 = m.mk_ge(y, x_plus_2);
    let ge2 = m.mk_ge(x, five);
    let le = m.mk_le(y, six);
    assert_eq!(
        checked(&[(ge1, false), (ge2, false), (le, false)], &m),
        Some((3, 3))
    );
    // A cycle that needs unequal multipliers: `x ≥ 2y ∧ y ≥ z + 1 ∧ x ≤ 2z − 1`,
    // refuted by two, two and one times its facts.
    let two_y = m.mk_mul([two, y]);
    let c0 = m.mk_ge(x, two_y);
    let z_plus_1 = m.mk_add([z, one]);
    let c1 = m.mk_ge(y, z_plus_1);
    let two_z = m.mk_mul([two, z]);
    let two_z_minus_1 = m.mk_sub(two_z, one);
    let c2 = m.mk_le(x, two_z_minus_1);
    assert_eq!(
        checked(&[(c0, false), (c1, false), (c2, false)], &m),
        Some((3, 3))
    );
}

#[test]
fn a_parity_conflict_refutes_by_cuts() {
    // `x = 2y+1 ∧ x = 2z` is integer-infeasible but feasible over the
    // rationals: no Farkas certificate exists, and the search derives two
    // cuts – half of the `≤` half of one equality with half of the `≥` half
    // of the other, each way round – whose sum is `0 ≤ −1`.
    let (mut m, x, y, z) = setup();
    let one = m.mk_int(1);
    let two = m.mk_int(2);
    let two_y = m.mk_mul([two, y]);
    let sum1 = m.mk_add([two_y, one]);
    let e1 = m.mk_eq(x, sum1);
    let two_z = m.mk_mul([two, z]);
    let e2 = m.mk_eq(x, two_z);
    let certificates = lia_lemma_certificates(&[(e1, false), (e2, false)], &m)
        .expect("the parity conflict has a cut certificate");
    assert_eq!(certificates.len(), 1);
    let (problem, certificate) = &certificates[0];
    assert_eq!(verify(problem, certificate), Ok(()));
    assert_eq!(problem.constraints.len(), 4);
    assert_eq!(certificate.cuts.len(), 2, "{certificate}");
    assert_eq!(certificate.terms.len(), 2, "{certificate}");
    // Each cut is half of one equality's half with half of the other's.
    for cut in &certificate.cuts {
        assert_eq!(cut.denominator, BigUint::from(2u32));
        assert_eq!(cut.terms.len(), 2);
    }
}

/// The shapes of the QF_LIA families that stayed `unknown` with a Farkas
/// certificate alone: `gcd` cuts of one fact, of an elimination row, and of
/// equalities combined.
#[test]
fn gcd_cuts_refute_what_the_farkas_search_declined() {
    // `cut_lemma_01_001`: `2x₄ − 2x₇ − 2x₈ < 2` is `x₄ − x₇ − x₈ ≤ 0`, and
    // `−x₃ + x₈ − 2x₄ + x₇ ≤ −1` with `x₃ + x₈ + x₇ ≤ 0` give
    // `x₈ − x₄ + x₇ ≤ −1`: together `0 ≤ −1`.
    let mut m = TermManager::new();
    let v: Vec<TermId> = ["x3", "x4", "x7", "x8"]
        .iter()
        .map(|name| m.mk_var(name, m.sorts.int_sort))
        .collect();
    let two = m.mk_int(2);
    let minus_two = m.mk_int(-2);
    let one = m.mk_int(1);
    let minus_one = m.mk_int(-1);
    let zero = m.mk_int(0);
    let f1 = {
        let a = m.mk_mul([two, v[1]]);
        let b = m.mk_mul([minus_two, v[2]]);
        let c = m.mk_mul([minus_two, v[3]]);
        let sum = m.mk_add([a, b, c]);
        m.mk_ge(sum, two)
    };
    let f2 = m.mk_le(one, v[1]);
    let f3 = {
        let b = m.mk_mul([minus_two, v[1]]);
        let neg_x3 = m.mk_neg(v[0]);
        let sum = m.mk_add([neg_x3, v[3]]);
        let sum = m.mk_add([sum, b]);
        let sum = m.mk_add([sum, v[2]]);
        m.mk_le(sum, minus_one)
    };
    let f4 = {
        let sum = m.mk_add([v[0], v[3]]);
        let sum = m.mk_add([sum, v[2]]);
        m.mk_le(sum, zero)
    };
    // The clause's first two literals are negations of their atoms.
    let certificates =
        lia_lemma_certificates(&[(f1, true), (f2, true), (f3, false), (f4, false)], &m)
            .expect("the cut lemma has a certificate");
    assert_eq!(verify(&certificates[0].0, &certificates[0].1), Ok(()));
    assert!(certificates[0].1.cuts.len() >= 2, "{}", certificates[0].1);

    // `3x + 3y = 1`: a third of each half.
    let (mut m, x, y, _) = setup();
    let three = m.mk_int(3);
    let three_x = m.mk_mul([three, x]);
    let three_y = m.mk_mul([three, y]);
    let sum = m.mk_add([three_x, three_y]);
    let one = m.mk_int(1);
    let e = m.mk_eq(sum, one);
    let certificates = lia_lemma_certificates(&[(e, false)], &m).expect("gcd of the equality");
    assert_eq!(verify(&certificates[0].0, &certificates[0].1), Ok(()));
    assert_eq!(certificates[0].1.cuts.len(), 2);

    // `x1 + x2 = 8 ∧ x1 = 3x3 ∧ x2 = 6x4`: `3x3 + 6x4 = 8`.
    let mut m = TermManager::new();
    let v: Vec<TermId> = ["x1", "x2", "x3", "x4"]
        .iter()
        .map(|name| m.mk_var(name, m.sorts.int_sort))
        .collect();
    let three = m.mk_int(3);
    let six = m.mk_int(6);
    let eight = m.mk_int(8);
    let e1 = {
        let sum = m.mk_add([v[0], v[1]]);
        m.mk_eq(sum, eight)
    };
    let three_x3 = m.mk_mul([three, v[2]]);
    let e2 = m.mk_eq(v[0], three_x3);
    let six_x4 = m.mk_mul([six, v[3]]);
    let e3 = m.mk_eq(v[1], six_x4);
    let certificates = lia_lemma_certificates(&[(e1, false), (e2, false), (e3, false)], &m)
        .expect("three equalities combine to a gcd cut");
    assert_eq!(verify(&certificates[0].0, &certificates[0].1), Ok(()));

    // `tightrhombus-273-245-0` is past this search: `0 ≤ 2730x − 2451y ≤ 9`
    // and `1 ≤ 2731x − 2450y ≤ 10` leave the rationals a sliver with `y`
    // between `−4.2` and `5.3`, and the two cuts the elimination rows admit
    // (`y ≤ 5`, `y ≥ −4`) do not close it. A deeper cut, or the solver's
    // own, would; the gate declines.
    let mut m = TermManager::new();
    let x = m.mk_var("x", m.sorts.int_sort);
    let y = m.mk_var("y", m.sorts.int_sort);
    let c2730 = m.mk_int(2730);
    let c2451 = m.mk_int(2451);
    let a = m.mk_mul([c2730, x]);
    let b = m.mk_mul([c2451, y]);
    let u = m.mk_sub(a, b);
    let c2731 = m.mk_int(2731);
    let c2450 = m.mk_int(2450);
    let a = m.mk_mul([c2731, x]);
    let b = m.mk_mul([c2450, y]);
    let w = m.mk_sub(a, b);
    let zero = m.mk_int(0);
    let nine = m.mk_int(9);
    let one = m.mk_int(1);
    let ten = m.mk_int(10);
    let atoms = [
        m.mk_le(zero, u),
        m.mk_le(u, nine),
        m.mk_le(one, w),
        m.mk_le(w, ten),
    ];
    let lemma: Vec<(TermId, bool)> = atoms.iter().map(|&a| (a, false)).collect();
    assert_eq!(checked(&lemma, &m), None);
}

#[test]
fn a_chain_of_bounds_refutes_however_long() {
    // `x_{i+1} ≥ x_i + 1` round a cycle of 300 variables: each elimination
    // pairs one bound with one, so the rows never multiply and the round
    // budget, not the row cap, is the one to stay under.
    let mut m = TermManager::new();
    let n = 300u32;
    let vars: Vec<TermId> = (0..n)
        .map(|i| m.mk_var(&format!("c{i}"), m.sorts.int_sort))
        .collect();
    let one = m.mk_int(1);
    let mut lemma = Vec::new();
    for i in 0..n {
        let next = vars[((i + 1) % n) as usize];
        let plus_1 = m.mk_add([vars[i as usize], one]);
        lemma.push((m.mk_ge(next, plus_1), false));
    }
    let (constraints, summands) = checked(&lemma, &m).expect("the cycle has no solution");
    assert_eq!(constraints, n as usize);
    assert_eq!(summands, n as usize);
}

#[test]
fn an_int_sorted_application_is_a_variable_of_the_problem() {
    // `(f x) = 1 ∧ (f x) = 2`: the arithmetic alone forbids both, whatever
    // `f` is.
    let mut m = TermManager::new();
    let x = m.mk_var("x", m.sorts.int_sort);
    let one = m.mk_int(1);
    let two = m.mk_int(2);
    let f = m.mk_apply("f", [x], m.sorts.int_sort);
    let e1 = m.mk_eq(f, one);
    let e2 = m.mk_eq(f, two);
    assert_eq!(checked(&[(e1, false), (e2, false)], &m), Some((4, 2)));
}

#[test]
fn a_nonlinear_atom_declines_the_lemma() {
    let (mut m, x, y, _) = setup();
    let zero = m.mk_int(0);
    let one = m.mk_int(1);
    let xy = m.mk_mul([x, y]);
    let e = m.mk_eq(xy, one);
    let ex = m.mk_eq(x, zero);
    assert!(!verify_lia_lemma(&[(e, false), (ex, false)], &m));
}

/// The gate trusts the checker, not the search: a certificate changed after
/// the search is refused, whichever way it is changed.
#[test]
fn a_changed_certificate_is_refused_by_the_checker() {
    let (mut m, x, y, _) = setup();
    let two = m.mk_int(2);
    let five = m.mk_int(5);
    let six = m.mk_int(6);
    let x_plus_2 = m.mk_add([x, two]);
    let ge1 = m.mk_ge(y, x_plus_2);
    let ge2 = m.mk_ge(x, five);
    let le = m.mk_le(y, six);
    let certificates = lia_lemma_certificates(&[(ge1, false), (ge2, false), (le, false)], &m)
        .expect("the conjunction has no solution");
    let (problem, certificate) = &certificates[0];
    assert_eq!(verify(problem, certificate), Ok(()));
    // A multiplier zeroed: the sum no longer cancels.
    let mut zeroed = certificate.clone();
    zeroed.terms[0].multiplier = BigUint::zero();
    assert!(matches!(
        verify(problem, &zeroed),
        Err(nixie_proof::farkas::Rejection::ZeroMultiplier { .. })
    ));
    // A fact swapped for the next one.
    let mut swapped = certificate.clone();
    swapped.terms[0].fact = (swapped.terms[0].fact + 1) % problem.constraints.len();
    assert!(verify(problem, &swapped).is_err());
    // The problem changed under a sound certificate: the upper bound moved
    // to `y ≤ 8` makes the conjunction feasible (`x = 5`, `y = 7`), and the
    // old sum now derives `−1 ≤ 0`, which the facts allow.
    let mut relaxed = problem.clone();
    relaxed.constraints[2].constant -= BigRational::from(BigInt::from(2));
    assert!(matches!(
        verify(&relaxed, certificate),
        Err(nixie_proof::farkas::Rejection::NotContradictory { .. })
    ));
}

/// A search that landed on a negative multiple of an inequality has found no
/// certificate: the row's multiples are refused before the checker sees
/// them, so a search fault can only decline.
#[test]
fn the_search_refuses_a_negative_multiple_of_an_inequality() {
    let (mut m, x, _, _) = setup();
    let three = m.mk_int(3);
    let one = m.mk_int(1);
    let ge = m.mk_ge(x, three);
    let le = m.mk_le(x, one);
    let decoded = decode(&[(ge, false), (le, false)], &m).expect("linear atoms");
    assert_eq!(
        cert_from_weights(
            &decoded.facts,
            &[],
            &[BigRational::from(BigInt::from(-1)), BigRational::zero(),]
        ),
        None
    );
    // A third times each is the same certificate in whole numbers.
    let third = BigRational::new(BigInt::from(1), BigInt::from(3));
    let certificate = cert_from_weights(&decoded.facts, &[], &[third.clone(), third])
        .expect("positive multiples");
    assert_eq!(certificate.to_string(), "1·0 + 1·1");
}

#[test]
fn a_problem_names_its_variables_by_term_with_their_domains() {
    let mut m = TermManager::new();
    let i = m.mk_var("i", m.sorts.int_sort);
    let r = m.mk_var("r", m.sorts.real_sort);
    let s_name = m.intern_str("S");
    let s_sort = m.sorts.intern(SortKind::Uninterpreted(s_name));
    let u = m.mk_var("u", s_sort);
    let one = m.mk_int(1);
    // `i + r ≥ 1 ∧ i + r < 1`: the sum is real-valued, so the strict fact
    // stays strict and the two refute each other.
    let sum = m.mk_add([i, r]);
    let ge = m.mk_ge(sum, one);
    let lt = m.mk_lt(sum, one);
    let certificates = lia_lemma_certificates(&[(ge, false), (lt, false)], &m)
        .expect("strict over a real-valued sum is refuted by strictness");
    let (problem, _) = &certificates[0];
    assert_eq!(
        problem.variables,
        vec![Domain::Integer, Domain::Real],
        "variables are in term order: `i` then `r`"
    );
    // A variable of another sort inside an arithmetic atom declines.
    let sum_u = m.mk_add([i, u]);
    let ge = m.mk_ge(sum_u, one);
    let lt = m.mk_lt(sum_u, one);
    assert!(!verify_lia_lemma(&[(ge, false), (lt, false)], &m));
}

/// One literal of the sweep's random conjunctions, kept as the generator
/// wrote it so that it can be evaluated independently of the gate.
struct Lit {
    coeffs: [i64; 4],
    constant: i64,
    relation: u8,
    negated: bool,
}

impl Lit {
    /// Whether the *asserted* literal holds at an integer point: the atom
    /// when `negated` is false, its negation when true.
    fn holds(&self, point: &[i64; 4]) -> bool {
        let value: i64 = self
            .coeffs
            .iter()
            .zip(point)
            .map(|(c, x)| c * x)
            .sum::<i64>()
            + self.constant;
        let atom = match self.relation {
            0 => value <= 0,
            1 => value >= 0,
            2 => value < 0,
            3 => value > 0,
            _ => value == 0,
        };
        atom != self.negated
    }
}

/// An integer point of `[−5, 5]⁴` that satisfies every literal, if there is
/// one: the oracle for what the gate may verify.
fn a_point_of_the_box(literals: &[Lit]) -> Option<[i64; 4]> {
    for a in -5..=5 {
        for b in -5..=5 {
            for c in -5..=5 {
                for d in -5..=5 {
                    let point = [a, b, c, d];
                    if literals.iter().all(|lit| lit.holds(&point)) {
                        return Some(point);
                    }
                }
            }
        }
    }
    None
}

/// A seeded sweep of small random conjunctions over four integer variables –
/// equalities, strict and closed bounds, negated literals, up to three
/// disequalities – with two laws. Whatever the search proposes, branch by
/// branch, the checker accepts (the first proposal it refused was an
/// equality substituted by an earlier equality: only one slot of the weight
/// vector moved). And whatever the gate verifies as a whole has no integer
/// solution in a box around the origin, by an evaluation of the literals
/// that shares no code with the gate. The counts are pinned above floors so
/// the sweep cannot pass by doing nothing.
#[test]
fn the_sweep_every_certificate_the_search_proposes_the_checker_accepts() {
    let mut m = TermManager::new();
    let vars: Vec<TermId> = (0..4)
        .map(|i| m.mk_var(&format!("p{i}"), m.sorts.int_sort))
        .collect();
    let mut lcg: u64 = 0x9E37_79B9_7F4A_7C15;
    fn next(lcg: &mut u64, n: u64) -> i64 {
        *lcg = lcg
            .wrapping_mul(6_364_136_223_846_793_005)
            .wrapping_add(1_442_695_040_888_963_407);
        ((*lcg >> 33) % n) as i64
    }
    let zero = m.mk_int(0);
    let mut proposed = 0usize;
    let mut verified = 0usize;
    let mut with_cuts = 0usize;
    for _ in 0..120_000 {
        let nf = 2 + next(&mut lcg, 4);
        let mut lemma = Vec::new();
        let mut literals: Vec<Lit> = Vec::new();
        let mut text = Vec::new();
        for _ in 0..nf {
            let mut terms = Vec::new();
            let mut desc = String::new();
            let mut coeffs = [0i64; 4];
            for (i, &v) in vars.iter().enumerate() {
                let c = next(&mut lcg, 7) - 3;
                coeffs[i] = c;
                if c != 0 {
                    if c == 1 {
                        terms.push(v);
                    } else {
                        let coefficient = m.mk_int(c);
                        terms.push(m.mk_mul([coefficient, v]));
                    }
                    desc.push_str(&format!("{c}x{i} "));
                }
            }
            let k = next(&mut lcg, 11) - 5;
            terms.push(m.mk_int(k));
            desc.push_str(&format!("+ {k}"));
            let expr = if terms.len() == 1 {
                terms[0]
            } else {
                m.mk_add(terms)
            };
            let rel = next(&mut lcg, 5);
            let pol = next(&mut lcg, 2) == 1;
            let (atom, sign) = match rel {
                0 => (m.mk_le(expr, zero), "≤"),
                1 => (m.mk_ge(expr, zero), "≥"),
                2 => (m.mk_lt(expr, zero), "<"),
                3 => (m.mk_gt(expr, zero), ">"),
                _ => (m.mk_eq(expr, zero), "="),
            };
            lemma.push((atom, pol));
            literals.push(Lit {
                coeffs,
                constant: k,
                relation: rel as u8,
                negated: pol,
            });
            text.push(format!("{}({desc} {sign} 0)", if pol { "¬" } else { "" }));
        }
        // Law 2, through the gate's own entry point.
        if let Some(certificates) = lia_lemma_certificates(&lemma, &m) {
            verified += 1;
            with_cuts += usize::from(certificates.iter().any(|(_, c)| !c.cuts.is_empty()));
            if let Some(point) = a_point_of_the_box(&literals) {
                panic!(
                    "verified a conjunction with the integer solution {point:?}: {}",
                    text.join(" ∧ ")
                );
            }
        }
        // Law 1, branch by branch.
        let Some(decoded) = decode(&lemma, &m) else {
            continue;
        };
        if decoded.disequalities.len() > 3 {
            continue;
        }
        for branch in 0..(1usize << decoded.disequalities.len()) {
            let mut facts = decoded.facts.clone();
            for (i, d) in decoded.disequalities.iter().enumerate() {
                let mut bound = d.clone();
                if branch & (1 << i) == 0 {
                    bound.constant += BigRational::one();
                    facts.push(Fact::new(bound, Sense::Le, false));
                } else {
                    bound.constant -= BigRational::one();
                    facts.push(Fact::new(bound, Sense::Ge, false));
                }
            }
            let Some(certificate) = farkas_certificate(&facts, &m) else {
                continue;
            };
            proposed += 1;
            let problem = problem(&facts, &decoded.variables);
            if let Err(refusal) = verify(&problem, &certificate) {
                let shown: Vec<String> = facts
                    .iter()
                    .enumerate()
                    .map(|(i, f)| {
                        let mut terms: Vec<(TermId, String)> = f
                            .expr
                            .coefs
                            .iter()
                            .map(|(v, k)| {
                                (
                                    *v,
                                    format!("{k}·x{}", vars.iter().position(|w| w == v).unwrap()),
                                )
                            })
                            .collect();
                        terms.sort();
                        let terms: Vec<String> = terms.into_iter().map(|(_, t)| t).collect();
                        let sense = match (f.sense, f.strict) {
                            (Sense::Le, false) => "≤",
                            (Sense::Le, true) => "<",
                            (Sense::Ge, false) => "≥",
                            (Sense::Ge, true) => ">",
                        };
                        format!(
                            "[{i}] {} {} {sense} 0{}",
                            terms.join(" + "),
                            f.expr.constant,
                            if f.equality {
                                " (equality ≤ half)"
                            } else {
                                ""
                            }
                        )
                    })
                    .collect();
                panic!(
                    "refused: {refusal}\nconjunction: {}\nfacts:\n{}\ncertificate: {certificate}",
                    text.join(" ∧ "),
                    shown.join("\n"),
                );
            }
        }
    }
    assert!(
        proposed > 2_000,
        "the sweep proposed only {proposed} certificates"
    );
    assert!(
        verified > 2_000,
        "the sweep verified only {verified} conjunctions"
    );
    assert!(
        with_cuts > 1_000,
        "the sweep verified only {with_cuts} conjunctions by cuts"
    );
}

/// The conjunctions of the sweep, for the planted-fault score below: the
/// sweep's own generator shape (small random conjunctions over four integer
/// variables), from its own seed.
struct Seeded {
    lcg: u64,
}

impl Seeded {
    fn next(&mut self, n: u64) -> i64 {
        self.lcg = self
            .lcg
            .wrapping_mul(6_364_136_223_846_793_005)
            .wrapping_add(1_442_695_040_888_963_407);
        ((self.lcg >> 33) % n) as i64
    }

    fn conjunction(&mut self, m: &mut TermManager, vars: &[TermId]) -> Vec<(TermId, bool)> {
        let zero = m.mk_int(0);
        let nf = 2 + self.next(4);
        let mut lemma = Vec::new();
        for _ in 0..nf {
            let mut terms = Vec::new();
            for (i, &v) in vars.iter().enumerate() {
                let c = self.next(7) - 3;
                if c != 0 {
                    if c == 1 {
                        terms.push(v);
                    } else {
                        let coefficient = m.mk_int(c);
                        terms.push(m.mk_mul([coefficient, v]));
                    }
                }
                let _ = i;
            }
            let k = self.next(11) - 5;
            terms.push(m.mk_int(k));
            let expr = if terms.len() == 1 {
                terms[0]
            } else {
                m.mk_add(terms)
            };
            let rel = self.next(5);
            let pol = self.next(2) == 1;
            let atom = match rel {
                0 => m.mk_le(expr, zero),
                1 => m.mk_ge(expr, zero),
                2 => m.mk_lt(expr, zero),
                3 => m.mk_gt(expr, zero),
                _ => m.mk_eq(expr, zero),
            };
            lemma.push((atom, pol));
        }
        lemma
    }
}

/// One planted fault and what the checker made of it.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord)]
enum Fault {
    /// A multiplier set to zero.
    Zeroed,
    /// A multiplier raised by one.
    Raised,
    /// A multiplier lowered by one.
    Lowered,
    /// A summand naming the next row instead of its own.
    AnotherRow,
    /// A summand taken away.
    Dropped,
    /// The last summand taken twice.
    Repeated,
    /// A cut's multiple raised or lowered by one.
    CutMultiple,
    /// A cut's denominator raised or lowered by one.
    CutDenominator,
    /// Controls – no fault: the summands in the other order.
    Reordered,
    /// Controls – no fault: every multiplier doubled.
    Doubled,
}

/// The coefficient vector of a row over the problem's variables, dense.
fn dense_vector(coeffs: &[(u32, BigRational)], variables: usize) -> Vec<BigRational> {
    let mut vector = vec![BigRational::zero(); variables];
    for &(variable, ref coefficient) in coeffs {
        vector[variable as usize] += coefficient;
    }
    vector
}

/// A constraint as the `≤ 0` row the sum takes: a `≥ 0` fact is negated.
fn row_of_constraint(constraint: &Constraint, variables: usize) -> Vec<BigRational> {
    let mut vector = dense_vector(&constraint.coeffs, variables);
    if constraint.sense == Sense::Ge {
        for coefficient in &mut vector {
            *coefficient = -core::mem::take(coefficient);
        }
    }
    vector
}

/// Every cut's derived row, coefficient by coefficient: `(Σ m·row) / d`,
/// over the constraints and the cuts before it.  Exact for a certificate
/// the checker accepted.
fn cut_vectors(
    problem: &Problem,
    certificate: &Certificate,
    variables: usize,
) -> Vec<Vec<BigRational>> {
    let constraints: Vec<Vec<BigRational>> = problem
        .constraints
        .iter()
        .map(|c| row_of_constraint(c, variables))
        .collect();
    let mut cuts: Vec<Vec<BigRational>> = Vec::new();
    for cut in &certificate.cuts {
        let mut vector = vec![BigRational::zero(); variables];
        for summand in &cut.terms {
            let row = if summand.fact < constraints.len() {
                &constraints[summand.fact]
            } else {
                &cuts[summand.fact - constraints.len()]
            };
            let multiple = BigRational::from(BigInt::from(summand.multiplier.clone()));
            for index in 0..vector.len() {
                vector[index] += &multiple * &row[index];
            }
        }
        let denominator = BigRational::from(BigInt::from(cut.denominator.clone()));
        for slot in &mut vector {
            *slot /= &denominator;
        }
        cuts.push(vector);
    }
    cuts
}

fn names_a_variable(vector: &[BigRational]) -> bool {
    vector.iter().any(|coefficient| !coefficient.is_zero())
}

/// The planted-fault score of the gate (issue #253).  The sweep above is
/// the first law: whatever the search proposes, the checker accepts.  This
/// is the price of the second half of that trust – a certificate changed
/// after the search is refused, and here is how often.  Over the
/// certificates the search proposes for a seeded sweep, each fault is
/// planted once at every place it has; `refused / planted` is the score,
/// fault by fault.  Two changes that are no fault are planted as controls
/// and must be accepted, and so must every certificate as proposed.
///
/// A fault is planted only where it changes what the certificate claims.
/// A summand may name the next row only when that row is another: two
/// identical facts swapped leave the same sum.  A cut is nudged only when
/// the final combination derives from it – through the cuts that name it,
/// as far back as they go – and the row nudged has a variable: a cut
/// nothing live names, or a nudge that slackens a constant the
/// contradiction did not need, leaves a certificate that still proves the
/// lemma, and the checker is right to take it.  The checker's rules are a
/// proof calculus – an accepted cut is a consequence, an accepted sum a
/// refutation – so what it accepts is a proof; the score asks the other
/// thing: whether a change that breaks the proof ever passes.  Every fault
/// so planted must be refused.
///
/// Measured 2026-12-20 (recorded in `agent/memory/soundness-record.md` §5):
/// 1,989 certificates as proposed, all accepted; 39,528 faults planted,
/// 39,528 refused; 1,989 re-orderings and 1,989 doublings accepted; 4 rows
/// identical to their neighbour and 4,087 cuts no live sum derives from,
/// skipped.  The crate denies print macros in its tests, so a failure
/// message is the only place the table is printed.
#[test]
fn the_planted_fault_score_of_the_checker() {
    let mut m = TermManager::new();
    let vars: Vec<TermId> = (0..4)
        .map(|i| m.mk_var(&format!("q{i}"), m.sorts.int_sort))
        .collect();
    let mut seeded = Seeded {
        lcg: 0x9E37_79B9_7F4A_7C15,
    };
    let one = BigUint::one();
    let two = &one + &one;
    let mut certificates = 0usize;
    let mut planted: BTreeMap<Fault, (usize, usize)> = BTreeMap::new(); // refused, planted
    // Plantings skipped because they would change nothing the certificate
    // claims: a row with no variable, a row identical to its neighbour, a
    // cut the final combination never names.
    let (mut skipped_no_variable, mut skipped_same_row, mut skipped_unused_cut) = (0, 0, 0);
    let mut note = |fault: Fault, refused: bool| {
        let entry = planted.entry(fault).or_insert((0, 0));
        entry.1 += 1;
        entry.0 += usize::from(refused);
    };
    // The first accepted fault, shown whole, so a miss can be told from a
    // planting that changed nothing.
    let mut shown: Vec<(Fault, String, String, String)> = Vec::new();
    macro_rules! refuse_or_show {
        ($fault:expr, $problem:expr, $changed:expr, $certificate:expr) => {{
            let refusal = verify($problem, &$changed).is_err();
            if !refusal && shown.len() < 4 {
                shown.push((
                    $fault,
                    format!("{:?}", $problem),
                    format!("{}", $certificate),
                    format!("{}", $changed),
                ));
            }
            note($fault, refusal);
        }};
    }
    for _ in 0..40_000 {
        let lemma = seeded.conjunction(&mut m, &vars);
        let Some(decoded) = decode(&lemma, &m) else {
            continue;
        };
        if decoded.disequalities.len() > 3 {
            continue;
        }
        for branch in 0..(1usize << decoded.disequalities.len()) {
            let mut facts = decoded.facts.clone();
            for (i, d) in decoded.disequalities.iter().enumerate() {
                let mut bound = d.clone();
                if branch & (1 << i) == 0 {
                    bound.constant += BigRational::one();
                    facts.push(Fact::new(bound, Sense::Le, false));
                } else {
                    bound.constant -= BigRational::one();
                    facts.push(Fact::new(bound, Sense::Ge, false));
                }
            }
            let Some(certificate) = farkas_certificate(&facts, &m) else {
                continue;
            };
            let problem = problem(&facts, &decoded.variables);
            // The certificate as proposed.
            certificates += 1;
            if verify(&problem, &certificate).is_err() {
                panic!("the search proposed a certificate the checker refuses");
            }
            // Controls.
            let mut reordered = certificate.clone();
            reordered.terms.reverse();
            note(Fault::Reordered, verify(&problem, &reordered).is_err());
            let mut doubled = certificate.clone();
            for summand in &mut doubled.terms {
                summand.multiplier *= &two;
            }
            for cut in &mut doubled.cuts {
                for summand in &mut cut.terms {
                    summand.multiplier *= &two;
                }
                cut.denominator *= &two;
            }
            note(Fault::Doubled, verify(&problem, &doubled).is_err());
            // The rows of the certificate, dense over the variables.
            let variables = decoded.variables.len();
            let cuts = cut_vectors(&problem, &certificate, variables);
            let constraints: Vec<Vec<BigRational>> = problem
                .constraints
                .iter()
                .map(|c| row_of_constraint(c, variables))
                .collect();
            let row_of = |fact: usize| -> Vec<BigRational> {
                if fact < constraints.len() {
                    constraints[fact].clone()
                } else {
                    cuts[fact - constraints.len()].clone()
                }
            };
            for i in 0..certificate.terms.len() {
                let fact = certificate.terms[i].fact;
                if !names_a_variable(&row_of(fact)) {
                    skipped_no_variable += 1;
                    continue;
                }
                for fault in [Fault::Zeroed, Fault::Raised, Fault::Lowered] {
                    if fault == Fault::Lowered && certificate.terms[i].multiplier <= one {
                        continue;
                    }
                    let mut changed = certificate.clone();
                    match fault {
                        Fault::Zeroed => changed.terms[i].multiplier = BigUint::zero(),
                        Fault::Raised => changed.terms[i].multiplier += &one,
                        _ => changed.terms[i].multiplier -= &one,
                    }
                    note(fault, verify(&problem, &changed).is_err());
                }
                // The next row, when it is another row: identical facts
                // swapped leave the sum as it was.
                let rows = constraints.len() + certificate.cuts.len();
                let next = (fact + 1) % rows;
                if next != fact {
                    if row_of(next) == row_of(fact) {
                        skipped_same_row += 1;
                    } else {
                        let mut changed = certificate.clone();
                        changed.terms[i].fact = next;
                        refuse_or_show!(Fault::AnotherRow, &problem, changed, certificate);
                    }
                }
                if certificate.terms.len() >= 2 {
                    let mut changed = certificate.clone();
                    changed.terms.remove(i);
                    note(Fault::Dropped, verify(&problem, &changed).is_err());
                }
            }
            let mut repeated = certificate.clone();
            if let Some(last) = repeated.terms.last().cloned() {
                repeated.terms.push(last);
                note(Fault::Repeated, verify(&problem, &repeated).is_err());
            }
            let n_constraints = constraints.len();
            // Live: reachable from the final combination through the cuts
            // it names, transitively.  A cut only dead cuts name changes
            // nothing the final sum rests on.
            let mut live = vec![false; certificate.cuts.len()];
            let mut stack = Vec::new();
            for summand in &certificate.terms {
                if summand.fact >= n_constraints && !live[summand.fact - n_constraints] {
                    live[summand.fact - n_constraints] = true;
                    stack.push(summand.fact - n_constraints);
                }
            }
            while let Some(k) = stack.pop() {
                for summand in &certificate.cuts[k].terms {
                    if summand.fact >= n_constraints && !live[summand.fact - n_constraints] {
                        live[summand.fact - n_constraints] = true;
                        stack.push(summand.fact - n_constraints);
                    }
                }
            }
            for k in 0..certificate.cuts.len() {
                let cut_row = n_constraints + k;
                if !live[k] {
                    skipped_unused_cut += 1;
                    continue;
                }
                if !names_a_variable(&cuts[k]) {
                    skipped_no_variable += 1;
                    continue;
                }
                for j in 0..certificate.cuts[k].terms.len() {
                    let fact = certificate.cuts[k].terms[j].fact;
                    if fact >= cut_row || !names_a_variable(&row_of(fact)) {
                        continue;
                    }
                    for delta in [1i64, -1] {
                        let mut changed = certificate.clone();
                        if delta < 0 {
                            if changed.cuts[k].terms[j].multiplier <= one {
                                continue;
                            }
                            changed.cuts[k].terms[j].multiplier -= &one;
                        } else {
                            changed.cuts[k].terms[j].multiplier += &one;
                        }
                        refuse_or_show!(Fault::CutMultiple, &problem, changed, certificate);
                    }
                }
                if certificate.cuts[k].denominator > one {
                    let mut changed = certificate.clone();
                    changed.cuts[k].denominator -= &one;
                    refuse_or_show!(Fault::CutDenominator, &problem, changed, certificate);
                }
                let mut changed = certificate.clone();
                changed.cuts[k].denominator += &one;
                refuse_or_show!(Fault::CutDenominator, &problem, changed, certificate);
            }
        }
    }
    let (refused, planted_total): (usize, usize) = planted
        .iter()
        .filter(|(fault, _)| !matches!(fault, Fault::Reordered | Fault::Doubled))
        .map(|(_, &(r, p))| (r, p))
        .fold((0, 0), |(a, b), (r, p)| (a + r, b + p));
    // The table, printed only when something below fails.
    let table = format!(
        "{} certificates as proposed; {refused} of {planted_total} faults refused; \
         skipped as no change of claim: {skipped_no_variable} rows without a variable, \
         {skipped_same_row} rows identical to their neighbour, \
         {skipped_unused_cut} cuts no live sum derives from; fault by fault: {:?}",
        certificates, planted
    );
    assert_eq!(refused, planted_total, "{table}");
    assert!(
        certificates >= 1_000,
        "the sweep did little: {certificates} certificates"
    );
    assert!(
        planted_total >= 10_000,
        "too few faults planted: {planted_total}"
    );
    for control in [Fault::Reordered, Fault::Doubled] {
        let (r, p) = planted[&control];
        assert_eq!(r, 0, "{control:?} is no fault: {r} of {p} refused");
        assert!(p >= 1_000, "{control:?} planted {p} times");
    }
    for (fault, (r, p)) in &planted {
        if matches!(fault, Fault::Reordered | Fault::Doubled) {
            continue;
        }
        assert!(
            *r == *p,
            "{fault:?}: {} of {p} planted faults were accepted; the first, whole:\n{}",
            p - r,
            shown
                .iter()
                .map(|(f, problem, certificate, changed)| format!(
                    "\n{f:?}\nproblem {problem}\nas proposed {certificate}\nchanged {changed}"
                ))
                .collect::<Vec<_>>()
                .join("\n")
        );
    }
}
