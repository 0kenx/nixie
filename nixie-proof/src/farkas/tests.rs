//! `tests`: tests for `farkas`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;
use num_traits::One;

use crate::farkas::Cut;

fn r(n: i64) -> BigRational {
    BigRational::from(BigInt::from(n))
}

fn half() -> BigRational {
    BigRational::new(BigInt::from(1), BigInt::from(2))
}

fn u(n: u64) -> BigUint {
    BigUint::from(n)
}

fn fact(
    coeffs: Vec<(u32, BigRational)>,
    constant: BigRational,
    sense: Sense,
    strict: bool,
) -> Constraint {
    Constraint {
        coeffs,
        constant,
        sense,
        strict,
    }
}

/// `Σ coeffs·x + constant ≤ 0`.
fn le(coeffs: Vec<(u32, i64)>, constant: i64) -> Constraint {
    fact(
        coeffs.into_iter().map(|(v, c)| (v, r(c))).collect(),
        r(constant),
        Sense::Le,
        false,
    )
}

/// `Σ coeffs·x + constant ≥ 0`.
fn ge(coeffs: Vec<(u32, i64)>, constant: i64) -> Constraint {
    fact(
        coeffs.into_iter().map(|(v, c)| (v, r(c))).collect(),
        r(constant),
        Sense::Ge,
        false,
    )
}

/// `Σ coeffs·x + constant < 0`.
fn lt(coeffs: Vec<(u32, i64)>, constant: i64) -> Constraint {
    fact(
        coeffs.into_iter().map(|(v, c)| (v, r(c))).collect(),
        r(constant),
        Sense::Le,
        true,
    )
}

/// `Σ coeffs·x + constant > 0`.
fn gt(coeffs: Vec<(u32, i64)>, constant: i64) -> Constraint {
    fact(
        coeffs.into_iter().map(|(v, c)| (v, r(c))).collect(),
        r(constant),
        Sense::Ge,
        true,
    )
}

fn over(constraints: Vec<Constraint>, domain: Domain, variables: usize) -> Problem {
    Problem {
        variables: vec![domain; variables],
        constraints,
    }
}

/// `x ≥ 3 ∧ x ≤ 1`: infeasible over the integers and over the reals, by
/// one times each fact.
fn bound_collision() -> Vec<Constraint> {
    vec![ge(vec![(0, 1)], -3), le(vec![(0, 1)], -1)]
}

/// `x = 1 ∧ x = 2`, each equality as its two facts: `x − 1 ≥ 0`, `x − 1 ≤ 0`,
/// `x − 2 ≥ 0`, `x − 2 ≤ 0`.
fn equal_constants() -> Vec<Constraint> {
    vec![
        ge(vec![(0, 1)], -1),
        le(vec![(0, 1)], -1),
        ge(vec![(0, 1)], -2),
        le(vec![(0, 1)], -2),
    ]
}

fn certificate(pairs: &[(usize, u64)]) -> Certificate {
    Certificate {
        cuts: Vec::new(),
        terms: pairs
            .iter()
            .map(|&(fact, multiplier)| Summand {
                fact,
                multiplier: u(multiplier),
            })
            .collect(),
    }
}

/// A cut: `(Σ fact·multiplier) / denominator`, rounded up by the checker.
fn cut(pairs: &[(usize, u64)], denominator: u64) -> Cut {
    Cut {
        terms: pairs
            .iter()
            .map(|&(fact, multiplier)| Summand {
                fact,
                multiplier: u(multiplier),
            })
            .collect(),
        denominator: u(denominator),
    }
}

/// `x = 2y + 1 ∧ x = 2z`: consistent over the rationals, infeasible over the
/// integers, with no Farkas certificate – the parity conflict.
fn parity() -> Problem {
    // Facts: `x − 2y − 1 ≥ 0`, `x − 2y − 1 ≤ 0`, `x − 2z ≥ 0`, `x − 2z ≤ 0`.
    over(
        vec![
            ge(vec![(0, 1), (1, -2)], -1),
            le(vec![(0, 1), (1, -2)], -1),
            ge(vec![(0, 1), (2, -2)], 0),
            le(vec![(0, 1), (2, -2)], 0),
        ],
        Domain::Integer,
        3,
    )
}

#[test]
fn a_bound_collision_refutes_by_one_times_each_fact() {
    for domain in [Domain::Integer, Domain::Real] {
        let problem = over(bound_collision(), domain, 1);
        assert_eq!(verify(&problem, &certificate(&[(0, 1), (1, 1)])), Ok(()));
    }
}

#[test]
fn a_rational_scale_of_the_multipliers_changes_nothing() {
    let problem = over(bound_collision(), Domain::Integer, 1);
    for scale in 1u64..=12 {
        assert_eq!(
            verify(&problem, &certificate(&[(0, scale), (1, scale)])),
            Ok(())
        );
    }
    // With one variable, only equal multipliers cancel: `k·(3 − x) + m·(x − 1)`
    // leaves `(m − k)·x`, and the control of the grid test below is a diagonal.
    assert_eq!(
        verify(&problem, &certificate(&[(0, 1), (1, 2)])),
        Err(Rejection::Uncancelled {
            variable: 0,
            coefficient: r(1)
        })
    );
}

#[test]
fn a_cycle_of_bounds_refutes_by_unequal_multipliers() {
    // `x ≥ 2y ∧ y ≥ z + 1 ∧ x ≤ 2z − 1`: `x ≥ 2y ≥ 2z + 2` against `x ≤ 2z − 1`.
    // The rows are `2y − x`, `z − y + 1` and `x − 2z − 1`; one, two and one
    // times them cancel every variable and leave `2 − 1 = 1 ≤ 0`.
    let constraints = vec![
        ge(vec![(0, 1), (1, -2)], 0),
        ge(vec![(1, 1), (2, -1)], -1),
        le(vec![(0, 1), (2, -2)], 1),
    ];
    let problem = over(constraints, Domain::Integer, 3);
    assert_eq!(
        verify(&problem, &certificate(&[(0, 1), (1, 2), (2, 1)])),
        Ok(())
    );
    // Equal multipliers do not: the sum leaves `y`.
    assert_eq!(
        verify(&problem, &certificate(&[(0, 1), (1, 1), (2, 1)])),
        Err(Rejection::Uncancelled {
            variable: 1,
            coefficient: r(1)
        })
    );
}

#[test]
fn an_equality_contributes_through_the_half_the_sum_needs() {
    let problem = over(equal_constants(), Domain::Integer, 1);
    // Every pair of distinct facts with multipliers in 1..=3: exactly the
    // pairs joining `x ≤ 1` (fact 1) with `x ≥ 2` (fact 2) verify, whatever
    // the multipliers.
    let mut verified = Vec::new();
    for first in 0..4usize {
        for second in 0..4usize {
            for (m0, m1) in [(1, 1), (1, 2), (2, 1), (3, 3)] {
                let pairs = [(first, m0), (second, m1)];
                if verify(&problem, &certificate(&pairs)).is_ok() {
                    verified.push((first, second, m0, m1));
                }
            }
        }
    }
    assert!(!verified.is_empty(), "the sweep verified something");
    assert!(
        verified.iter().all(|&(first, second, m0, m1)| m0 == m1
            && ((first == 1 && second == 2) || (first == 2 && second == 1))),
        "only `x ≤ 1` with `x ≥ 2`, in either order and in equal multiples, refutes: {verified:?}"
    );
    assert_eq!(verified.len(), 4);
}

#[test]
fn a_strict_fact_over_the_integers_tightens_by_one() {
    // `x < 1 ∧ x ≥ 1`: over the integers `x − 1 < 0` is `x ≤ 0`, which
    // collides with `x ≥ 1` by one times each fact.
    let constraints = vec![lt(vec![(0, 1)], -1), ge(vec![(0, 1)], -1)];
    let problem = over(constraints.clone(), Domain::Integer, 1);
    assert_eq!(verify(&problem, &certificate(&[(0, 1), (1, 1)])), Ok(()));
    // The same shape the other way round: `x > 1` is `x ≥ 2` against
    // `x ≤ 1`.
    let flipped = vec![gt(vec![(0, 1)], -1), le(vec![(0, 1)], -1)];
    let problem = over(flipped, Domain::Integer, 1);
    assert_eq!(verify(&problem, &certificate(&[(0, 1), (1, 1)])), Ok(()));
    // Control: without strictness the two facts agree at `x = 1`.
    let relaxed = vec![le(vec![(0, 1)], -1), ge(vec![(0, 1)], -1)];
    let problem = over(relaxed, Domain::Integer, 1);
    assert_eq!(
        verify(&problem, &certificate(&[(0, 1), (1, 1)])),
        Err(Rejection::NotContradictory {
            residual: r(0),
            relation: "≤"
        })
    );
}

#[test]
fn a_strict_fact_over_the_reals_keeps_its_strictness() {
    // Over the reals `x < 1 ∧ x ≥ 1` has no solution, and the sum is the
    // strict `0 < 0`: nothing tightens, and a strict summand is what makes
    // the zero residual a contradiction.
    let strict = vec![lt(vec![(0, 1)], -1), ge(vec![(0, 1)], -1)];
    let problem = over(strict, Domain::Real, 1);
    assert_eq!(verify(&problem, &certificate(&[(0, 1), (1, 1)])), Ok(()));
    // Control: the non-strict pair sums to `0 ≤ 0`, which the facts allow.
    let relaxed = vec![le(vec![(0, 1)], -1), ge(vec![(0, 1)], -1)];
    let problem = over(relaxed, Domain::Real, 1);
    assert_eq!(
        verify(&problem, &certificate(&[(0, 1), (1, 1)])),
        Err(Rejection::NotContradictory {
            residual: r(0),
            relation: "≤"
        })
    );
    // A strict fact that does not take part (a zero multiple of it is
    // refused, so a certificate that leaves it out) lends no strictness.
    let problem = over(vec![lt(vec![(0, 1)], -1)], Domain::Real, 1);
    assert_eq!(
        verify(&problem, &certificate(&[(0, 1)])),
        Err(Rejection::Uncancelled {
            variable: 0,
            coefficient: r(1)
        })
    );
}

#[test]
fn a_fractional_coefficient_on_an_integer_variable_blocks_the_tightening() {
    // `x/2 < 1 ∧ x/2 ≥ 1/2` has the integer solution `x = 1`. Tightening the
    // strict fact would claim `x/2 ≤ −1` and "refute" it; the coefficient
    // `1/2` on an integer variable keeps the fact strict instead, and the
    // sum is `0 < −1/2`, which the facts allow.
    let feasible = vec![
        fact(vec![(0, half())], r(-1), Sense::Le, true),
        fact(vec![(0, -half())], half(), Sense::Le, false),
    ];
    let problem = over(feasible, Domain::Integer, 1);
    assert_eq!(
        verify(&problem, &certificate(&[(0, 1), (1, 1)])),
        Err(Rejection::NotContradictory {
            residual: -half(),
            relation: "<"
        })
    );
    // Control: `x/2 < 1 ∧ x/2 ≥ 1` has no solution on either domain, and
    // the same strictness verifies it: the sum is the strict `0 < 0`.
    let infeasible = vec![
        fact(vec![(0, half())], r(-1), Sense::Le, true),
        fact(vec![(0, -half())], r(1), Sense::Le, false),
    ];
    let problem = over(infeasible, Domain::Integer, 1);
    assert_eq!(verify(&problem, &certificate(&[(0, 1), (1, 1)])), Ok(()));
}

#[test]
fn a_fractional_constant_blocks_the_tightening() {
    // `x + 1/2 < 0 ∧ x + 1/2 > −1` has the integer solution `x = −1`.
    let feasible = vec![
        fact(vec![(0, r(1))], half(), Sense::Le, true),
        fact(vec![(0, r(-1))], -r(3) / r(2), Sense::Le, false),
    ];
    let problem = over(feasible, Domain::Integer, 1);
    assert_eq!(
        verify(&problem, &certificate(&[(0, 1), (1, 1)])),
        Err(Rejection::NotContradictory {
            residual: r(-1),
            relation: "<"
        })
    );
    // Control: `x + 1/2 < 0 ∧ x + 1/2 ≥ 0` is infeasible by strictness.
    let infeasible = vec![
        fact(vec![(0, r(1))], half(), Sense::Le, true),
        fact(vec![(0, r(-1))], -half(), Sense::Le, false),
    ];
    let problem = over(infeasible, Domain::Integer, 1);
    assert_eq!(verify(&problem, &certificate(&[(0, 1), (1, 1)])), Ok(()));
}

#[test]
fn a_feasible_problem_refuses_every_certificate_of_a_grid() {
    // `x ≥ 0 ∧ x ≤ 5` is satisfiable, so no certificate verifies: every pair
    // of multipliers in a 1..=8 grid over each ordered pair of facts, and
    // every single fact on its own, is refused. The control is the same grid
    // over the bound collision, where every pair verifies: a sweep that
    // refuses everything must be able to accept something.
    let feasible = over(
        vec![ge(vec![(0, 1)], 0), le(vec![(0, 1)], -5)],
        Domain::Integer,
        1,
    );
    let mut refusals = Vec::new();
    for first in 0..2usize {
        for second in 0..2usize {
            for m0 in 0u64..=8 {
                for m1 in 0u64..=8 {
                    let pairs = [(first, m0), (second, m1)];
                    let outcome = verify(&feasible, &certificate(&pairs));
                    assert!(outcome.is_err(), "{pairs:?} verified a satisfiable problem");
                    if let Err(rejection) = outcome {
                        refusals.push(rejection);
                    }
                }
            }
        }
    }
    assert!(
        refusals
            .iter()
            .any(|rejection| matches!(rejection, Rejection::Uncancelled { .. }))
    );
    assert!(
        refusals
            .iter()
            .any(|rejection| matches!(rejection, Rejection::NotContradictory { .. }))
    );

    let collision = over(bound_collision(), Domain::Integer, 1);
    let mut accepted = 0;
    for m0 in 1u64..=8 {
        for m1 in 1u64..=8 {
            if verify(&collision, &certificate(&[(0, m0), (1, m1)])).is_ok() {
                accepted += 1;
            }
        }
    }
    // The control: on the collision the diagonal of the grid verifies (one
    // variable, so equal multipliers) and nothing else does.
    assert_eq!(
        accepted, 8,
        "the control: the diagonal of the grid refutes the collision"
    );
}

#[test]
fn a_constraint_naming_a_variable_twice_sums_its_coefficients() {
    // `3x − 4 ≥ 0` written as `x + 2x − 4 ≥ 0` (so `x ≥ 4/3`, `x ≥ 2` over
    // the integers) against `x ≤ 1`: three times the second fact joins the
    // first: `−3x + 4 + 3x − 3` is `1 ≤ 0`.
    let constraints = vec![ge(vec![(0, 1), (0, 2)], -4), le(vec![(0, 1)], -1)];
    let problem = over(constraints, Domain::Integer, 1);
    assert_eq!(verify(&problem, &certificate(&[(0, 1), (1, 3)])), Ok(()));
}

#[test]
fn a_fact_named_twice_is_taken_twice() {
    let problem = over(bound_collision(), Domain::Integer, 1);
    // `2·(3 − x) + 2·(x − 1)` is `4 ≤ 0`.
    assert_eq!(
        verify(&problem, &certificate(&[(0, 1), (0, 1), (1, 2)])),
        Ok(())
    );
}

#[test]
fn an_empty_certificate_refutes_nothing() {
    let problem = over(bound_collision(), Domain::Integer, 1);
    assert_eq!(
        verify(&problem, &Certificate::default()),
        Err(Rejection::NotContradictory {
            residual: r(0),
            relation: "≤"
        })
    );
}

#[test]
fn an_uncancelled_variable_is_named() {
    let problem = over(bound_collision(), Domain::Integer, 1);
    assert_eq!(
        verify(&problem, &certificate(&[(0, 1)])),
        Err(Rejection::Uncancelled {
            variable: 0,
            coefficient: r(-1)
        })
    );
    // A coefficient that sums to something other than zero is named with
    // that coefficient: `(3 − x) + 2·(x − 1)` leaves `x`.
    assert_eq!(
        verify(&problem, &certificate(&[(0, 1), (1, 2)])),
        Err(Rejection::Uncancelled {
            variable: 0,
            coefficient: r(1)
        })
    );
}

#[test]
fn a_zero_multiplier_is_refused() {
    let problem = over(bound_collision(), Domain::Integer, 1);
    assert_eq!(
        verify(&problem, &certificate(&[(0, 0), (1, 1)])),
        Err(Rejection::ZeroMultiplier {
            summand: 0,
            fact: 0
        })
    );
}

#[test]
fn an_unknown_fact_is_refused() {
    let problem = over(bound_collision(), Domain::Integer, 1);
    assert_eq!(
        verify(&problem, &certificate(&[(0, 1), (7, 1)])),
        Err(Rejection::UnknownFact {
            summand: 1,
            fact: 7,
            len: 2
        })
    );
}

#[test]
fn an_undeclared_variable_is_refused() {
    // The problem itself is malformed: a constraint names a variable the
    // problem does not declare, whatever the certificate says.
    let mut problem = over(bound_collision(), Domain::Integer, 1);
    problem.constraints[1].coeffs.push((3, r(1)));
    assert_eq!(
        verify(&problem, &certificate(&[(0, 1)])),
        Err(Rejection::UndeclaredVariable {
            constraint: 1,
            variable: 3,
            declared: 1
        })
    );
}

#[test]
fn a_rejection_says_what_was_wrong() {
    let problem = over(vec![ge(vec![(0, 1)], 0)], Domain::Integer, 1);
    let rejection = verify(&problem, &certificate(&[(0, 1), (0, 0)])).unwrap_err();
    assert_eq!(rejection.to_string(), "summand 1 multiplies fact 0 by zero");
    let rejection = verify(&problem, &certificate(&[(0, 4)])).unwrap_err();
    assert_eq!(
        rejection.to_string(),
        "the combination leaves -4 times variable 0"
    );
    // A refusal is a value: the consumer that matches on it loses nothing.
    assert!(matches!(
        rejection,
        Rejection::Uncancelled {
            variable: 0,
            coefficient
        } if coefficient == r(-4)
    ));
}

#[test]
fn a_certificate_prints_as_its_sum() {
    let printed = certificate(&[(0, 1), (2, 5)]).to_string();
    assert_eq!(printed, "1·0 + 5·2");
    assert_eq!(Certificate::default().to_string(), "");
}

#[test]
fn one_is_a_positive_integer() {
    // The num-traits surface the checker leans on: a multiplier is a natural
    // and the sum is over the rationals, with no rounding anywhere.
    let one = BigRational::one();
    assert!(one.denom().is_one());
    assert!(one.is_positive());
    assert!((-one).is_negative());
    assert_eq!(BigRational::from(BigInt::from(u(7))), r(7));
}

fn summand(fact: usize, multiplier: u64) -> Summand {
    Summand {
        fact,
        multiplier: u(multiplier),
    }
}

#[test]
fn a_parity_conflict_refutes_by_two_cuts() {
    // Half of the `≤` half of the first equality with half of the `≥` half
    // of the second: `(x − 2y − 1 − x + 2z) / 2` is `−y + z − 1/2`, rounded
    // to `−y + z ≤ 0` (row 4). The other two halves give `y − z + 1/2`,
    // rounded to `y − z + 1 ≤ 0` (row 5). Their sum is `1 ≤ 0`.
    let problem = parity();
    let with_cuts = Certificate {
        cuts: vec![cut(&[(1, 1), (2, 1)], 2), cut(&[(0, 1), (3, 1)], 2)],
        terms: vec![summand(4, 1), summand(5, 1)],
    };
    assert_eq!(verify(&problem, &with_cuts), Ok(()));
    // Control: the same two halves uncut leave `y` and `z` standing.
    assert_eq!(
        verify(&problem, &certificate(&[(1, 1), (2, 1)])),
        Err(Rejection::Uncancelled {
            variable: 1,
            coefficient: r(-2)
        })
    );
}

#[test]
fn a_gcd_cut_of_an_equality_refutes_its_integer_infeasibility() {
    // `3x + 3y = 1`: a third of each half. `−x − y + 1/3` rounds to `−x − y + 1`
    // and `x + y − 1/3` to `x + y ≤ 0`; the sum is `1 ≤ 0`.
    let problem = over(
        vec![ge(vec![(0, 3), (1, 3)], -1), le(vec![(0, 3), (1, 3)], -1)],
        Domain::Integer,
        2,
    );
    let with_cuts = Certificate {
        cuts: vec![cut(&[(0, 1)], 3), cut(&[(1, 1)], 3)],
        terms: vec![summand(2, 1), summand(3, 1)],
    };
    assert_eq!(verify(&problem, &with_cuts), Ok(()));
}

#[test]
fn a_cut_of_a_cut_rounds_twice() {
    // `4x = 2`: half of the `≤` half is `2x − 1 ≤ 0` (nothing to round), and
    // half of that is `x − 1/2 ≤ 0`, rounded to `x ≤ 0`; the `≥` half gives
    // `−x + 1 ≤ 0` the same way. The sum is `1 ≤ 0`.
    let problem = over(
        vec![ge(vec![(0, 4)], -2), le(vec![(0, 4)], -2)],
        Domain::Integer,
        1,
    );
    let with_cuts = Certificate {
        cuts: vec![
            cut(&[(1, 1)], 2), // row 2: `2x − 1 ≤ 0`
            cut(&[(2, 1)], 2), // row 3: `x − 1/2`, rounded: `x ≤ 0`
            cut(&[(0, 1)], 2), // row 4: `−2x + 1 ≤ 0`
            cut(&[(4, 1)], 2), // row 5: `−x + 1/2`, rounded: `−x + 1 ≤ 0`
        ],
        terms: vec![summand(3, 1), summand(5, 1)],
    };
    assert_eq!(verify(&problem, &with_cuts), Ok(()));
}

#[test]
fn a_cut_that_is_no_integer_consequence_is_refused() {
    // A coefficient left fractional: half of the `≥` half of the first
    // equality alone is `−x/2 + y + 1/2`, and the refusal names the first
    // variable in order.
    let problem = parity();
    let fractional = Certificate {
        cuts: vec![cut(&[(0, 1)], 2)],
        terms: Vec::new(),
    };
    assert_eq!(
        verify(&problem, &fractional),
        Err(Rejection::CutFractionalCoefficient {
            cut: 0,
            variable: 0,
            coefficient: -half(),
        })
    );
    // A variable that is not an integer: the coefficients integral and
    // nothing to round, and still no cut, since `a·x` takes no integer
    // values to round by.
    let reals = Problem {
        variables: vec![Domain::Real, Domain::Real],
        constraints: vec![ge(vec![(0, 1), (1, 1)], -1), le(vec![(0, 1), (1, 1)], -1)],
    };
    let over_reals = Certificate {
        cuts: vec![cut(&[(0, 1)], 1)],
        terms: Vec::new(),
    };
    assert_eq!(
        verify(&reals, &over_reals),
        Err(Rejection::CutOfARealVariable {
            cut: 0,
            variable: 0
        })
    );
    // A cut with a fractional coefficient over real variables is refused
    // for the coefficient first.
    let fractional_reals = Certificate {
        cuts: vec![cut(&[(0, 1)], 3)],
        terms: Vec::new(),
    };
    assert_eq!(
        verify(&reals, &fractional_reals),
        Err(Rejection::CutFractionalCoefficient {
            cut: 0,
            variable: 0,
            coefficient: -r(1) / r(3)
        })
    );
    // A strict fact over the reals in a cut: not rounded here.
    let strict = Problem {
        variables: vec![Domain::Real],
        constraints: vec![lt(vec![(0, 1)], -1)],
    };
    let of_strict = Certificate {
        cuts: vec![cut(&[(0, 1)], 2)],
        terms: Vec::new(),
    };
    assert_eq!(
        verify(&strict, &of_strict),
        Err(Rejection::CutIsStrict { cut: 0 })
    );
    // A strict fact over the integers is tightened before it is summed, so
    // it may take part in a cut: `x < 1` is `x ≤ 0`, and half of it is
    // refused only for its fractional coefficient, never for strictness.
    let integers = Problem {
        variables: vec![Domain::Integer],
        constraints: vec![lt(vec![(0, 1)], -1)],
    };
    let from_tightened = Certificate {
        cuts: vec![cut(&[(0, 1)], 2)],
        terms: Vec::new(),
    };
    assert_eq!(
        verify(&integers, &from_tightened),
        Err(Rejection::CutFractionalCoefficient {
            cut: 0,
            variable: 0,
            coefficient: half(),
        })
    );
}

#[test]
fn a_cut_naming_a_later_cut_or_a_zero_denominator_is_refused() {
    let problem = parity();
    // Only the four constraints are defined where the first cut stands.
    let later = Certificate {
        cuts: vec![cut(&[(1, 1), (6, 1)], 2)],
        terms: Vec::new(),
    };
    assert_eq!(
        verify(&problem, &later),
        Err(Rejection::UnknownFact {
            summand: 1,
            fact: 6,
            len: 4
        })
    );
    let zero = Certificate {
        cuts: vec![cut(&[(1, 1)], 0)],
        terms: Vec::new(),
    };
    assert_eq!(
        verify(&problem, &zero),
        Err(Rejection::ZeroDenominator { cut: 0 })
    );
    // A final summand naming a cut the certificate does not have: with one
    // cut, five rows are defined.
    let missing = Certificate {
        cuts: vec![cut(&[(1, 1), (2, 1)], 2)],
        terms: vec![summand(5, 1)],
    };
    assert_eq!(
        verify(&problem, &missing),
        Err(Rejection::UnknownFact {
            summand: 0,
            fact: 5,
            len: 5
        })
    );
}

#[test]
fn the_final_combination_takes_constraints_and_cuts_together() {
    // The parity conflict's two cuts beside a constraint: a zero multiple of
    // the constraint is refused where it stands, and without it the sum
    // closes.
    let problem = parity();
    let with_zero = Certificate {
        cuts: vec![cut(&[(0, 1), (3, 1)], 2), cut(&[(1, 1), (2, 1)], 2)],
        terms: vec![summand(4, 1), summand(5, 1), summand(0, 0)],
    };
    assert_eq!(
        verify(&problem, &with_zero),
        Err(Rejection::ZeroMultiplier {
            summand: 2,
            fact: 0
        })
    );
    let together = Certificate {
        cuts: vec![cut(&[(0, 1), (3, 1)], 2), cut(&[(1, 1), (2, 1)], 2)],
        terms: vec![summand(4, 1), summand(5, 1), summand(0, 0)],
    };
    let together = Certificate {
        terms: together.terms[..2].to_vec(),
        ..together
    };
    assert_eq!(verify(&problem, &together), Ok(()));
}

#[test]
fn a_certificate_prints_its_cuts_before_its_sum() {
    let printed = Certificate {
        cuts: vec![cut(&[(1, 1), (2, 1)], 2)],
        terms: vec![summand(4, 3)],
    };
    assert_eq!(
        printed.to_string(),
        "cut 0 = (1·1 + 1·2) / 2, rounded up\n3·4"
    );
}
