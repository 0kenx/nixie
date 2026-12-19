//! A Farkas certificate for a conflict of linear arithmetic, and the checker
//! that accepts one.
//!
//! A theory lemma of linear arithmetic is a clause whose negation is a
//! conjunction of linear facts, `E ⋈ 0` with `⋈` one of `≤`, `≥`, `<`, `>`
//! and `=` (an equality is two facts). The lemma is valid when that
//! conjunction has no solution, and linear programming duality says that over
//! the rationals it has none exactly when a **Farkas combination** of the
//! facts does: positive multiples of the facts, summed, cancel every variable
//! and leave a false constant claim – `0 ≤ c` with `c > 0`, or `0 < c` with
//! `c ≥ 0` once a strict fact is among the summands.
//!
//! This module checks such a combination and nothing else: it never looks
//! for one. A producer – the certified gate's own search, or one day the
//! theory solver's conflict – names a fact and a positive multiplier for each
//! summand, and [`verify`] recomputes the sum from the problem alone. A
//! search that finds nothing, or the wrong thing, costs a declined
//! certificate and never a verdict; that is what lets the search stay
//! untrusted. The form is the one AnTT's `solver/Linear` checks: a list of
//! `(k+1) × given i`, summed, must say `0 < 0`.
//!
//! # What is exact
//!
//! Every number is a [`BigRational`] and every multiplier a positive
//! [`BigUint`]; there is no rounding and no budget.
//!
//! # Strict facts
//!
//! Over the reals a strict fact keeps its strictness through the sum, and
//! the contradiction is then `0 < c` with `c ≥ 0`. Over the integers a strict
//! fact tightens to a non-strict one (`E < 0` is `E + 1 ≤ 0`), which is valid
//! only for an expression that takes integer values: every variable it names
//! is declared [`Domain::Integer`], and its coefficients and its constant are
//! integral. The checker decides that from the problem, never from the
//! producer's word. A coefficient of `1/2` on an integer variable, or a
//! constant of `1/2`, keeps the fact strict, and a real contradiction then
//! needs a strict summand: tightening either would refute a satisfiable
//! conjunction (`x/2 < 1 ∧ x/2 ≥ 1/2` has the solution `x = 1`).
//!
//! # Cuts
//!
//! A combination of the facts proves only what the rationals see; `x = 2y+1
//! ∧ x = 2z` is consistent over them. An integer-only conflict is proved by
//! deriving rows first: a [`Cut`] is `(Σ multiplier·row) / denominator` whose
//! coefficient vector the checker requires to be integral over integer
//! variables, and whose constant it then takes up to the next integer – the
//! Gomory rounding, valid because an integer `a·x` that is at most `b` is at
//! most `⌊b⌋`. Cuts are defined in order, each over the constraints and the
//! cuts before it, and the final combination may take constraints and cuts
//! together. For the parity conflict, half of `x − 2y − 1 ≤ 0` with half of
//! `−x + 2z ≤ 0` gives `−y + z − 1/2 ≤ 0`, rounded to `−y + z ≤ 0`; the
//! other two halves give `y − z ≤ −1`; the sum is `0 ≤ −1`.
//!
//! # What the checker does not do
//!
//! It does not split a disequality (`t ≠ k` is a disjunction over the
//! integers, `t ≤ k − 1 ∨ t ≥ k + 1`): a producer that case-splits obtains
//! one certificate per branch, each checked here. It does not look for cuts,
//! and it rounds no row with a strict fact in it or a variable that is not
//! an integer: such a cut is refused, and what a producer cannot express in
//! this form it cannot prove here.

use core::fmt;
use num_bigint::{BigInt, BigUint};
use num_rational::BigRational;
use num_traits::{One, Signed, Zero};
use thiserror::Error;

/// What a variable of a [`Problem`] ranges over.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Domain {
    /// The integers.
    Integer,
    /// The reals.
    Real,
}

/// The direction of a [`Constraint`], written `E ⋈ 0`.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Sense {
    /// `E ≤ 0`, or `E < 0` when [`Constraint::strict`].
    Le,
    /// `E ≥ 0`, or `E > 0` when [`Constraint::strict`].
    Ge,
}

/// One fact of the problem: `Σ coeffs·x + constant ⋈ 0`. A variable named
/// twice in `coeffs` contributes the sum of its coefficients. An equality is
/// two constraints, one of each [`Sense`], and the producer chooses which it
/// multiplies.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Constraint {
    /// `(variable, coefficient)`, by the variable's index in
    /// [`Problem::variables`].
    pub coeffs: Vec<(u32, BigRational)>,
    /// The constant term.
    pub constant: BigRational,
    /// The direction.
    pub sense: Sense,
    /// Whether the relation is strict (`<`, `>`).
    pub strict: bool,
}

/// The facts a certificate answers: which variables exist and what each
/// ranges over, and the constraints.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Problem {
    /// `variables[i]` is the domain of the variable of index `i`.
    pub variables: Vec<Domain>,
    /// The facts, numbered from `0` as a [`Certificate`] names them.
    pub constraints: Vec<Constraint>,
}

/// One summand of a [`Certificate`] or of a [`Cut`]: `multiplier` times the
/// row `fact` names – a constraint, by its index in [`Problem::constraints`],
/// or a cut, by its index among the certificate's cuts offset by the number
/// of constraints.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Summand {
    /// The row's index.
    pub fact: usize,
    /// A positive integer.
    pub multiplier: BigUint,
}

/// A cut: a derived row, `(Σ multiplier·row) / denominator` over the
/// constraints and the cuts before it.
///
/// The checker accepts a cut when the row it names has integral coefficients,
/// every variable it names is [`Domain::Integer`], and no strict fact took
/// part in it. Then `a·x ≤ b` holds for an integer `a·x` with `b` rounded up
/// (`E + ⌈c⌉ ≤ 0` where the combination is `E + c ≤ 0`), and the derived row
/// is that consequence. This is the Gomory cut in its smallest form: a
/// `gcd` normalization (`3x + 3y = 1` gives `x + y ≤ ⌈1/3⌉` from one half and
/// `−x − y ≤ ⌈−1/3⌉` from the other), and whatever else a producer finds. A
/// cut whose combination is not of that shape is refused, whichever way.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Cut {
    /// The multiples of the rows, before the division.
    pub terms: Vec<Summand>,
    /// The common denominator of the multiples.
    pub denominator: BigUint,
}

/// A Farkas certificate with its cuts: each cut over the constraints and the
/// cuts before it, then the final combination over the constraints and all
/// the cuts. A certificate with no cuts is a Farkas combination of the
/// facts alone.
#[derive(Debug, Clone, PartialEq, Eq, Default)]
pub struct Certificate {
    /// The derived rows, in the order the final combination may name them.
    pub cuts: Vec<Cut>,
    /// The final summands. A row named twice is taken twice.
    pub terms: Vec<Summand>,
}

impl fmt::Display for Certificate {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let sum = |terms: &[Summand]| {
            terms
                .iter()
                .map(|summand| format!("{}·{}", summand.multiplier, summand.fact))
                .collect::<Vec<_>>()
                .join(" + ")
        };
        for (cut, derived) in self.cuts.iter().enumerate() {
            writeln!(
                f,
                "cut {cut} = ({}) / {}, rounded up",
                sum(&derived.terms),
                derived.denominator
            )?;
        }
        write!(f, "{}", sum(&self.terms))
    }
}

/// Why [`verify`] refused a certificate. Each says what was wrong and where,
/// so a producer can tell its own fault from a search that found nothing.
#[derive(Debug, Clone, PartialEq, Eq, Error)]
pub enum Rejection {
    /// A constraint names a variable the problem does not declare: the
    /// problem is malformed.
    #[error(
        "constraint {constraint} names variable {variable}, and the problem declares {declared}"
    )]
    UndeclaredVariable {
        /// The constraint's index.
        constraint: usize,
        /// The undeclared variable.
        variable: u32,
        /// How many variables the problem declares.
        declared: usize,
    },
    /// A summand names a row that is not defined there: no such constraint,
    /// or a cut the certificate defines later or not at all.
    #[error("summand {summand} names fact {fact}, and only {len} rows are defined")]
    UnknownFact {
        /// The summand's position among the summands it stands in.
        summand: usize,
        /// The row it names.
        fact: usize,
        /// How many rows are defined where it stands.
        len: usize,
    },
    /// A summand multiplies its row by zero: it says nothing, and is not a
    /// certificate's business.
    #[error("summand {summand} multiplies fact {fact} by zero")]
    ZeroMultiplier {
        /// The summand's position among the summands it stands in.
        summand: usize,
        /// The row it names.
        fact: usize,
    },
    /// A cut divides by zero.
    #[error("cut {cut} divides by zero")]
    ZeroDenominator {
        /// The cut's index.
        cut: usize,
    },
    /// A cut takes a strict fact: `E < 0` rounds by a rule this checker does
    /// not have (the producer should tighten it first, as an integer fact).
    #[error("cut {cut} takes a strict fact, which is not rounded here")]
    CutIsStrict {
        /// The cut's index.
        cut: usize,
    },
    /// A cut's coefficient of a variable is not integral: the row is no
    /// integer consequence and cannot be rounded.
    #[error("cut {cut} leaves {coefficient} times variable {variable}, which is not integral")]
    CutFractionalCoefficient {
        /// The cut's index.
        cut: usize,
        /// The variable.
        variable: u32,
        /// Its coefficient.
        coefficient: BigRational,
    },
    /// A cut names a variable that is not an integer: `a·x` takes no
    /// integer values to round by.
    #[error("cut {cut} names variable {variable}, which is not an integer")]
    CutOfARealVariable {
        /// The cut's index.
        cut: usize,
        /// The variable.
        variable: u32,
    },
    /// After the sum, a variable is still there: the combination cancels
    /// nothing and claims nothing.
    #[error("the combination leaves {coefficient} times variable {variable}")]
    Uncancelled {
        /// The variable that remains.
        variable: u32,
        /// Its coefficient in the sum.
        coefficient: BigRational,
    },
    /// The sum cancels every variable, but the constant claim is one the
    /// facts allow.
    #[error("the facts allow {residual} {relation} 0")]
    NotContradictory {
        /// The constant the sum leaves.
        residual: BigRational,
        /// The relation the sum derives, `≤` or `<`.
        relation: &'static str,
    },
}

/// A row as the checker holds it: `Σ coeffs·x + constant ≤ 0`, strict or
/// not, one entry per variable in variable order.
struct LeRow {
    coeffs: Vec<(u32, BigRational)>,
    constant: BigRational,
    strict: bool,
}

/// The sum `Σ multiplier·row` over the constraints and the cuts defined so
/// far, each row taken as `≤ 0`: a `≥` fact negated, a strict fact over the
/// integers tightened by one, a strict fact elsewhere kept strict, a cut as
/// it was derived. A term may name a constraint by its index or a cut by its
/// index offset by the number of constraints, up to `limit`.
fn combine(
    problem: &Problem,
    cuts: &[LeRow],
    terms: &[(usize, BigRational)],
    limit: usize,
) -> Result<LeRow, Rejection> {
    let mut residual: Vec<BigRational> = vec![BigRational::zero(); problem.variables.len()];
    let mut constant = BigRational::zero();
    let mut strict = false;
    for (position, &(fact, ref multiplier)) in terms.iter().enumerate() {
        if fact >= limit {
            return Err(Rejection::UnknownFact {
                summand: position,
                fact,
                len: limit,
            });
        }
        if multiplier.is_zero() {
            return Err(Rejection::ZeroMultiplier {
                summand: position,
                fact,
            });
        }
        match problem.constraints.get(fact) {
            Some(constraint) => {
                // The fact as `direction·E ≤ 0`.
                let direction = if constraint.sense == Sense::Le {
                    BigRational::one()
                } else {
                    -BigRational::one()
                };
                let integer_valued = constraint.constant.denom().is_one()
                    && constraint
                        .coeffs
                        .iter()
                        .all(|&(variable, ref coefficient)| {
                            coefficient.denom().is_one()
                                && problem.variables[variable as usize] == Domain::Integer
                        });
                if constraint.strict {
                    if integer_valued {
                        // `E < 0` is `E + 1 ≤ 0`, and `E > 0` is `1 − E ≤ 0`:
                        // either way the `≤ 0` row gains one.
                        constant += multiplier;
                    } else {
                        strict = true;
                    }
                }
                for &(variable, ref coefficient) in &constraint.coeffs {
                    residual[variable as usize] += &direction * multiplier * coefficient;
                }
                constant += &direction * multiplier * &constraint.constant;
            }
            None => {
                let derived = &cuts[fact - problem.constraints.len()];
                for &(variable, ref coefficient) in &derived.coeffs {
                    residual[variable as usize] += multiplier * coefficient;
                }
                constant += multiplier * &derived.constant;
            }
        }
    }
    let coeffs = residual
        .iter()
        .enumerate()
        .filter(|(_, coefficient)| !coefficient.is_zero())
        .map(|(variable, coefficient)| (variable as u32, coefficient.clone()))
        .collect();
    Ok(LeRow {
        coeffs,
        constant,
        strict,
    })
}

/// Round a combination into the cut it claims to be: non-strict, integral
/// over integer variables, its constant taken up to the next integer.
fn round_up(problem: &Problem, row: LeRow, cut: usize) -> Result<LeRow, Rejection> {
    if row.strict {
        return Err(Rejection::CutIsStrict { cut });
    }
    for &(variable, ref coefficient) in &row.coeffs {
        if !coefficient.denom().is_one() {
            return Err(Rejection::CutFractionalCoefficient {
                cut,
                variable,
                coefficient: coefficient.clone(),
            });
        }
        if problem.variables[variable as usize] != Domain::Integer {
            return Err(Rejection::CutOfARealVariable { cut, variable });
        }
    }
    // `E + c ≤ 0` with `E` integral is `E + ⌈c⌉ ≤ 0`.
    if !row.constant.denom().is_one() {
        let (quotient, remainder) = (
            row.constant.numer() / row.constant.denom(),
            row.constant.numer() % row.constant.denom(),
        );
        let mut floored = quotient;
        if !remainder.is_zero() && row.constant.is_negative() {
            floored -= BigInt::one();
        }
        return Ok(LeRow {
            coeffs: row.coeffs,
            constant: BigRational::from(floored + BigInt::one()),
            strict: false,
        });
    }
    Ok(row)
}

/// Check a Farkas certificate with its cuts against a problem.
///
/// Each cut's combination is recomputed from the constraints and the cuts
/// before it, and accepted as a row when it may be rounded up; then the
/// final sum is recomputed over the constraints and the cuts. The
/// certificate verifies when that sum cancels every variable and its
/// constant is positive (non-strict sum) or nonnegative (a strict fact is
/// among the summands and was not tightened).
pub fn verify(problem: &Problem, certificate: &Certificate) -> Result<(), Rejection> {
    for (constraint, fact) in problem.constraints.iter().enumerate() {
        for &(variable, _) in &fact.coeffs {
            if variable as usize >= problem.variables.len() {
                return Err(Rejection::UndeclaredVariable {
                    constraint,
                    variable,
                    declared: problem.variables.len(),
                });
            }
        }
    }

    let constraints = problem.constraints.len();
    let mut cuts: Vec<LeRow> = Vec::with_capacity(certificate.cuts.len());
    for (cut, derived) in certificate.cuts.iter().enumerate() {
        if derived.denominator.is_zero() {
            return Err(Rejection::ZeroDenominator { cut });
        }
        let denominator = BigRational::from(BigInt::from(derived.denominator.clone()));
        let terms: Vec<(usize, BigRational)> = derived
            .terms
            .iter()
            .map(|summand| {
                (
                    summand.fact,
                    BigRational::from(BigInt::from(summand.multiplier.clone())) / &denominator,
                )
            })
            .collect();
        let row = combine(problem, &cuts, &terms, constraints + cut)?;
        cuts.push(round_up(problem, row, cut)?);
    }

    let terms: Vec<(usize, BigRational)> = certificate
        .terms
        .iter()
        .map(|summand| {
            (
                summand.fact,
                BigRational::from(BigInt::from(summand.multiplier.clone())),
            )
        })
        .collect();
    let row = combine(problem, &cuts, &terms, constraints + cuts.len())?;
    for &(variable, ref coefficient) in &row.coeffs {
        if !coefficient.is_zero() {
            return Err(Rejection::Uncancelled {
                variable,
                coefficient: coefficient.clone(),
            });
        }
    }
    let (relation, contradicts) = if row.strict {
        ("<", !row.constant.is_negative())
    } else {
        ("≤", row.constant.is_positive())
    };
    if contradicts {
        Ok(())
    } else {
        Err(Rejection::NotContradictory {
            residual: row.constant,
            relation,
        })
    }
}

#[cfg(test)]
mod tests;
