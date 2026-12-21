//! Arithmetic lemmas at the certified gate: the search for a certificate –
//! a Farkas combination of the facts, or of cuts derived from them – and the
//! checker that decides.
//!
//! A recorded lemma whose atoms are linear (in)equalities is valid iff its
//! negation – the conjunction of the negated literals – has no solution. Over
//! the rationals it has none exactly when a Farkas combination of its facts
//! does ([`nixie_proof::farkas`]); over the integers a conflict may hide
//! from the rationals (`x = 2y+1 ∧ x = 2z`), and is proved by deriving rows
//! first: a cut is `λ·row` with `λ` the least multiple making the coefficients
//! integral and coprime, its constant rounded up (`2x < 2` is `x ≤ 0`; `3x +
//! 3y = 1` gives `x + y ≤ 0` and `−x − y ≤ −1`). So the gate's question is
//! only *which* multipliers and *which* cuts: the search below finds them and
//! the checker, which shares no code with it, decides. The search –
//! substitution of the equalities, a cut from every row that admits one, then
//! Fourier–Motzkin elimination of the rest, every row carrying the multiples
//! of the facts and cuts it was made from – is bounded, and none of its
//! mistakes can become a verdict: a row it derives that the checker refuses
//! costs a declined certificate (and a warning naming the refusal), never an
//! `unsat`.
//!
//! # Completeness boundary (documented, fail-closed)
//!
//! A cut is taken only as the normalization of one row (a fact, an equality's
//! half, or an elimination row): the deeper cuts that a tight lattice
//! geometry needs (`tightrhombus`, whose relaxation is a sliver the first
//! cuts do not close) are not derived, and the certification declines. A
//! strict fact tightens by one only where its expression is integer-valued
//! and stays strict otherwise, as the checker decides from the variables'
//! domains. A disequality splits into its two integer branches, each with a
//! certificate of its own (at most five, so 32 branches). Terms the search
//! cannot read as linear – a product of two variables, `div`, `mod`, `ite` –
//! decline the lemma. An application of `Int` or `Real` sort is read as a
//! variable: the arithmetic constrains its value by the facts alone, so an
//! infeasibility over free values is one in every model.

use nixie_core::ast::{TermId, TermKind, TermManager};
use nixie_core::sort::SortId;
use nixie_proof::farkas::{Certificate, Constraint, Cut, Domain, Problem, Sense, Summand, verify};
use num_bigint::BigInt;
use num_integer::Integer;
use num_rational::BigRational;
use num_traits::{One, Signed, Zero};

use crate::prelude::*;

/// Elimination rounds of the search at most. A round removes one variable;
/// the row cap bounds rows that multiply, this bounds a long chain of
/// single-bound variables, whose rows never do.
const ROUNDS_MAX: usize = 1024;
/// Rows the search keeps at most: Fourier–Motzkin multiplies rows, and past
/// this the certificate is declined (fail closed).
const ROWS_MAX: usize = 4096;
/// Disequalities at most, so 32 branches.
const DISEQUALITIES_MAX: usize = 5;

/// Verify an arithmetic lemma: the negated conjunction is refuted by a Farkas
/// certificate, in every branch of its disequalities. `false` when the lemma
/// is outside the fragment, the search finds no certificate, or the checker
/// refuses the one it finds.
pub(super) fn verify_lia_lemma(lemma: &[(TermId, bool)], manager: &TermManager) -> bool {
    lia_lemma_certificates(lemma, manager).is_some()
}

/// The Farkas certificates of an arithmetic lemma: one per branch of its
/// disequalities, each over the problem the gate built from the lemma's
/// atoms and each accepted by `nixie_proof::farkas::verify`. `None` as for
/// [`verify_lia_lemma`].
pub(super) fn lia_lemma_certificates(
    lemma: &[(TermId, bool)],
    manager: &TermManager,
) -> Option<Vec<(Problem, Certificate)>> {
    let decoded = decode(lemma, manager)?;
    if decoded.disequalities.len() > DISEQUALITIES_MAX {
        return None;
    }
    let branches = 1usize << decoded.disequalities.len();
    let mut certificates = Vec::with_capacity(branches);
    for branch in 0..branches {
        // `t ≠ k` is `t ≤ k − 1` or `t ≥ k + 1`: one fact per disequality.
        let mut facts = decoded.facts.clone();
        facts.extend(decoded.disequalities.iter().enumerate().map(|(i, expr)| {
            let mut bound = expr.clone();
            if branch & (1 << i) == 0 {
                bound.constant += BigRational::one();
                Fact {
                    expr: bound,
                    sense: Sense::Le,
                    strict: false,
                    equality: false,
                }
            } else {
                bound.constant -= BigRational::one();
                Fact {
                    expr: bound,
                    sense: Sense::Ge,
                    strict: false,
                    equality: false,
                }
            }
        }));
        let problem = problem(&facts, &decoded.variables);
        let certificate = farkas_certificate(&facts, manager)?;
        match verify(&problem, &certificate) {
            Ok(()) => certificates.push((problem, certificate)),
            Err(refusal) => {
                // A fault of the search: the row it took for a contradiction
                // is none. Declined, and said.
                tracing::warn!(
                    target: "nixie_solver::cert",
                    "[lia] the search's refutation was refused by the Farkas checker: {refusal}"
                );
                return None;
            }
        }
    }
    if tracing::enabled!(target: "nixie_solver::cert", tracing::Level::DEBUG) {
        tracing::debug!(
            target: "nixie_solver::cert",
            "[lia] lemma verified: {} fact(s), {} branch(es), {} summand(s)",
            decoded.facts.len(),
            certificates.len(),
            certificates.iter().map(|(_, c)| c.terms.len()).sum::<usize>()
        );
    }
    Some(certificates)
}

/// A decoded linear expression: variable coefficients plus a constant, all
/// exact rationals.
#[derive(Default, Clone)]
struct LinExpr {
    coefs: FxHashMap<TermId, BigRational>,
    constant: BigRational,
}

impl LinExpr {
    /// Add `factor * term` – false when the term is not linear.
    fn add_term(&mut self, term: TermId, factor: &BigRational, manager: &TermManager) -> bool {
        nixie_core::stack_guard!(false);
        if factor.is_zero() {
            return true;
        }
        let Some(t) = manager.get(term) else {
            return false;
        };
        match &t.kind {
            // A variable, or an application of Int or Real sort (a variable
            // of the problem: see the module's header).
            TermKind::Var(_) | TermKind::Apply { .. } => {
                if !is_arith_sort(t.sort, manager) {
                    return false;
                }
                let slot = self.coefs.entry(term).or_insert_with(BigRational::zero);
                *slot += factor;
                if slot.is_zero() {
                    self.coefs.remove(&term);
                }
                true
            }
            TermKind::IntConst(n) => {
                self.constant += factor * BigRational::from(n.clone());
                true
            }
            TermKind::RealConst(r) => {
                self.constant +=
                    factor * BigRational::new(BigInt::from(*r.numer()), BigInt::from(*r.denom()));
                true
            }
            TermKind::Add(args) => args.iter().all(|&a| self.add_term(a, factor, manager)),
            TermKind::Neg(arg) => {
                let neg = -factor.clone();
                self.add_term(*arg, &neg, manager)
            }
            TermKind::Sub(lhs, rhs) => {
                if !self.add_term(*lhs, factor, manager) {
                    return false;
                }
                let neg = -factor.clone();
                self.add_term(*rhs, &neg, manager)
            }
            TermKind::Mul(args) => {
                // Linear only: at most one variable operand.
                let mut const_factor = BigRational::one();
                let mut var_arg: Option<TermId> = None;
                for &arg in args.iter() {
                    let Some(a) = manager.get(arg) else {
                        return false;
                    };
                    match &a.kind {
                        TermKind::IntConst(n) => {
                            const_factor *= BigRational::from(n.clone());
                        }
                        TermKind::RealConst(r) => {
                            const_factor *= BigRational::new(
                                BigInt::from(*r.numer()),
                                BigInt::from(*r.denom()),
                            );
                        }
                        TermKind::Var(_) | TermKind::Apply { .. } => {
                            if !is_arith_sort(a.sort, manager) {
                                return false;
                            }
                            if var_arg.is_some() {
                                return false; // two variables: nonlinear
                            }
                            var_arg = Some(arg);
                        }
                        _ => return false,
                    }
                }
                match var_arg {
                    Some(v) => {
                        let f = factor * &const_factor;
                        self.add_term(v, &f, manager)
                    }
                    None => {
                        self.constant += factor * &const_factor;
                        true
                    }
                }
            }
            _ => false,
        }
    }

    /// Integer-valued: every variable Int-sorted, every coefficient and the
    /// constant integral. The checker decides the same from the domains.
    fn integer_valued(&self, manager: &TermManager) -> bool {
        self.constant.denom().is_one()
            && self.coefs.iter().all(|(&var, coef)| {
                coef.denom().is_one()
                    && manager
                        .get(var)
                        .is_some_and(|t| t.sort == manager.sorts.int_sort)
            })
    }

    /// `self -= other`.
    fn subtract(&mut self, other: &LinExpr) {
        self.constant -= &other.constant;
        for (&var, coef) in &other.coefs {
            let slot = self.coefs.entry(var).or_insert_with(BigRational::zero);
            *slot -= coef;
            if slot.is_zero() {
                self.coefs.remove(&var);
            }
        }
    }

    /// `factor · self`.
    fn scaled(&self, factor: &BigRational) -> LinExpr {
        let mut out = self.clone();
        for coef in out.coefs.values_mut() {
            *coef *= factor;
        }
        out.constant *= factor;
        out
    }

    /// `self = -self`.
    fn negate(&mut self) {
        for coef in self.coefs.values_mut() {
            *coef = -core::mem::replace(coef, BigRational::zero());
        }
        self.constant = -core::mem::replace(&mut self.constant, BigRational::zero());
    }
}

fn is_arith_sort(sort: SortId, manager: &TermManager) -> bool {
    sort == manager.sorts.int_sort || sort == manager.sorts.real_sort
}

/// One fact of a decoded lemma, `expr ⋈ 0` (`expr` is the atom's left side
/// minus its right side), as the checker's constraint is built from it. An
/// equality gives two facts, its `≤` half first.
#[derive(Clone)]
struct Fact {
    expr: LinExpr,
    sense: Sense,
    strict: bool,
    /// The `≤` half of an equality, whose `≥` half is the next fact: the
    /// search may take either multiple of it.
    equality: bool,
}

impl Fact {
    fn new(expr: LinExpr, sense: Sense, strict: bool) -> Self {
        Self {
            expr,
            sense,
            strict,
            equality: false,
        }
    }
}

struct Decoded {
    facts: Vec<Fact>,
    /// `t ≠ k` as `t − k`: each splits into two branches.
    disequalities: Vec<LinExpr>,
    /// Every variable the facts name, by term, with its domain.
    variables: Vec<(TermId, Domain)>,
}

/// Decode a lemma's literals. `polarity = false` asserts the atom in the
/// negated conjunction; `true` asserts its negation.
fn decode(lemma: &[(TermId, bool)], manager: &TermManager) -> Option<Decoded> {
    let mut facts: Vec<Fact> = Vec::with_capacity(lemma.len());
    let mut disequalities: Vec<LinExpr> = Vec::new();
    for &(atom, polarity) in lemma {
        let term = manager.get(atom)?;
        enum Rel {
            Lt,
            Le,
            Gt,
            Ge,
            Eq,
        }
        let (rel, lhs, rhs) = match &term.kind {
            TermKind::Lt(a, b) => (Rel::Lt, *a, *b),
            TermKind::Le(a, b) => (Rel::Le, *a, *b),
            TermKind::Gt(a, b) => (Rel::Gt, *a, *b),
            TermKind::Ge(a, b) => (Rel::Ge, *a, *b),
            TermKind::Eq(a, b) => (Rel::Eq, *a, *b),
            _ => return None,
        };
        if !matches!(rel, Rel::Eq)
            && !(is_arith_sort(manager.get(lhs)?.sort, manager)
                || is_arith_sort(manager.get(rhs)?.sort, manager))
        {
            return None;
        }
        let mut expr = LinExpr::default();
        if !expr.add_term(lhs, &BigRational::one(), manager)
            || !expr.add_term(rhs, &BigRational::from(BigInt::from(-1)), manager)
        {
            return None;
        }
        // Relation of the *asserted* literal.
        let (sense, strict) = match (rel, polarity) {
            (Rel::Lt, false) => (Sense::Le, true),
            (Rel::Lt, true) => (Sense::Ge, false),
            (Rel::Le, false) => (Sense::Le, false),
            (Rel::Le, true) => (Sense::Ge, true),
            (Rel::Gt, false) => (Sense::Ge, true),
            (Rel::Gt, true) => (Sense::Le, false),
            (Rel::Ge, false) => (Sense::Ge, false),
            (Rel::Ge, true) => (Sense::Le, true),
            (Rel::Eq, false) => {
                let mut le_half = Fact::new(expr.clone(), Sense::Le, false);
                le_half.equality = true;
                facts.push(le_half);
                facts.push(Fact::new(expr, Sense::Ge, false));
                continue;
            }
            // Negates to a disequality: exact over an integer-valued
            // expression only.
            (Rel::Eq, true) => {
                if !expr.integer_valued(manager) {
                    return None;
                }
                disequalities.push(expr);
                continue;
            }
        };
        facts.push(Fact::new(expr, sense, strict));
    }
    let mut variables: Vec<TermId> = facts
        .iter()
        .flat_map(|fact| fact.expr.coefs.keys().copied())
        .chain(disequalities.iter().flat_map(|d| d.coefs.keys().copied()))
        .collect();
    variables.sort_unstable();
    variables.dedup();
    let variables = variables
        .into_iter()
        .map(|var| {
            let domain = if manager
                .get(var)
                .is_some_and(|t| t.sort == manager.sorts.int_sort)
            {
                Domain::Integer
            } else {
                Domain::Real
            };
            (var, domain)
        })
        .collect();
    Some(Decoded {
        facts,
        disequalities,
        variables,
    })
}

/// The problem as the checker sees it: one constraint per fact, coefficients
/// in variable order.
fn problem(facts: &[Fact], variables: &[(TermId, Domain)]) -> Problem {
    let index: FxHashMap<TermId, u32> = variables
        .iter()
        .enumerate()
        .map(|(i, &(var, _))| (var, i as u32))
        .collect();
    Problem {
        variables: variables.iter().map(|&(_, domain)| domain).collect(),
        constraints: facts
            .iter()
            .map(|fact| {
                let mut coeffs: Vec<(u32, BigRational)> = fact
                    .expr
                    .coefs
                    .iter()
                    .filter_map(|(&var, coef)| index.get(&var).map(|&i| (i, coef.clone())))
                    .collect();
                coeffs.sort_unstable_by_key(|&(i, _)| i);
                Constraint {
                    coeffs,
                    constant: fact.expr.constant.clone(),
                    sense: fact.sense,
                    strict: fact.strict,
                }
            })
            .collect(),
    }
}

/// A row of the search: `expr ≤ 0`, strict or not, with the multiples of the
/// facts it was made from. Inequalities keep nonnegative multiples; only an
/// equality's `≤` half takes a multiple of either sign, which stands for the
/// opposite multiple of its `≥` half.
#[derive(Clone)]
struct Row {
    expr: LinExpr,
    strict: bool,
    weights: Vec<BigRational>,
}

/// Cuts the search derives at most, each a row of the pool thereafter.
const CUTS_MAX: usize = 64;

/// Search for a refutation of the facts: substitute the equalities, derive
/// what cuts the rows admit (see the module's header), eliminate the rest,
/// and return the certificate behind the first constant row the facts
/// forbid – a Farkas combination of the facts and of the cuts. `None` when
/// the search runs out of variables without one, meets a cap, or lands on a
/// row whose multiples are no certificate (a negative multiple of an
/// inequality).
fn farkas_certificate(facts: &[Fact], manager: &TermManager) -> Option<Certificate> {
    let n = facts.len();
    // One slot per fact, empty for the `≥` halves of equalities: those are
    // the negative multiples of their `≤` halves.
    let mut rows: Vec<Option<Row>> = Vec::with_capacity(n);
    for (i, fact) in facts.iter().enumerate() {
        if i > 0 && facts[i - 1].equality && fact.sense == Sense::Ge {
            rows.push(None);
            continue;
        }
        rows.push(Some(row_of(fact, i, n, manager)));
    }

    // The equalities: each removes a variable from every other row, as a
    // multiple of itself – either sign, as an equation allows. Each is also
    // a source of cuts, both ways round, once the earlier ones have had
    // their say on it.
    let mut sources: Vec<Row> = Vec::new();
    for j in 0..n {
        if !facts[j].equality {
            continue;
        }
        let Some(equal) = rows[j].take() else {
            continue;
        };
        if equal.expr.coefs.is_empty() {
            // `0 = c`: spent. `c > 0` forbids its `≤` half, `c < 0` its `≥`
            // half, which is the negated multiples.
            if equal.expr.constant.is_zero() {
                continue;
            }
            let weights = if equal.expr.constant.is_positive() {
                equal.weights
            } else {
                equal.weights.iter().map(|w| -w.clone()).collect()
            };
            return cert_from_weights(facts, &[], &weights);
        }
        // A source of cuts both ways round.
        sources.push(equal.clone());
        let mut negated = equal.clone();
        negated.expr.negate();
        for weight in negated.weights.iter_mut() {
            *weight = -core::mem::replace(weight, BigRational::zero());
        }
        sources.push(negated);
        let (&var, coef) = equal.expr.coefs.iter().min_by_key(|&(var, _)| var)?;
        for row in rows.iter_mut().flatten() {
            let Some(mine) = row.expr.coefs.get(&var).cloned() else {
                continue;
            };
            let factor = &mine / coef;
            // What goes is `factor` times the equality's ROW, which earlier
            // equalities may already have rewritten into a combination of
            // facts: its whole weight vector goes with it.
            row.expr.subtract(&equal.expr.scaled(&factor));
            for (weight, own) in row.weights.iter_mut().zip(&equal.weights) {
                *weight -= &factor * own;
            }
        }
    }
    let mut pool = Pool {
        rows: rows.into_iter().flatten().collect(),
        cuts: Vec::new(),
        keys: FxHashSet::default(),
    };
    for row in pool.rows.clone() {
        pool.derive_a_cut(&row, facts, manager);
    }
    for row in &sources {
        pool.derive_a_cut(row, facts, manager);
    }

    // Fourier–Motzkin elimination over what is left, the cuts included.
    let mut rounds = 0usize;
    loop {
        if let Some(row) = pool.rows.iter().find(|row| contradicts(row)) {
            return cert_from_weights(facts, &pool.cuts, &row.weights);
        }
        let Some(var) = pick_variable(&pool.rows) else {
            return None; // eliminated everything without a contradiction
        };
        let mut upper: Vec<Row> = Vec::new();
        let mut lower: Vec<Row> = Vec::new();
        let mut rest: Vec<Row> = Vec::new();
        for mut row in core::mem::take(&mut pool.rows) {
            let Some(c) = row.expr.coefs.remove(&var) else {
                rest.push(row);
                continue;
            };
            let abs = c.abs();
            for coef in row.expr.coefs.values_mut() {
                *coef /= &abs;
            }
            row.expr.constant /= &abs;
            for weight in row.weights.iter_mut() {
                *weight /= &abs;
            }
            if c.is_positive() {
                // `v + R ≤ 0` is `v ≤ −R`.
                row.expr.negate();
                upper.push(row);
            } else {
                // `−v + R ≤ 0` is `v ≥ R`.
                lower.push(row);
            }
        }
        let mut fresh: Vec<Row> = Vec::new();
        for l in &lower {
            for u in &upper {
                // `v ≥ L` and `v ≤ U` give `L − U ≤ 0`, strict if either is.
                let mut expr = l.expr.clone();
                expr.subtract(&u.expr);
                let weights = l
                    .weights
                    .iter()
                    .zip(&u.weights)
                    .map(|(a, b)| a + b)
                    .collect();
                fresh.push(Row {
                    expr,
                    strict: l.strict || u.strict,
                    weights,
                });
            }
        }
        for row in &fresh {
            pool.derive_a_cut(row, facts, manager);
        }
        pool.rows = rest;
        pool.rows.extend(fresh);
        rounds += 1;
        if rounds > ROUNDS_MAX || pool.rows.len() > ROWS_MAX {
            return None;
        }
    }
}

/// The fact as a row of the search: `E ≤ 0`, tightened by one where strict
/// and integer-valued, and strict where strict and not.
fn row_of(fact: &Fact, i: usize, width: usize, manager: &TermManager) -> Row {
    let mut expr = fact.expr.clone();
    if fact.sense == Sense::Ge {
        expr.negate();
    }
    let tighten = fact.strict && fact.expr.integer_valued(manager);
    if tighten {
        expr.constant += BigRational::one();
    }
    let mut weights = vec![BigRational::zero(); width];
    weights[i] = BigRational::one();
    Row {
        expr,
        strict: fact.strict && !tighten,
        weights,
    }
}

/// The rows the search works on, and the cuts it has derived from them. A
/// cut joins the pool as a row of its own, a unit multiple of itself.
struct Pool {
    rows: Vec<Row>,
    cuts: Vec<Cut>,
    /// The rows already cut from, by coefficients and constant.
    keys: FxHashSet<(Vec<(TermId, BigInt)>, BigInt)>,
}

impl Pool {
    /// Whether `row` is a cut: a non-strict row whose coefficients, over a
    /// common denominator, are integral with a constant left to round.
    fn derive_a_cut(&mut self, row: &Row, facts: &[Fact], manager: &TermManager) {
        if row.strict || self.cuts.len() >= CUTS_MAX {
            return;
        }
        let n = facts.len();
        let cut = match cut_of(row, facts, manager) {
            Some(cut) => cut,
            None => return,
        };
        if !self.keys.insert(cut.key()) {
            return;
        }
        let (definition, expr, constant) = cut.into_parts();
        let index = n + self.cuts.len();
        for other in self.rows.iter_mut() {
            other.weights.push(BigRational::zero());
        }
        let mut weights = vec![BigRational::zero(); index + 1];
        weights[index] = BigRational::one();
        self.rows.push(Row {
            expr: LinExpr {
                coefs: expr,
                constant,
            },
            strict: false,
            weights,
        });
        self.cuts.push(definition);
    }
}

/// The cut a row admits, if any: its definition for the checker, the
/// integral coefficients and the rounded constant of the row it becomes.
struct CutFound {
    definition: Cut,
    coeffs: Vec<(TermId, BigInt)>,
    constant: BigInt,
}

impl CutFound {
    fn key(&self) -> (Vec<(TermId, BigInt)>, BigInt) {
        (self.coeffs.clone(), self.constant.clone())
    }

    fn into_parts(self) -> (Cut, FxHashMap<TermId, BigRational>, BigRational) {
        let coeffs = self
            .coeffs
            .into_iter()
            .map(|(var, coef)| (var, BigRational::from(coef)))
            .collect();
        (self.definition, coeffs, BigRational::from(self.constant))
    }
}

/// The cut a row admits: `λ · row` with `λ` the least multiple that makes
/// every coefficient integral and their gcd `1` – a `gcd` normalization
/// (`2x < 2` is `x ≤ 0`) or the normalization of an elimination row (`x/3 +
/// 2y/5 ≤ −1/2` is `5x + 6y ≤ ⌈−15/2⌉`). The cut is worth deriving only
/// where the constant has a fraction to lose, and only where the row's
/// variables are all integers. The definition carries the multiples of the
/// rows the cut came from, an equality's `≤` half taken through its `≥` half
/// when its multiple is negative; a negative multiple of an inequality is no
/// cut the checker can read.
fn cut_of(row: &Row, facts: &[Fact], manager: &TermManager) -> Option<CutFound> {
    let int_sort = manager.sorts.int_sort;
    if !row.expr.coefs.is_empty()
        && !row
            .expr
            .coefs
            .keys()
            .all(|var| manager.get(*var).is_some_and(|t| t.sort == int_sort))
    {
        return None;
    }
    // `q` clears the denominators; `g` is what is left to divide by. A row
    // whose denominators do not clear within a machine word is left alone:
    // the numbers would grow for a cut the round budget rarely reaches.
    let mut q = BigInt::one();
    for coefficient in row.expr.coefs.values() {
        q = q.lcm(coefficient.denom());
        if q.bits() > 64 {
            return None;
        }
    }
    let mut scaled: Vec<(TermId, BigInt)> = row
        .expr
        .coefs
        .iter()
        .map(|(&var, coefficient)| (var, (&q * coefficient.numer()) / coefficient.denom()))
        .collect();
    scaled.sort_unstable_by_key(|&(var, _)| var);
    let mut g = BigInt::zero();
    for (_, coefficient) in &scaled {
        g = g.gcd(coefficient);
    }
    if g.is_zero() {
        return None; // a constant row
    }
    // `λ = q / g`: the coefficients are `scaled / g`, integral and coprime.
    let lambda = BigRational::new(q.clone(), g.clone());
    let constant = &lambda * &row.expr.constant;
    if constant.denom().is_one() {
        return None; // nothing to round
    }
    let rounded = ceil(&constant);
    for (_, coefficient) in scaled.iter_mut() {
        *coefficient /= &g;
    }
    // The multiples of the rows, `λ` times the row's own, over a denominator.
    let mut denominator = BigInt::one();
    let multiples: Vec<BigRational> = row.weights.iter().map(|w| &lambda * w).collect();
    for multiple in &multiples {
        denominator = denominator.lcm(multiple.denom());
        if denominator.bits() > 64 {
            return None;
        }
    }
    let n = facts.len();
    let mut terms = Vec::new();
    for (i, multiple) in multiples.iter().enumerate() {
        if multiple.is_zero() {
            continue;
        }
        let numerator = multiple.numer() * (&denominator / multiple.denom());
        if numerator.is_positive() {
            terms.push(Summand {
                fact: i,
                multiplier: numerator.magnitude().clone(),
            });
        } else if i < n && facts[i].equality {
            terms.push(Summand {
                fact: i + 1,
                multiplier: (-numerator).magnitude().clone(),
            });
        } else {
            return None;
        }
    }
    Some(CutFound {
        definition: Cut {
            terms,
            denominator: denominator.magnitude().clone(),
        },
        coeffs: scaled,
        constant: rounded.numer().clone(),
    })
}

/// `⌈value⌉`.
fn ceil(value: &BigRational) -> BigRational {
    if value.denom().is_one() {
        return value.clone();
    }
    let (quotient, remainder) = (value.numer() / value.denom(), value.numer() % value.denom());
    let mut floored = quotient;
    if !remainder.is_zero() && value.is_negative() {
        floored -= BigInt::one();
    }
    BigRational::from(floored + BigInt::one())
}

/// Whether a constant row is one the facts forbid: `c ≤ 0` with `c > 0`, or
/// `c < 0` with `c ≥ 0`. A row that still names a variable forbids nothing.
fn contradicts(row: &Row) -> bool {
    if !row.expr.coefs.is_empty() {
        return false;
    }
    let c = &row.expr.constant;
    if row.strict {
        !c.is_negative()
    } else {
        c.is_positive()
    }
}

/// The certificate a row's multiples make over the facts and the cuts: the
/// cuts as derived, and the final sum scaled to whole numbers, every
/// multiple of an inequality positive, and an equality's `≤` half taken
/// through its `≥` half when its multiple is negative. `None` where the
/// multiples are no certificate (the search went wrong).
fn cert_from_weights(facts: &[Fact], cuts: &[Cut], weights: &[BigRational]) -> Option<Certificate> {
    let n = facts.len();
    let lcm = weights
        .iter()
        .filter(|w| !w.is_zero())
        .fold(BigInt::one(), |acc, w| acc.lcm(w.denom()));
    let mut terms = Vec::new();
    for (i, w) in weights.iter().enumerate() {
        if w.is_zero() {
            continue;
        }
        let scaled = w * &lcm;
        if !scaled.denom().is_one() {
            return None;
        }
        let numerator = scaled.numer().clone();
        if numerator.is_positive() {
            terms.push(Summand {
                fact: i,
                multiplier: numerator.magnitude().clone(),
            });
        } else if i < n && facts[i].equality {
            terms.push(Summand {
                fact: i + 1,
                multiplier: (-numerator).magnitude().clone(),
            });
        } else {
            return None;
        }
    }
    Some(Certificate {
        cuts: cuts.to_vec(),
        terms,
    })
}

/// The variable to eliminate next: the one whose bounds pair up the least,
/// so the fewest rows are made; ties go to the smallest term.
fn pick_variable(rows: &[Row]) -> Option<TermId> {
    let mut ups: FxHashMap<TermId, usize> = FxHashMap::default();
    let mut downs: FxHashMap<TermId, usize> = FxHashMap::default();
    for row in rows {
        for (&var, coef) in &row.expr.coefs {
            if coef.is_positive() {
                *ups.entry(var).or_default() += 1;
            } else {
                *downs.entry(var).or_default() += 1;
            }
        }
    }
    rows.iter()
        .flat_map(|row| row.expr.coefs.keys())
        .copied()
        .min_by_key(|var| {
            (
                ups.get(var).copied().unwrap_or(0) * downs.get(var).copied().unwrap_or(0),
                *var,
            )
        })
}

#[cfg(test)]
mod tests;
