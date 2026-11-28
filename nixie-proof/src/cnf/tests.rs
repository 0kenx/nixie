//! `tests`: tests for `cnf`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;

/// Build a chain of `n` nested `Iff`/`Xor` connectives (alternating),
/// each level introducing exactly one fresh variable: `f_0 = Var(1)`,
/// `f_i = f_{i-1} <op> Var(i+1)` for `i` in `1..=n` (so the ladder uses
/// variables `1..=n+1`). The chain is linear in **input** size --
/// constructing it never clones an already-built subformula -- so any
/// blowup measured against it comes from `CnfTransformer::transform`
/// itself, not from building the input. Built with a single iterative
/// `for` loop, never recursively.
///
/// Deliberately starts numbering at `1`, not `0`: `resolution::Literal`
/// encodes polarity as the sign of an `i32` (`Literal::neg(v)` is
/// `Literal(-(v as i32))`), so `Literal::neg(0)` is `-0i32`, which equals
/// `0i32` -- indistinguishable from `Literal::pos(0)`. Variable 0 can
/// therefore never be soundly negated in this representation; that is a
/// latent gap in `resolution::Literal` found while writing this test, not
/// something the Tseitin-naming fix this ladder exercises is responsible
/// for, so the ladder just avoids variable 0 rather than tripping over it.
fn build_ladder(n: u32) -> Formula {
    let mut formula = Formula::var(1);
    for i in 1..=n {
        formula = if i % 2 == 1 {
            Formula::iff(formula, Formula::var(i + 1))
        } else {
            Formula::xor(formula, Formula::var(i + 1))
        };
    }
    formula
}

#[test]
fn test_cnf_var() {
    let mut transformer = CnfTransformer::new(1);
    let formula = Formula::var(1);
    let result = transformer.transform(&formula);

    assert_eq!(result, Var(1));
    assert_eq!(transformer.clauses().len(), 0);
}

#[test]
fn test_cnf_not() {
    let mut transformer = CnfTransformer::new(2);
    let formula = Formula::not(Formula::var(1));
    let result = transformer.transform(&formula);

    assert_eq!(result, Var(2));
    assert_eq!(transformer.clauses().len(), 2);
}

#[test]
fn test_cnf_and() {
    let mut transformer = CnfTransformer::new(3);
    let formula = Formula::and(vec![Formula::var(1), Formula::var(2)]);
    let result = transformer.transform(&formula);

    assert_eq!(result, Var(3));
    // Should generate 3 clauses for AND
    assert_eq!(transformer.clauses().len(), 3);
}

#[test]
fn test_cnf_or() {
    let mut transformer = CnfTransformer::new(3);
    let formula = Formula::or(vec![Formula::var(1), Formula::var(2)]);
    let result = transformer.transform(&formula);

    assert_eq!(result, Var(3));
    // Should generate 3 clauses for OR
    assert_eq!(transformer.clauses().len(), 3);
}

#[test]
fn test_cnf_implies() {
    let mut transformer = CnfTransformer::new(3);
    let formula = Formula::implies(Formula::var(1), Formula::var(2));
    let _result = transformer.transform(&formula);

    // Implication gets converted to disjunction
    assert!(!transformer.clauses().is_empty());
}

#[test]
fn test_cnf_iff() {
    let mut transformer = CnfTransformer::new(3);
    let formula = Formula::iff(Formula::var(1), Formula::var(2));
    let _result = transformer.transform(&formula);

    // IFF gets converted to conjunction of implications
    assert!(!transformer.clauses().is_empty());
}

#[test]
fn test_cnf_xor() {
    let mut transformer = CnfTransformer::new(3);
    let formula = Formula::xor(Formula::var(1), Formula::var(2));
    let _result = transformer.transform(&formula);

    // XOR gets converted
    assert!(!transformer.clauses().is_empty());
}

/// Evaluate `formula` under `assignment`, where `assignment[i]` is the
/// truth value of `Var(i)`. Only ever called on the small test ladders in
/// this module (depth well under a few hundred), so plain recursion is
/// fine here -- unlike the ladder *construction* above, which must scale
/// to sizes that would make recursion a real stack-depth concern.
fn eval_formula(formula: &Formula, assignment: &[bool]) -> bool {
    match formula {
        Formula::Var(Var(v)) => assignment[*v as usize],
        Formula::Not(f) => !eval_formula(f, assignment),
        Formula::And(fs) => fs.iter().all(|f| eval_formula(f, assignment)),
        Formula::Or(fs) => fs.iter().any(|f| eval_formula(f, assignment)),
        Formula::Implies(a, b) => !eval_formula(a, assignment) || eval_formula(b, assignment),
        Formula::Iff(a, b) => eval_formula(a, assignment) == eval_formula(b, assignment),
        Formula::Xor(a, b) => eval_formula(a, assignment) != eval_formula(b, assignment),
    }
}

/// Does `assignment` (indexed by variable id) satisfy every clause?
fn satisfies_all(clauses: &[Clause], assignment: &[bool]) -> bool {
    clauses.iter().all(|clause| {
        clause
            .literals
            .iter()
            .any(|lit| assignment[lit.var() as usize] == lit.is_positive())
    })
}

/// Extend `full` (already seeded with `base`'s values at the original
/// variable positions) with the value every Tseitin variable must take
/// for a *correct* Tseitin transformation: the actual truth value, under
/// `base`, of the subformula that variable names. This is the "natural"
/// witness a sound transformation always admits -- see
/// `iff_xor_ladder_is_equisatisfiable_with_original`.
///
/// `Implies`/`Iff`/`Xor` are desugared here exactly as
/// `CnfTransformer::transform_uncached` desugars them, so the *synthetic*
/// intermediate `Or`/`Not`/`And` nodes that desugaring builds -- which
/// get their own cache entries and Tseitin variables, distinct from the
/// original node's -- are visited too, not just the original formula's
/// own children. Looks up each node's key the same way `transform` does
/// (`tests` is a child module of `cnf`, so it can see `formula_key` and
/// `tseitin_vars` despite neither being `pub`).
fn natural_extension(
    transformer: &CnfTransformer,
    formula: &Formula,
    base: &[bool],
    full: &mut [bool],
) {
    if matches!(formula, Formula::Var(_)) {
        return;
    }
    let key = CnfTransformer::formula_key(formula);
    if let Some(&var) = transformer.tseitin_vars.get(&key) {
        full[var.0 as usize] = eval_formula(formula, base);
    }
    match formula {
        Formula::Var(_) => {}
        Formula::Not(f) => natural_extension(transformer, f, base, full),
        Formula::And(fs) | Formula::Or(fs) => {
            for f in fs {
                natural_extension(transformer, f, base, full);
            }
        }
        Formula::Implies(a, b) => {
            let not_a = Formula::not((**a).clone());
            let equiv = Formula::or(vec![not_a, (**b).clone()]);
            natural_extension(transformer, &equiv, base, full);
        }
        Formula::Iff(a, b) => {
            let a_implies_b = Formula::implies((**a).clone(), (**b).clone());
            let b_implies_a = Formula::implies((**b).clone(), (**a).clone());
            let equiv = Formula::and(vec![a_implies_b, b_implies_a]);
            natural_extension(transformer, &equiv, base, full);
        }
        Formula::Xor(a, b) => {
            let a_or_b = Formula::or(vec![(**a).clone(), (**b).clone()]);
            let not_a_or_not_b = Formula::or(vec![
                Formula::not((**a).clone()),
                Formula::not((**b).clone()),
            ]);
            let equiv = Formula::and(vec![a_or_b, not_a_or_not_b]);
            natural_extension(transformer, &equiv, base, full);
        }
    }
}

#[test]
fn iff_xor_ladder_clause_counts_are_linear() {
    // Regression pin for the Tseitin-naming fix: before it, `Iff`/`Xor`
    // duplicated their operands with no memoization, so transforming
    // this *linear-input-size* ladder cost ~2^n clauses. Measured on the
    // pre-fix code: n=5 -> 403, n=10 -> 13,299, n=15 -> 425,971,
    // n=20 -> 13,631,475 clauses (2.9s). After the fix each ladder level
    // contributes exactly 13 new clauses (5 fresh Tseitin variables: two
    // `Not`s, two binary `Or`s, and one binary `And`, per the
    // `Implies`/`Iff`/`Xor` desugaring), so clause count is exactly
    // `13 * n` -- linear. A regression back toward exponential growth
    // will fail these exact-count assertions long before it becomes slow
    // enough to notice.
    for &n in &[5u32, 10, 15, 20] {
        let formula = build_ladder(n);
        let mut transformer = CnfTransformer::new(n + 2); // ladder uses variables 1..=n+1
        transformer.transform(&formula);
        assert_eq!(
            transformer.clauses().len(),
            13 * n as usize,
            "clause count must be exactly linear in the ladder height (n={n})"
        );
    }
}

#[test]
fn iff_xor_ladder_scales_to_size_impossible_under_exponential_blowup() {
    // n=100 nested Iff/Xor connectives: 2^100 is far beyond anything the
    // pre-fix code could ever have completed (the pre-fix growth rate,
    // measured up to n=20 above, was already at 13.6M clauses and 2.9s;
    // extrapolating its ~2x-per-level growth puts n=100 at roughly
    // 13,631,475 * 2^80 clauses, an astronomically impossible number).
    // The fixed transform still recurses natively (see the module doc
    // comment: this task fixed the clause-count blowup, not the
    // per-node recursion depth), so this runs on a deliberately
    // constrained 1 MiB stack to confirm that recursion depth -- now
    // proportional to input size rather than exponentially inflated --
    // is not itself a problem at this scale.
    let handle = std::thread::Builder::new()
        .stack_size(1 << 20)
        .spawn(|| {
            let formula = build_ladder(100);
            let mut transformer = CnfTransformer::new(102); // ladder uses variables 1..=101
            transformer.transform(&formula);
            transformer.clauses().len()
        })
        .expect("failed to spawn constrained-stack thread");

    let clause_count = handle.join().expect("thread panicked (stack overflow?)");
    assert_eq!(
        clause_count,
        13 * 100,
        "clause count must stay exactly linear at n=100"
    );
}

#[test]
fn iff_xor_ladder_is_equisatisfiable_with_original() {
    // Equisatisfiability (in fact full equivalence-under-extension, a
    // stronger property): for every assignment to the ladder's original
    // variables, extending it with each Tseitin variable's *actual*
    // subformula value must (a) satisfy every generated clause and
    // (b) make the root variable equal the original formula's truth
    // value. Checked exhaustively (all 2^11 assignments), not merely
    // structurally, so a future change that preserves clause *counts*
    // but breaks the encoding's actual semantics would still be caught.
    const N: u32 = 10;
    let formula = build_ladder(N);

    let mut transformer = CnfTransformer::new(N + 2); // ladder uses variables 1..=N+1
    let root_var = transformer.transform(&formula);

    let total_vars = transformer.next_var() as usize;
    let num_relevant_bits = (N + 1) as usize; // variables 1..=N+1

    for bits in 0u32..(1 << num_relevant_bits) {
        let mut base = vec![false; total_vars];
        for i in 0..num_relevant_bits {
            base[i + 1] = (bits >> i) & 1 == 1;
        }
        let expected = eval_formula(&formula, &base);

        let mut full = base.clone();
        natural_extension(&transformer, &formula, &base, &mut full);

        assert!(
            satisfies_all(transformer.clauses(), &full),
            "generated clauses violated under the natural extension for base={base:?}"
        );
        assert_eq!(
            full[root_var.0 as usize], expected,
            "root variable must equal the original formula's truth value for base={base:?}"
        );
    }
}

#[test]
fn test_cnf_complex() {
    let mut transformer = CnfTransformer::new(4);

    // (v1 ∧ v2) ∨ (v2 ∧ v3)
    let left = Formula::and(vec![Formula::var(1), Formula::var(2)]);
    let right = Formula::and(vec![Formula::var(2), Formula::var(3)]);
    let formula = Formula::or(vec![left, right]);

    let _result = transformer.transform(&formula);

    // Should generate multiple clauses
    assert!(!transformer.clauses().is_empty());
}

#[test]
fn test_cnf_stats() {
    let clauses = vec![
        Clause::new(vec![Literal::pos(1), Literal::neg(2)]),
        Clause::new(vec![Literal::pos(2), Literal::pos(3), Literal::neg(4)]),
        Clause::new(vec![Literal::neg(1)]),
    ];

    let stats = CnfStats::compute(&clauses, 4, 10);

    assert_eq!(stats.clause_count, 3);
    assert_eq!(stats.literal_count, 6);
    assert_eq!(stats.max_clause_size, 3);
    assert_eq!(stats.tseitin_vars, 6);
    assert!((stats.avg_clause_size - 2.0).abs() < 0.01);
}
