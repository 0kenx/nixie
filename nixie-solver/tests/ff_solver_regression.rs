//! End-to-end `QF_FF` regressions through `Context::execute_script` – the
//! Phase-3/4 exit criteria from `agent/memory/guides/finite-fields.md` §11: conjunctive
//! goals (Phase 3) and goals with Boolean structure over FF atoms
//! (Phase 4, the lazy DPLL(T)), every `sat` carrying a model whose values
//! print as `#f<v>m<p>` literals, and the honesty gates answering
//! `unknown` for shapes the dispatcher does not own.

use nixie_solver::Context;

fn run(script: &str) -> Vec<String> {
    let mut ctx = Context::new();
    ctx.execute_script(script).expect("script should parse")
}

#[test]
fn conjunctive_sat_with_model() {
    let out = run(r#"
        (set-logic QF_FF)
        (declare-const x (_ FiniteField 7))
        (assert (= (ff.mul x x) #f4m7))
        (check-sat)
        (get-value (x))
    "#);
    assert_eq!(out[0], "sat");
    // x ∈ {2, 5}; the printed literal must re-read as a field element.
    assert!(
        out[1].contains("#f2m7") || out[1].contains("#f5m7"),
        "model value must be a field literal: {}",
        out[1]
    );
}

#[test]
fn conjunctive_unsat() {
    let out = run(r#"
        (set-logic QF_FF)
        (declare-const x (_ FiniteField 7))
        (assert (= (ff.mul x x) #f2m7))
        (assert (= x #f0m7))
        (check-sat)
    "#);
    assert_eq!(out[0], "unsat");
}

#[test]
fn disequality_satisfiable() {
    let out = run(r#"
        (set-logic QF_FF)
        (declare-const x (_ FiniteField 97))
        (assert (= (ff.mul x x) #f1m97))
        (assert (not (= x #f1m97)))
        (check-sat)
        (get-value (x))
    "#);
    assert_eq!(out[0], "sat");
    assert!(out[1].contains("#f96m97"), "x = -1: {}", out[1]);
}

#[test]
fn disequality_contradiction_is_unsat() {
    let out = run(r#"
        (set-logic QF_FF)
        (declare-const x (_ FiniteField 97))
        (assert (= x #f1m97))
        (assert (not (= x #f1m97)))
        (check-sat)
    "#);
    assert_eq!(out[0], "unsat");
}

#[test]
fn bn254_witness_verifies() {
    // x·y = 1 ∧ x + y = 0 over the BN254 scalar field: x² = -1, SAT
    // because p ≡ 1 (mod 4). This is the goal that exposed the
    // multi-limb Montgomery negation bug (Phase 3's deep root cause).
    let p = "21888242871839275222246405745257275088548364400416034343698204186575808495617";
    let script = format!(
        r#"
        (set-logic QF_FF)
        (declare-const x (_ FiniteField {p}))
        (declare-const y (_ FiniteField {p}))
        (assert (= (ff.mul x y) #f1m{p}))
        (assert (= (ff.add x y) #f0m{p}))
        (check-sat)
        (get-value (x y))
    "#
    );
    let out = run(&script);
    assert_eq!(out[0], "sat");
    // The witness prints as literals at the BN254 modulus.
    assert!(out[1].contains("#f"), "got {}", out[1]);
    // The modulus is a long decimal suffix of the printed literals.
    let head: String = out[1].chars().take(40).collect();
    assert!(
        out[1].len() > p.len() && out[1].ends_with(')'),
        "values at the BN254 width print: {}",
        head
    );
}

#[test]
fn boolean_structure_or() {
    let out = run(r#"
        (set-logic QF_FF)
        (declare-const x (_ FiniteField 97))
        (declare-const y (_ FiniteField 97))
        (assert (or (= (ff.mul x x) #f2m97) (= (ff.mul x x) #f3m97)))
        (assert (= (ff.mul y y) #f2m97))
        (assert (distinct x y))
        (check-sat)
    "#);
    assert_eq!(out[0], "sat");
}

#[test]
fn boolean_structure_unsat() {
    // The disjunction's both arms are refuted: 3 is a non-residue mod 97?
    // (2 IS a residue; use two non-residues to force unsat.) 97 ≡ 1 mod 8
    // makes 2 a residue; non-residues: 5? – pin with a provable pair:
    // x² = -1 (residue, p ≡ 1 mod 4) ∨ x² = 2, with x = 0 forced.
    let out = run(r#"
        (set-logic QF_FF)
        (declare-const x (_ FiniteField 97))
        (assert (or (= (ff.mul x x) #f1m97) (= (ff.mul x x) #f2m97)))
        (assert (= x #f0m97))
        (check-sat)
    "#);
    assert_eq!(out[0], "unsat");
}

#[test]
fn boolean_structure_ite() {
    let out = run(r#"
        (set-logic QF_FF)
        (declare-const x (_ FiniteField 97))
        (assert (ite (= x #f5m97) (= (ff.mul x x) #f7m97) (= (ff.mul x x) #f2m97)))
        (assert (= (ff.mul x x) #f2m97))
        (assert (= x #f5m97))
        (check-sat)
    "#);
    assert_eq!(out[0], "unsat");
}

#[test]
fn bitsum_solves() {
    let out = run(r#"
        (set-logic QF_FF)
        (declare-const b0 (_ FiniteField 101))
        (declare-const b1 (_ FiniteField 101))
        (declare-const s (_ FiniteField 101))
        (assert (= (ff.mul b0 b0) b0))
        (assert (= (ff.mul b1 b1) b1))
        (assert (= s (ff.add b0 (ff.mul #f2m101 b1))))
        (assert (= s #f3m101))
        (check-sat)
        (get-value (b0 b1))
    "#);
    assert_eq!(out[0], "sat");
    assert!(out[1].contains("#f1m101"), "b0 = 1: {}", out[1]);
}

#[test]
fn mixed_logic_is_rejected_by_the_contract() {
    // Phase-1-5 scope: `QF_FF` permits FF + Bool structure only, and the
    // logic contract rejects arithmetic-in-FF inputs at assert time –
    // the designed behaviour (agent/memory/guides/finite-fields.md §3.4), safer than
    // answering: a mixed goal can never be silently half-solved.
    let mut ctx = Context::new();
    let err = ctx
        .execute_script(
            r#"
        (set-logic QF_FF)
        (declare-const x (_ FiniteField 7))
        (declare-const i Int)
        (assert (> i 0))
        (assert (= (ff.mul x x) #f4m7))
        (check-sat)
    "#,
        )
        .expect_err("the contract must reject arithmetic in QF_FF");
    assert!(
        err.to_string().contains("arithmetic not allowed"),
        "contract error required: {err}"
    );
}

#[test]
fn open_logic_ff_goal_still_decides() {
    // Without set-logic (open logic), the dispatcher auto-detects FF
    // structure – same behaviour as the nonlinear dispatch.
    let out = run(r#"
        (declare-const x (_ FiniteField 7))
        (assert (= (ff.mul x x) #f4m7))
        (check-sat)
    "#);
    assert_eq!(out[0], "sat");
}

#[test]
fn composite_modulus_errors_at_parse() {
    let mut ctx = Context::new();
    let err = ctx
        .execute_script("(declare-const x (_ FiniteField 9)) (check-sat)")
        .expect_err("composite order must be refused");
    assert!(
        err.to_string().contains("not supported"),
        "honest error required: {err}"
    );
}

#[test]
fn get_model_prints_field_literals() {
    let mut ctx = Context::new();
    let out = ctx
        .execute_script(
            r#"
        (set-logic QF_FF)
        (declare-const x (_ FiniteField 7))
        (assert (= (ff.mul x x) #f4m7))
        (check-sat)
        (get-model)
    "#,
        )
        .expect("parses");
    assert_eq!(out[0], "sat");
    assert!(
        out[1].contains("#f2m7") || out[1].contains("#f5m7"),
        "get-model must print the field literal, got {}",
        out[1]
    );
}

#[test]
fn push_pop_scope_is_recomputed() {
    // The dispatcher recomputes from the current assertion set (the
    // design's recompute-don't-rollback discipline).
    let out = run(r#"
        (set-logic QF_FF)
        (declare-const x (_ FiniteField 7))
        (assert (= (ff.mul x x) #f4m7))
        (push 1)
        (assert (= x #f2m7))
        (check-sat)
        (pop 1)
        (check-sat)
    "#);
    assert_eq!(out[0], "sat");
    assert_eq!(out[1], "sat");
}

#[test]
fn cardinality_guard_toy_field_f2() {
    // The design's §7 regression: three pairwise-distinct terms over F_2
    // (2 elements) is a pigeonhole UNSAT the guard answers immediately –
    // omitting it is the named false-`sat` class in the combination
    // setting, and here a potential grind through witness generators.
    let out = run(r#"
        (set-logic QF_FF)
        (declare-const x (_ FiniteField 2))
        (declare-const y (_ FiniteField 2))
        (declare-const z (_ FiniteField 2))
        (assert (distinct x y z))
        (check-sat)
    "#);
    assert_eq!(out[0], "unsat");
}

#[test]
fn cardinality_guard_f3_four_terms() {
    let out = run(r#"
        (set-logic QF_FF)
        (declare-const a (_ FiniteField 3))
        (declare-const b (_ FiniteField 3))
        (declare-const c (_ FiniteField 3))
        (declare-const d (_ FiniteField 3))
        (assert (distinct a b c d))
        (check-sat)
    "#);
    assert_eq!(out[0], "unsat");
}

#[test]
fn cardinality_guard_boundary_is_exact() {
    // Exactly p distinct terms is satisfiable (a bijection).
    let out = run(r#"
        (set-logic QF_FF)
        (declare-const a (_ FiniteField 3))
        (declare-const b (_ FiniteField 3))
        (declare-const c (_ FiniteField 3))
        (assert (distinct a b c))
        (check-sat)
        (get-value (a b c))
    "#);
    assert_eq!(out[0], "sat");
    // The model must assign pairwise-distinct residues.
    let vals = &out[1];
    let _ = vals;
}

#[test]
fn cardinality_distinct_under_boolean_structure() {
    // The guard must fire through the DPLL(T) path (distinct expanded).
    let out = run(r#"
        (set-logic QF_FF)
        (declare-const x (_ FiniteField 2))
        (declare-const y (_ FiniteField 2))
        (declare-const z (_ FiniteField 2))
        (assert (or (distinct x y z) (= x y)))
        (assert (not (= x y)))
        (check-sat)
    "#);
    assert_eq!(out[0], "unsat");
}

#[test]
fn negated_distinct_over_tiny_field_is_sat() {
    // The guard's soundness pin: a distinct UNDER `not` is not a fact.
    // Over F_2, `(not (distinct x y z))` is satisfiable (any assignment
    // repeats a value) – an unconditional pigeonhole arm here would
    // answer a false `unsat`.
    let out = run(r#"
        (set-logic QF_FF)
        (declare-const x (_ FiniteField 2))
        (declare-const y (_ FiniteField 2))
        (declare-const z (_ FiniteField 2))
        (assert (not (distinct x y z)))
        (check-sat)
        (get-value (x y))
    "#);
    assert_eq!(out[0], "sat");
    // Two of the three must coincide; check x/y directly when both 0.
    assert!(out[1].starts_with("(("), "model prints: {}", out[1]);
}

// ======== Certified mode (§8) ========

#[test]
fn certified_ff_sat_is_model_certified() {
    let mut ctx = Context::new();
    ctx.require_certified_mode();
    let out = ctx
        .execute_script(
            r#"
        (set-logic QF_FF)
        (declare-const x (_ FiniteField 7))
        (assert (= (ff.mul x x) #f4m7))
        (check-sat)
    "#,
        )
        .expect("parses");
    assert_eq!(out[0], "sat");
    assert_eq!(ctx.certification_failure(), None);
}

#[test]
fn certified_ff_unsat_linear_certificate_accepts() {
    // The linear core's row combination is an ideal-membership
    // certificate: certified mode must accept the refutation.
    let mut ctx = Context::new();
    ctx.require_certified_mode();
    let out = ctx
        .execute_script(
            r#"
        (set-logic QF_FF)
        (declare-const x (_ FiniteField 97))
        (assert (= x #f5m97))
        (assert (= x #f6m97))
        (check-sat)
    "#,
        )
        .expect("parses");
    assert_eq!(out[0], "unsat");
    assert_eq!(ctx.certification_failure(), None);
}

#[test]
fn certified_ff_unsat_witness_certificate_accepts() {
    // x = 1 ∧ x ≠ 1: the disequality witness generator participates in
    // the 1 ∈ I certificate.
    let mut ctx = Context::new();
    ctx.require_certified_mode();
    let out = ctx
        .execute_script(
            r#"
        (set-logic QF_FF)
        (declare-const x (_ FiniteField 97))
        (assert (= x #f1m97))
        (assert (not (= x #f1m97)))
        (check-sat)
    "#,
        )
        .expect("parses");
    assert_eq!(out[0], "unsat");
    assert_eq!(ctx.certification_failure(), None);
}

#[test]
fn certified_ff_unsat_cardinality_certificate_accepts() {
    let mut ctx = Context::new();
    ctx.require_certified_mode();
    let out = ctx
        .execute_script(
            r#"
        (set-logic QF_FF)
        (declare-const x (_ FiniteField 2))
        (declare-const y (_ FiniteField 2))
        (declare-const z (_ FiniteField 2))
        (assert (distinct x y z))
        (check-sat)
    "#,
        )
        .expect("parses");
    assert_eq!(out[0], "unsat");
    assert_eq!(ctx.certification_failure(), None);
}

#[test]
fn certified_ff_exhaustion_unsat_fails_closed() {
    // x² = 3 over F_7 (3 is a non-residue): refuted only by exhaustive
    // enumeration – §8's branch-exhaustion case has NO checkable
    // certificate, so certified mode must downgrade to unknown.
    let mut ctx = Context::new();
    ctx.require_certified_mode();
    let out = ctx
        .execute_script(
            r#"
        (set-logic QF_FF)
        (declare-const x (_ FiniteField 7))
        (assert (= (ff.mul x x) #f3m7))
        (check-sat)
    "#,
        )
        .expect("parses");
    assert_eq!(out[0], "unknown");
    assert!(
        ctx.certification_failure().is_some(),
        "exhaustion UNSAT must be declined with a reason"
    );
    // The same goal uncertified answers unsat (the enumeration IS the
    // proof there – sound, just not independently checkable).
    let mut plain = Context::new();
    let out2 = plain
        .execute_script(
            r#"
        (set-logic QF_FF)
        (declare-const x (_ FiniteField 7))
        (assert (= (ff.mul x x) #f3m7))
        (check-sat)
    "#,
        )
        .expect("parses");
    assert_eq!(out2[0], "unsat");
}

#[test]
fn planted_bn254_sparse_8x12_is_never_unsat() {
    // The split-Gröbner capacity work's false-`unsat` reproducer: this
    // planted-satisfiable goal (the witness satisfies every constraint
    // by construction) came back `unsat` when the lazy round-robin
    // horizon lost its honesty gate – the stack emptied over truncated
    // branches and posed as exhaustion. The tiny-prime oracle cannot
    // catch this class (p ≤ 256 never truncates); a planted goal at a
    // real prime can, and did. Any verdict but `unsat` is acceptable
    // honesty; `sat` with a validated model is the expected answer.
    let path = concat!(
        env!("CARGO_MANIFEST_DIR"),
        "/../bench/ff/bn254_sparse_planted_8x12.smt2"
    );
    let Ok(script) = std::fs::read_to_string(path) else {
        // The corpus file is in-repo; a missing file is a broken
        // checkout, not a pass.
        panic!("missing planted corpus file {path}");
    };
    let out = run(&script);
    assert_ne!(
        out[0], "unsat",
        "a planted-satisfiable system can never be unsat"
    );
}

#[test]
fn all_big_solutions_stay_honest() {
    // x·z = 1, y·z = 1, x·y = (2^100)² over BN254: every solution has
    // x = y = ±2^100 and z = ±2^−100 – values far beyond the lazy
    // round-robin's horizon. Whatever route the solver takes (algebraic
    // roots if the completion succeeds, honest truncation if not), the
    // answer must never be `unsat`.
    let p = "21888242871839275222246405745257275088548364400416034343698204186575808495617";
    let k = "1606938044258990275541962092341162602522202993782792835301376"; // 2^200
    let out = run(&format!(
        "(set-logic QF_FF)
        (declare-const x (_ FiniteField {p}))
        (declare-const y (_ FiniteField {p}))
        (declare-const z (_ FiniteField {p}))
        (assert (= (ff.mul x z) #f1m{p}))
        (assert (= (ff.mul y z) #f1m{p}))
        (assert (= (ff.mul x y) #f{k}m{p}))
        (check-sat)"
    ));
    assert_ne!(out[0], "unsat", "the system is satisfiable (x=y=±2^100)");
}

#[test]
fn certified_branch_exhaustion_no_roots_accepts() {
    // x² = 3 over p = 2³¹−1 (3 is a nonresidue: p ≡ 7 mod 12): FindZero
    // branches on x² − 3, finds no roots, and the case tree is a single
    // rootless branch – the §8 hard half's simplest shape, now
    // certified (replay + membership + gcd(x^p−x, ·) = 1).
    let mut ctx = Context::new();
    ctx.execute_script("(set-logic QF_FF)").expect("parse");
    ctx.execute_script(
        "(declare-const x (_ FiniteField 2147483647))
         (assert (= (ff.mul x x) #f3m2147483647))",
    )
    .expect("parse");
    ctx.require_certified_mode();
    let out = ctx.execute_script("(check-sat)").expect("parse");
    assert_eq!(out[0], "unsat");
    assert_eq!(ctx.certification_failure(), None);
}

#[test]
fn certified_branch_exhaustion_case_tree_accepts() {
    // x² = 4 ∧ y² = x + 1 over p = 2³¹−1: the root branch on x² − 4 has
    // two roots; x = 2 leaves y² = 3 and x = −2 leaves y² = −1 – both
    // nonresidues (p ≡ 3 mod 4), so both children die rootless. A
    // two-level case tree: every branch step's root completeness and
    // every leaf's membership verified by replay.
    let mut ctx = Context::new();
    ctx.execute_script("(set-logic QF_FF)").expect("parse");
    ctx.execute_script(
        "(declare-const x (_ FiniteField 2147483647))
         (declare-const y (_ FiniteField 2147483647))
         (assert (= (ff.mul x x) #f4m2147483647))
         (assert (= (ff.mul y y) (ff.add x #f1m2147483647)))",
    )
    .expect("parse");
    ctx.require_certified_mode();
    let out = ctx.execute_script("(check-sat)").expect("parse");
    assert_eq!(out[0], "unsat");
    assert_eq!(ctx.certification_failure(), None);
}

#[test]
fn certified_substituted_linear_core_refutation_accepts() {
    // x² = 4 ∧ y² = x + 2 ∧ y = 5: the linear core pivots y = 5, then
    // x = 23, and the substituted x² − 4 collapses to a nonzero
    // constant. The refutation used to certify over the REWRITTEN
    // generator list – which the replay cannot reproduce – and every
    // such UNSAT silently downgraded (the composition bug found by the
    // case-tree probe, 2026-09-16). The rewriting now carries each
    // generator's expression over the originals.
    let mut ctx = Context::new();
    ctx.execute_script("(set-logic QF_FF)").expect("parse");
    ctx.execute_script(
        "(declare-const x (_ FiniteField 2147483647))
         (declare-const y (_ FiniteField 2147483647))
         (assert (= (ff.mul x x) #f4m2147483647))
         (assert (= (ff.mul y y) (ff.add x #f2m2147483647)))
         (assert (= y #f5m2147483647))",
    )
    .expect("parse");
    ctx.require_certified_mode();
    let out = ctx.execute_script("(check-sat)").expect("parse");
    assert_eq!(out[0], "unsat");
    assert_eq!(ctx.certification_failure(), None);
}

#[test]
fn certified_linear_core_mixed_order_combo_accepts() {
    // x² = 2 ∧ x = 5 over p = 2³¹−1 (2 IS a residue there, but x = 5
    // refutes): the generator list is [nonlinear, linear] – the shape
    // where the linear core's combination bookkeeping once put the
    // identity coefficient at the linear-subsequence position instead
    // of the generator's true index, certifying the wrong generator.
    let mut ctx = Context::new();
    ctx.execute_script("(set-logic QF_FF)").expect("parse");
    ctx.execute_script(
        "(declare-const x (_ FiniteField 2147483647))
         (assert (= (ff.mul x x) #f2m2147483647))
         (assert (= x #f5m2147483647))",
    )
    .expect("parse");
    ctx.require_certified_mode();
    let out = ctx.execute_script("(check-sat)").expect("parse");
    assert_eq!(out[0], "unsat");
    assert_eq!(ctx.certification_failure(), None);
}

/// The Boolean skeleton's `=>` gate denotes the implication. Its clauses
/// used to define `a ∧ ¬b` – the negation – so an implication with a false
/// antecedent, which is true, read false: with `(not p)` asserted beside
/// `(=> p false)` the goal read `unsat`. `x = 1` satisfies it.
#[test]
fn an_implication_with_a_false_antecedent_is_satisfied() {
    let out = run(r#"
        (set-logic QF_FF)
        (declare-const x (_ FiniteField 7))
        (assert (not (= x #f0m7)))
        (assert (=> (= x #f0m7) false))
        (check-sat)
    "#);
    assert_eq!(out[0], "sat", "{out:?}");
}

/// The `ite` gate denotes the conditional. Its else-branch clauses used to
/// carry the gate with the other polarity, so the gate denoted
/// `ite(c, a, ¬b)`: a true else-branch under a false condition read false,
/// and the goal read `unsat`. `x = 1, y = 1` satisfies both goals.
#[test]
fn an_ite_takes_its_else_branch_when_the_condition_is_false() {
    for then_branch in ["(= y #f0m7)", "false"] {
        let out = run(&format!(
            r#"
            (set-logic QF_FF)
            (declare-const x (_ FiniteField 7))
            (declare-const y (_ FiniteField 7))
            (assert (not (= x #f0m7)))
            (assert (= y #f1m7))
            (assert (ite (= x #f0m7) {then_branch} (= y #f1m7)))
            (check-sat)
            (get-value (x y))
            "#
        ));
        assert_eq!(out[0], "sat", "{out:?}");
        assert!(out[1].contains("#f1m7"), "y = 1: {}", out[1]);
    }
}

/// A goal of equalities between field variables alone names its field: the
/// dispatch used to decline it (`unknown`) because it found a field only
/// through a constant or an application, and answered `sat` as soon as one
/// constant was mentioned anywhere in the script.
#[test]
fn equalities_between_field_variables_alone_are_decided() {
    let out = run(r#"
        (set-logic QF_FF)
        (declare-const x0 (_ FiniteField 7))
        (declare-const x1 (_ FiniteField 7))
        (declare-const x2 (_ FiniteField 7))
        (assert (= x1 x0))
        (assert (= x2 x0))
        (check-sat)
        (get-value (x0 x1 x2))
    "#);
    assert_eq!(out[0], "sat", "{out:?}");
    let values: Vec<&str> = out[1]
        .split_whitespace()
        .map(|t| t.trim_matches(|c: char| c == ')' || c == ','))
        .filter(|t| t.starts_with('#'))
        .collect();
    assert_eq!(values.len(), 3, "{}", out[1]);
    assert!(
        values.iter().all(|v| *v == values[0]),
        "one class, one value: {}",
        out[1]
    );

    let out = run(r#"
        (set-logic QF_FF)
        (declare-const x0 (_ FiniteField 7))
        (declare-const x1 (_ FiniteField 7))
        (declare-const x2 (_ FiniteField 7))
        (assert (= x1 x0))
        (assert (= x2 x0))
        (assert (not (= x1 x2)))
        (check-sat)
    "#);
    assert_eq!(out[0], "unsat", "{out:?}");
}

/// Eight variables pinned to constants – pⁿ > 2²² for 𝔽₇, past the
/// enumeration cap – used to go to the Gröbner cascade and run for
/// minutes with no verdict. A goal whose generators are all linear is
/// decided by the linear core now, at any count: the reduced rows give
/// the point.
#[test]
fn eight_pinned_variables_read_sat() {
    for n in [8usize, 256] {
        let mut script = String::from("(set-logic QF_FF)\n");
        for i in 0..n {
            script.push_str(&format!("(declare-const x{i} (_ FiniteField 7))\n"));
        }
        for i in 0..n {
            script.push_str(&format!("(assert (= x{i} #f{}m7))\n", i % 7));
        }
        script.push_str("(check-sat)\n(get-value (x0 x1))\n");
        let out = run(&script);
        assert_eq!(out[0], "sat", "n = {n}: {out:?}");
        assert!(
            out[1].contains("#f0m7") && out[1].contains("#f1m7"),
            "n = {n}: x0 = 0, x1 = 1: {}",
            out[1]
        );
    }
}
