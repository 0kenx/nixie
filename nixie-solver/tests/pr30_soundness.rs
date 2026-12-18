//! Regression tests for the independently-reimplemented arith<->EUF
//! combination fixes (upstream PR #30 against cool-japan/oxiz): numeric
//! uninterpreted-function-argument purification, non-convex LIA integer
//! case-splitting, and bidirectional Nelson-Oppen equality/disequality
//! exchange.
//!
//! Lower-level, mechanism-specific tests live next to the code they
//! exercise:
//! * `nixie-solver/src/solver/int_case_split.rs` -- the interval-arithmetic
//!   helpers (`floor_div`/`ceil_div`/`bound_from_side`/...) in isolation.
//! * `nixie-theories/src/arithmetic/solver.rs` -- doctests/unit coverage for
//!   `entailed_equal_reason` / `entailed_disequal_reason`, if any.
//!
//! This file covers the fixes whose defining property is only visible
//! end-to-end: does the *whole solver*, driven exactly as an SMT-LIB2 client
//! would drive it, answer `sat`/`unsat` correctly, and does a satisfiable
//! model still resolve through `get-value`.

use nixie_solver::Context;

fn run(script: &str) -> Vec<String> {
    let mut ctx = Context::new();
    ctx.execute_script(script)
        .expect("script should parse and run")
}

// ========  ========
// 1. Numeric UF-argument purification: arithmetic entailing an equality to
//    a *constant* UF argument must reach EUF congruence.
// ========  ========

/// The PR's headline soundness repro: `f(y)` and `f(3)` are asserted
/// distinct, but arithmetic (via an unrelated chain `y = x + 1`, `x = 2`)
/// entails `y = 3`. Without purifying `f(3)`'s argument into a shared
/// variable, `3` is never an arithmetic interface term at all (it is folded
/// straight into the linear constraint), so the entailed equality has
/// nothing on the EUF side to attach to and the congruence `f(y) = f(3)` is
/// never discovered -- a false `sat`.
#[test]
fn test_pr30_purified_uf_arg_entailed_equality_false_sat() {
    let output = run(r#"
        (set-logic QF_UFLIA)
        (declare-fun f (Int) Int)
        (declare-const x Int)
        (declare-const y Int)
        (assert (= x 2))
        (assert (= y (+ x 1)))
        (assert (not (= (f y) (f 3))))
        (check-sat)
    "#);
    assert_eq!(
        output,
        vec!["unsat"],
        "arithmetic entails y = 3, so f(y) != f(3) must be refuted by congruence"
    );
}

/// Companion satisfiable control: flip the chain so `y` is entailed `4`, not
/// `3`. `f(y) != f(3)` is then perfectly consistent (an uninterpreted `f` can
/// map `4` and `3` to different results), so purification must not
/// over-constrain the formula into a spurious `unsat`.
#[test]
fn test_pr30_purified_uf_arg_stays_sat_when_not_entailed() {
    let output = run(r#"
        (set-logic QF_UFLIA)
        (declare-fun f (Int) Int)
        (declare-const x Int)
        (declare-const y Int)
        (assert (= x 2))
        (assert (= y (+ x 2)))
        (assert (not (= (f y) (f 3))))
        (check-sat)
    "#);
    assert_eq!(output, vec!["sat"]);
}

/// Order-independence: an unrelated quantifier over a *different* function
/// must not reintroduce the false-`sat` `test_pr30_purified_uf_arg_entailed_equality_false_sat`
/// closes just because it happens to be asserted first.
///
/// `purify_numeric_uf_args` used to gate itself on the solver-wide
/// `has_quantifiers` flag: true once *any* quantifier had been registered,
/// regardless of which function it applies to. That made the fix itself
/// order-dependent -- `g`'s quantifier here sets `has_quantifiers` before
/// `f`'s ground disequality is ever purified, even though `f` never occurs
/// under a binder, so the entailed `y = 3` had nothing on the EUF side to
/// attach to and the same spurious `sat` as the ungated bug returned. The
/// fix scopes the gate to `quantifier_uf_funcs` (the actual function
/// symbols used under a binder) instead, so a function that is never a
/// quantifier trigger gets purified in any assertion order.
#[test]
fn test_pr30_purification_is_sound_regardless_of_unrelated_quantifier_order() {
    let output = run(r#"
        (set-logic UFLIA)
        (declare-fun f (Int) Int)
        (declare-fun g (Int) Int)
        (declare-const x Int)
        (declare-const y Int)
        (assert (forall ((z Int)) (> (g z) 0)))
        (assert (= x 2))
        (assert (= y (+ x 1)))
        (assert (not (= (f y) (f 3))))
        (check-sat)
    "#);
    assert_eq!(
        output,
        vec!["unsat"],
        "an unrelated quantifier over g must not suppress f's purification"
    );
}

/// SAT-preservation for the purified shape itself: once purification
/// rewrites `f(3)` to `f(v)` (plus `v = 3`) at encode time, `self.assertions`
/// and any `(get-value ((f 3)))` query still name the *original* `f(3)`.
/// `build_model`'s alias pass must resolve it to the same value its purified
/// twin was assigned, or a genuinely satisfiable model would print `(f 3)`
/// back unevaluated instead of a concrete value.
#[test]
fn test_pr30_purification_preserves_get_value_on_original_application() {
    let output = run(r#"
        (set-logic QF_UFLIA)
        (declare-fun f (Int) Int)
        (assert (= (f 3) 5))
        (check-sat)
        (get-value ((f 3)))
    "#);
    assert_eq!(output[0], "sat");
    assert_eq!(
        output[1], "(((f 3) 5))",
        "get-value must resolve the purified application to its value, got: {}",
        output[1]
    );
}

// ========  ========
// 2. Non-convex LIA case-splitting: a UF argument pinned to a small finite
//    domain (not a single entailed value) needs an explicit case split.
// ========  ========

/// `x` is bounded to `{1, 2}` by direct level-0 facts (not a single entailed
/// value), and both `f(1)` and `f(2)` equal `a`. Equality sharing alone
/// cannot resolve this: neither `x = 1` nor `x = 2` is entailed on its own,
/// so there is no atom for the arith<->EUF combination to propagate and the
/// CDCL(T) core never sees a reason `f(x) != a` cannot hold. The explicit
/// case-split lemma `(or (= x 1) (= x 2))` is what gives the search
/// something to branch on and close the gap.
#[test]
fn test_pr30_noncovex_case_split_closes_false_sat() {
    let output = run(r#"
        (set-logic QF_UFLIA)
        (declare-fun f (Int) Int)
        (declare-const x Int)
        (declare-const a Int)
        (assert (<= 1 x))
        (assert (<= x 2))
        (assert (= (f 1) a))
        (assert (= (f 2) a))
        (assert (not (= (f x) a)))
        (check-sat)
    "#);
    assert_eq!(
        output,
        vec!["unsat"],
        "x in {{1,2}} and f(1)=f(2)=a together force f(x)=a for every possible x"
    );
}

/// Companion satisfiable control: drop `f(2) = a`, so `x = 2` no longer
/// forces `f(x) = a`. The case-split refinement must not manufacture a
/// spurious `unsat` out of a lemma that is merely a theorem, not a
/// strengthening.
#[test]
fn test_pr30_noncovex_case_split_stays_sat_when_consistent() {
    let output = run(r#"
        (set-logic QF_UFLIA)
        (declare-fun f (Int) Int)
        (declare-const x Int)
        (declare-const a Int)
        (assert (<= 1 x))
        (assert (<= x 2))
        (assert (= (f 1) a))
        (assert (not (= (f x) a)))
        (check-sat)
    "#);
    assert_eq!(output, vec!["sat"]);
}

// ========  ========
// 3. EUF -> arithmetic: a congruence-derived equality constraining
//    arithmetic. Already sound before this slice --
//    `TheoryManager::propagate_euf_equalities_to_arith` (pre-existing) --
//    kept here as an end-to-end regression pin.
// ========  ========

/// `p = q` is asserted directly, so EUF's congruence closure derives
/// `f(p) = f(q)` immediately. Arithmetic is never told this directly (no
/// atom compares `f(p)` to `f(q)`), so it takes the EUF -> arithmetic
/// direction of theory combination to propagate the congruence into the
/// tableau, where it contradicts `f(p) < 0 /\ f(q) > 0`.
#[test]
fn test_pr30_euf_congruence_forces_arith_conflict_already_sound() {
    let output = run(r#"
        (set-logic QF_UFLIA)
        (declare-fun f (Int) Int)
        (declare-const p Int)
        (declare-const q Int)
        (assert (= p q))
        (assert (< (f p) 0))
        (assert (> (f q) 0))
        (check-sat)
    "#);
    assert_eq!(
        output,
        vec!["unsat"],
        "p = q forces f(p) = f(q) by congruence, contradicting f(p) < 0 /\\ f(q) > 0"
    );
}

// ========  ========
// 4. Disequality exchange: an arithmetic-entailed equality between two
//    (bare, unpurified) UF-argument variables contradicts a directly
//    asserted EUF disequality between their images.
// ========  ========

/// `p` and `q` are each pinned to exactly `3` by a pair of one-sided bound
/// atoms (`3 <= p /\ p <= 3`, and likewise for `q`) -- deliberately never by
/// a direct `(= p q)`, `(= p 3)` or `(= q 3)` assertion. A `Le`/`Ge` atom
/// does not go through EUF's eager merge path at all (only `Eq`/`Diseq`
/// constraints do; see `TheoryManager::process_constraint`), so nothing ever
/// tells EUF that `p` and `q` denote the same value -- only the tableau
/// knows, and only because both pairs of bounds coincide. There is also no
/// `(not (= p q))` atom for the pre-existing pure-arithmetic disequality
/// trichotomy to act on, since `p` and `q` are never compared to each other
/// syntactically at all. Only the model-value care-graph probe
/// (`TheoryManager::care_graph_candidates`'s UF-argument bucket) notices `p`
/// and `q` are both UF arguments the tableau currently assigns the same
/// value, entails their equality, and merges them in EUF -- which is what
/// makes the directly-asserted `f(p) != f(q)` a real, detected conflict via
/// congruence instead of a spurious `sat`.
#[test]
fn test_pr30_arith_entailed_equality_violates_euf_disequality() {
    let output = run(r#"
        (set-logic QF_UFLIA)
        (declare-fun f (Int) Int)
        (declare-const p Int)
        (declare-const q Int)
        (assert (<= 3 p))
        (assert (<= p 3))
        (assert (<= 3 q))
        (assert (<= q 3))
        (assert (not (= (f p) (f q))))
        (check-sat)
    "#);
    assert_eq!(
        output,
        vec!["unsat"],
        "p and q are both entailed 3 by disjoint bound atoms, so f(p) != f(q) is refuted"
    );
}

/// Companion satisfiable control: widen `q`'s bounds so it is no longer
/// pinned to exactly `3` (merely bounded). `p` and `q` are then not entailed
/// equal, so `f(p) != f(q)` is a perfectly consistent assignment (e.g.
/// `q = 5`).
#[test]
fn test_pr30_arith_entailed_equality_disequality_stays_sat_when_not_entailed() {
    let output = run(r#"
        (set-logic QF_UFLIA)
        (declare-fun f (Int) Int)
        (declare-const p Int)
        (declare-const q Int)
        (assert (<= 3 p))
        (assert (<= p 3))
        (assert (<= 0 q))
        (assert (<= q 10))
        (assert (not (= (f p) (f q))))
        (check-sat)
    "#);
    assert_eq!(output, vec!["sat"]);
}

// ========  ========
// 5. SAT-preservation on a broader mixed QF_UFLIA instance: the combination
//    machinery above must not turn a genuinely satisfiable, UF-heavy
//    instance into a spurious `unsat`, and `get-value` must still report a
//    consistent, verifiable model.
// ========  ========

#[test]
fn test_pr30_mixed_uflia_sat_preserved_with_consistent_model() {
    let output = run(r#"
        (set-logic QF_UFLIA)
        (declare-fun f (Int) Int)
        (declare-fun g (Int) Int)
        (declare-const a Int)
        (declare-const b Int)
        (declare-const c Int)
        (assert (= a (+ b 1)))
        (assert (= b 5))
        (assert (not (= c 6)))
        (assert (= (f a) (g b)))
        (assert (> (f c) 0))
        (check-sat)
        (get-value (a b c))
    "#);
    assert_eq!(output[0], "sat");
    // `a = b + 1 = 6` is entailed regardless of `c`, so the model must
    // report it exactly; `b = 5` is a direct fact; `c` need only differ
    // from `6`.
    let values = &output[1];
    assert!(
        values.contains("(a 6)") && values.contains("(b 5)"),
        "model must honour the entailed values of a and b: {values}"
    );
    assert!(
        !values.contains("(c 6)"),
        "model must respect (not (= c 6)): {values}"
    );
}

/// A satisfiable instance whose non-convex shape (a UF argument bounded to a
/// wider-than-case-split range) must not be perturbed by the case-split
/// refinement: the range exceeds what a single round can (or needs to)
/// enumerate, and the formula is satisfiable regardless of which value `x`
/// takes.
#[test]
fn test_pr30_wide_range_uf_argument_stays_sat() {
    let output = run(r#"
        (set-logic QF_UFLIA)
        (declare-fun f (Int) Int)
        (declare-const x Int)
        (assert (<= 0 x))
        (assert (<= x 1000))
        (assert (= (f x) 0))
        (check-sat)
    "#);
    assert_eq!(output, vec!["sat"]);
}

/// The other side of the per-function purification gate: when the ground
/// disequality is over the function that *is* a quantifier trigger, the
/// argument purification is deliberately skipped -- and that leaves a real
/// wrong-`sat`, not merely a re-ordered instantiation.
///
/// Here `f` occurs both under the binder and in the ground disequality. `f(3)`
/// is therefore left unpurified, `3` never becomes an arithmetic interface
/// term, the arithmetic-entailed `y = 3` has nothing on the EUF side to attach
/// to, and the congruence `f(y) = f(3)` is never derived. MBQI is only ever
/// asked about the `forall`, reports its fixpoint, and the solver used to
/// return `sat` for a formula whose *ground part alone* is unsatisfiable.
///
/// What closes it is the ROOT FIX (`encode::purify_numeric_uf_args`
/// per-function gate + `TheoryManager::nelson_oppen_combine` re-pin): the
/// constant numeric args of a quantified (un-purified) function are pinned
/// into arithmetic as interface terms fixed to their literal value – a
/// tautological row whose reason tag names no literal (empty
/// `DerivedReasons` explanation). The model-equal probe can then pair `3`
/// with the equal-valued shared `y`, `entailed_equal_reason` re-verifies
/// `y = 3` with two feasibility checks, EUF merges them, congruence fires on
/// `f(y) = f(3)`, and the asserted disequality refutes the candidate. The
/// verdict is now the full `unsat` (z3 agrees) – not the `unknown` the
/// removed exit-gate backstop used to produce: the gate masked this as an
/// honest downgrade while the search itself stayed broken.
#[test]
fn test_pr30_quantifier_trigger_function_ground_diseq_is_not_sat() {
    let output = run(r#"
        (set-logic UFLIA)
        (declare-fun f (Int) Int)
        (declare-const x Int)
        (declare-const y Int)
        (assert (forall ((z Int)) (>= (f z) 0)))
        (assert (= x 2))
        (assert (= y (+ x 1)))
        (assert (not (= (f y) (f 3))))
        (check-sat)
    "#);
    assert_eq!(
        output,
        vec!["unsat"],
        "the ground part is unsatisfiable (y = 3 forces f(y) = f(3)), so the \
         answer is `unsat` – derived at the root by pinning `3` into arithmetic \
         so congruence can fire (z3: unsat)"
    );
}

/// Control for the gate above: a quantified formula whose ground part *is*
/// satisfiable must still answer `sat`. Same shape as the previous test with
/// the chain entailing `y = 4`, so `f(y) != f(3)` is consistent and the model
/// the solver reports really is a function.
#[test]
fn test_pr30_quantifier_trigger_function_stays_sat_when_consistent() {
    let output = run(r#"
        (set-logic UFLIA)
        (declare-fun f (Int) Int)
        (declare-const x Int)
        (declare-const y Int)
        (assert (forall ((z Int)) (>= (f z) 0)))
        (assert (= x 2))
        (assert (= y (+ x 2)))
        (assert (not (= (f y) (f 3))))
        (check-sat)
    "#);
    assert_eq!(
        output,
        vec!["sat"],
        "the quantified model-verification gate must not downgrade a genuine sat"
    );
}

/// Root-fix regression: the pinned constant is NEGATIVE and reached through a
/// longer arithmetic chain (`y = 2x - 8 = -4`), so the pair (`y`, `-4`) must be
/// probed, entailed, merged, and refuted by congruence exactly as the positive
/// case.  `sat` here would mean the pin only works for non-negative constants.
#[test]
fn test_pr30_quantified_uf_negative_const_pin_closes_false_sat() {
    let output = run(r#"
        (set-logic UFLIA)
        (declare-fun g (Int) Int)
        (declare-const a Int)
        (declare-const b Int)
        (assert (forall ((w Int)) (< (g w) 100)))
        (assert (= a 2))
        (assert (= b (- (* 2 a) 8)))
        (assert (not (= (g b) (g (- 4)))))
        (check-sat)
    "#);
    assert_eq!(
        output,
        vec!["unsat"],
        "b = -4 forces g(b) = g(-4) by congruence; z3: unsat"
    );
}

/// Root-fix control: same shape with the chain entailing a DIFFERENT value
/// (`y = 4`, so `f(y)` and `f(3)` are congruence-independent) – must stay
/// `sat`; a pin that over-merged (pairing unequal values or skipping the
/// entailment re-verification) would flip this to `unsat`/`unknown`.
#[test]
fn test_pr30_quantified_uf_pin_stays_sat_when_values_differ() {
    let output = run(r#"
        (set-logic UFLIA)
        (declare-fun f (Int) Int)
        (declare-const x Int)
        (declare-const y Int)
        (assert (forall ((z Int)) (>= (f z) 0)))
        (assert (= x 3))
        (assert (= y (+ x 1)))
        (assert (not (= (f y) (f 3))))
        (check-sat)
    "#);
    assert_eq!(
        output,
        vec!["sat"],
        "y = 4 ≠ 3: f(4) ≠ f(3) is consistent; z3: sat"
    );
}

/// Root-fix regression: the pinned constant is a COMPOUND arithmetic term
/// (`(- 8 2)`, not constant-folded by the parser), closed-form evaluated to 6
/// by the linear extractor.  Shape-by-shape pinning (literals only) left this
/// exact input a false `sat`; the pin now fires for any variable-free linear
/// form.
#[test]
fn test_pr30_quantified_uf_compound_const_pin_closes_false_sat() {
    let output = run(r#"
        (set-logic UFLIA)
        (declare-fun g (Int) Int)
        (declare-const b Int)
        (assert (forall ((w Int)) (< (g w) 100)))
        (assert (= b (- 10 4)))
        (assert (not (= (g b) (g (- 8 2)))))
        (check-sat)
    "#);
    assert_eq!(
        output,
        vec!["unsat"],
        "b = 6 = (- 8 2) forces g(b) = g(6) by congruence; z3: unsat"
    );
}

/// Root-fix regression: `div`/`mod` constants as quantified-UF arguments.
/// The linear extractor keeps them opaque, so the literal/compound pin did
/// not cover them and `(f (div 6 2))` was left unpaired with the equal-valued
/// `y = 3` – a false `sat` (z3: unsat).  Closed-form Euclidean evaluation
/// per SMT-LIB (`arith_axioms` semantics; Rust `div_euclid`/`rem_euclid`).
#[test]
fn test_pr30_quantified_uf_div_mod_const_pins_close_false_sat() {
    let div_case = run(r#"
        (set-logic UFLIA)
        (declare-fun f (Int) Int)
        (declare-const y Int)
        (assert (forall ((z Int)) (>= (f z) 0)))
        (assert (= y 3))
        (assert (not (= (f y) (f (div 6 2)))))
        (check-sat)
    "#);
    assert_eq!(
        div_case,
        vec!["unsat"],
        "y = 3 = (div 6 2): congruence refutes; z3: unsat"
    );

    let mod_case = run(r#"
        (set-logic UFLIA)
        (declare-fun f (Int) Int)
        (declare-const y Int)
        (assert (forall ((z Int)) (>= (f z) 0)))
        (assert (= y 3))
        (assert (not (= (f y) (f (mod 11 4)))))
        (check-sat)
    "#);
    assert_eq!(
        mod_case,
        vec!["unsat"],
        "y = 3 = (mod 11 4): congruence refutes; z3: unsat"
    );

    // Euclidean semantics for NEGATIVE operands: (div -7 2) = -4 (remainder
    // nonneg), not C-style -3.  A pin using truncated division would leave
    // this `sat`.
    let euclid_case = run(r#"
        (set-logic UFLIA)
        (declare-fun g (Int) Int)
        (declare-const y Int)
        (assert (forall ((z Int)) (> (g z) 0)))
        (assert (= y (- 0 4)))
        (assert (not (= (g y) (g (div (- 0 7) 2)))))
        (check-sat)
    "#);
    assert_eq!(
        euclid_case,
        vec!["unsat"],
        "y = -4 = (div -7 2) Euclidean; z3: unsat"
    );

    // Real division: exact rational value, same pairing.
    let real_case = run(r#"
        (set-logic UFLRA)
        (declare-fun f (Real) Real)
        (declare-const y Real)
        (assert (forall ((z Real)) (>= (f z) 0.0)))
        (assert (= y 2.5))
        (assert (not (= (f y) (f (/ 5.0 2.0)))))
        (check-sat)
    "#);
    assert_eq!(real_case, vec!["unsat"], "y = 2.5 = (/ 5.0 2.0); z3: unsat");
}

/// Zero-divisor control: `(div 1 0)` is UNINTERPRETED per SMT-LIB – any value
/// is admissible, so pairing it with an equal-valued term would FABRICATE a
/// semantics the logic does not define.  The pin must skip it and the verdict
/// stay `sat` (z3: sat).
#[test]
// Correctness-only baseline: withhold the unverified model. The former
// Sat contract and exact input are retained in bench/migration034/candidates.
fn test_pr30_quantified_uf_zero_divisor_pin_withholds_unverified_model() {
    let output = run(r#"
        (set-logic UFLIA)
        (declare-fun f (Int) Int)
        (declare-const y Int)
        (assert (forall ((z Int)) (>= (f z) 0)))
        (assert (= y 1))
        (assert (not (= (f y) (f (div 1 0)))))
        (check-sat)
    "#);
    assert_eq!(
        output,
        vec!["unknown"],
        "(div 1 0) uninterpreted: may differ from 1; z3: sat"
    );
}

/// MBQI relevant-term pool regression (ABV residual of the registry study):
/// a quantifier whose auto-trigger `(select a i)` contains no ground term of
/// the bound variable's sort left that sort's candidate pool EMPTY – ground
/// terms were collected only from patterns, defaults had no BitVec arm, and
/// injected extras replaced the strategies instead of merging – so MBQI found
/// no counterexample in any round and a refutable goal answered `unknown`
/// (z3: `unsat`).  The fix: ground sub-terms of every quantifier-free
/// assertion enter the pool; BitVec gets default candidates (exhaustive for
/// width ≤ 3, structural set above); extras MERGE into the computed lists.
#[test]
fn test_abv_quantified_select_bv_index_finds_counterexample() {
    let auto_trigger = run(r#"
        (set-logic ABV)
        (declare-const a (Array (_ BitVec 4) (_ BitVec 4)))
        (assert (forall ((i (_ BitVec 4))) (= (select a i) i)))
        (assert (not (= (select a #xb) #xb)))
        (check-sat)
    "#);
    assert_eq!(
        auto_trigger,
        vec!["unsat"],
        "the ground #xb must be a candidate; z3: unsat"
    );

    let explicit_pattern = run(r#"
        (set-logic ABV)
        (declare-const a (Array (_ BitVec 4) (_ BitVec 4)))
        (assert (forall ((i (_ BitVec 4))) (! (= (select a i) i) :pattern ((select a i)))))
        (assert (not (= (select a #xb) #xb)))
        (check-sat)
    "#);
    assert_eq!(explicit_pattern, vec!["unsat"], "z3: unsat");
}

/// Control for the pool change: a SATISFIABLE BV-quantified problem whose
/// richer candidate pool must not over-instantiate into a spurious conflict
/// (tautological body → Satisfied fast path; ground part decides).
/// (A const-array sat-control – `forall i. select a i = #x0` – answers
/// `unknown` on BOTH sides of the change: satisfiable quantified-array
/// goals are not yet certifiable, a separate recorded incompleteness.)
#[test]
fn test_abv_quantified_select_bv_stays_sat_when_consistent() {
    let output = run(r#"
        (set-logic ABV)
        (declare-const a (Array (_ BitVec 4) (_ BitVec 4)))
        (assert (forall ((i (_ BitVec 4))) (= (select a i) (select a i))))
        (assert (not (= (select a #xb) #x1)))
        (check-sat)
    "#);
    assert_eq!(
        output,
        vec!["sat"],
        "any a with select(a,#xb) != #x1; z3: sat"
    );
}

/// Sat-certification residual of the MBQI pool study, closed: a satisfiable
/// quantified-array goal over a FINITE BV index domain now certifies `sat`
/// (was `unknown`; z3: `sat`).  The completed model carried no select keys,
/// so the EU relevant-term set was empty – but a BV-sorted bound variable
/// ranges over exactly `2^width` values, so `bounded_domains` enumerates the
/// whole domain exhaustively: unconditionally sound, no model-extension
/// argument needed (the same exhaustive-box argument as the Int path).
#[test]
fn test_bv_index_quantified_array_certifies_sat() {
    let output = run(r#"
        (set-logic ABV)
        (declare-const a (Array (_ BitVec 4) (_ BitVec 4)))
        (assert (forall ((i (_ BitVec 4))) (= (select a i) #x0)))
        (assert (not (= (select a #xb) #x1)))
        (check-sat)
    "#);
    assert_eq!(output, vec!["sat"], "a = const 0; z3: sat");
}

/// Exhaustive BV enumeration is complete in BOTH directions: the whole
/// domain is instantiated, so a falsified instance refutes (`unsat`) and a
/// satisfied domain certifies (`sat`) – with no body-shape restriction
/// (these bodies are pure BV comparisons, not essentially-uninterpreted).
#[test]
fn test_bv_exhaustive_domain_certifies_both_directions() {
    let unsat_case = run(r#"
        (set-logic BV)
        (assert (forall ((i (_ BitVec 2))) (bvult i (_ bv2 2))))
        (check-sat)
    "#);
    assert_eq!(unsat_case, vec!["unsat"], "i = 2 or 3 falsifies; z3: unsat");

    let sat_case = run(r#"
        (set-logic BV)
        (assert (forall ((i (_ BitVec 2))) (bvule i (_ bv3 2))))
        (check-sat)
    "#);
    assert_eq!(sat_case, vec!["sat"], "every BV2 value is <= 3; z3: sat");
}

// ========  ========
// The function-collision gate and its repair (issue #71's investigation).
// ========  ========

/// A candidate that is not a function is never published: two applications
/// the model gives equal arguments must have equal results.  Where the
/// arithmetic entailed the equality of the arguments directly, the
/// combination merges them during the search and the contradiction is found
/// without a repair.
#[test]
fn function_collision_through_a_chain_entailed_argument_is_refuted() {
    let output = run(r#"
        (set-logic UFLIA)
        (declare-fun f (Int) Int)
        (declare-const a Int)
        (declare-const b Int)
        (assert (= a 4))
        (assert (= b (+ a 0)))
        (assert (= (f b) 1))
        (assert (= (f 4) 2))
        (check-sat)
        (get-info :reason-unknown)
    "#);
    assert_eq!(
        output,
        vec!["unsat", "(:reason-unknown \"not applicable\")"]
    );
}

/// The satisfiable side: `a` moves away from the colliding point, and the
/// model that is printed is a function at every point it names.  Whichever
/// side of the point the search takes is its own: the first repair reached
/// this through the collision lemmas and printed `a = 3`, the
/// congruence-gap repair reaches it first now and prints `a = -1`.
#[test]
fn function_collision_moves_the_argument_and_keeps_the_model_a_function() {
    let output = run(r#"
        (set-logic UFLIA)
        (declare-fun f (Int) Int)
        (declare-const a Int)
        (assert (= (f a) 1))
        (assert (= (f 0) 2))
        (check-sat)
        (get-value (a (f a) (f 0)))
    "#);
    assert_eq!(output[0], "sat");
    let values = &output[1];
    assert!(
        values.starts_with("((a ") && !values.starts_with("((a 0)"),
        "`a` must leave the colliding point: {values}"
    );
    assert!(
        values.contains("((f a) 1)") && values.contains("((f 0) 2)"),
        "the model must be a function at both points it names: {values}"
    );
}
