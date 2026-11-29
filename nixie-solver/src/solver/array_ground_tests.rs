//! Script-level regressions of the array ground check: the shapes that only
//! `nixie_theories::array::ground_check` closes, driven through the context.

// ======== Cross-theory soundness regressions ========
//
// `check_cross_theory_conflict` is the only component in the solver that closes
// the EUF↔bit-vector gap for two array reads at congruent indices: congruence
// merges `select(a, x)` with `select(a, #x05)` once `x = #x05`, but the
// bit-vector solver receives the two reads as independent fresh variables and no
// Nelson–Oppen bridge carries the equality across.  Nor does any honesty gate
// cover the shape – `array_atoms_need_theory` needs a positive `store = store`
// equality, `arith_atoms_need_theory` skips non-Int atoms, and the
// model-verification gate's `EvalVal` has no bit-vector variant.
//
// So every operator that `evaluate_bv_expr` could not fold made this formula
// come back `sat`, and each of the five below did until the evaluator delegated
// to `bv_fold` and gained an arm for it.  These are soundness regressions, not
// precision ones.

/// Run a script and return the last `sat`/`unsat`/`unknown` it printed.
fn script_result(script: &str) -> crate::SolverResult {
    let mut context = crate::Context::new();
    let outputs = context.execute_script(script).unwrap_or_default();
    for token in outputs.iter().rev() {
        match token.trim() {
            "sat" => return crate::SolverResult::Sat,
            "unsat" => return crate::SolverResult::Unsat,
            "unknown" => return crate::SolverResult::Unknown,
            _ => {}
        }
    }
    crate::SolverResult::Unknown
}

/// `x = 5` forces the two reads to be the same array element, so a value
/// expression that folds to anything other than `#x10` is a contradiction.
///
/// Each operator below sits in the value position.  With `bvadd` this was always
/// refuted; with the other four it was reported `sat` – verified by disabling
/// just those arms and re-running, which turns every row after the first back
/// into `Sat`.
#[test]
fn cross_theory_conflict_is_refuted_for_every_value_operator() {
    let head = concat!(
        "(set-logic QF_ABV)\n",
        "(declare-const x (_ BitVec 8))\n",
        "(declare-const a (Array (_ BitVec 8) (_ BitVec 8)))\n",
    );
    let tail = "(assert (= x #x05))\n(assert (= (select a #x05) #x10))\n(check-sat)\n";
    // Each value expression folds, under `x = 5`, to something that is not 16.
    let values = [
        "(bvadd x #x01)",
        "(bvashr x #x01)",
        "(bvsdiv x #x02)",
        "(bvsrem x #x02)",
        "(concat (_ bv0 4) ((_ extract 3 0) x))",
        "(ite (= x #x05) #x06 #x07)",
        "(ite (bvult x #x0a) #x06 #x07)",
        "(bvnot (bvshl x #x01))",
    ];
    for value in values {
        let script = format!("{head}(assert (= (select a x) {value}))\n{tail}");
        assert_eq!(
            script_result(&script),
            crate::SolverResult::Unsat,
            "value expression {value} must be refuted"
        );
    }
}

/// The same shape with a value that genuinely *is* `#x10` stays satisfiable, so
/// the check above is not simply answering `unsat` for everything.
#[test]
fn a_consistent_cross_theory_read_stays_satisfiable() {
    let script = concat!(
        "(set-logic QF_ABV)\n",
        "(declare-const x (_ BitVec 8))\n",
        "(declare-const a (Array (_ BitVec 8) (_ BitVec 8)))\n",
        "(assert (= (select a x) (bvadd x #x0b)))\n",
        "(assert (= x #x05))\n",
        "(assert (= (select a #x05) #x10))\n",
        "(check-sat)\n",
    );
    assert_eq!(script_result(script), crate::SolverResult::Sat);
}

/// The cyclic-alias input that once hung `check` forever, through the public
/// `Context` API this time (the unit-level twin lives in `eval_int`'s tests).
///
/// `(= b (store a 0 (select b 0)))` makes the alias map rewrite
/// `(select b 0)` to itself; the recursive evaluator followed that rewrite
/// without end, so `(check-sat)` never returned – on two well-sorted
/// assertions.  The iterative evaluator carries the set of reads already
/// rewritten along the chain and declines the repeat.
///
/// The worker is joined through a channel with a deadline because the failure
/// mode under guard is precisely "never returns" – a plain `join` would hang
/// the whole suite with it.  The formula is satisfiable (`b = a` is a model),
/// so a sound answer is `sat` or `unknown`; `unsat` would be a soundness
/// regression, and a timeout is the original bug back again.
#[test]
fn a_cyclic_alias_returns_through_the_public_api() {
    let script = concat!(
        "(set-logic QF_ALIA)\n",
        "(declare-const a (Array Int Int))\n",
        "(declare-const b (Array Int Int))\n",
        "(assert (= b (store a 0 (select b 0))))\n",
        "(check-sat)\n",
    );

    let (sender, receiver) = std::sync::mpsc::channel();
    std::thread::Builder::new()
        .name("cyclic-alias-check".into())
        .spawn(move || {
            let _ = sender.send(script_result(script));
        })
        .expect("spawn worker thread");

    let result = receiver
        .recv_timeout(nixie_time::Duration::from_secs(30))
        .expect("check-sat on a cyclic array alias must return, not hang");
    assert_ne!(
        result,
        crate::SolverResult::Unsat,
        "the cyclic alias is satisfiable (b = a)"
    );
}

// ========  ========
// Array-axiom instantiation policy regressions (the QF_AUFLIA parity work).
//
// The lazy refinement loop used to mint an extensionality witness for every
// (base, store-of-it) pair of every chain link and re-fire congruence off
// lemma-borne `Eq` atoms, so deep `swap` / `storecomm` chains saturated the
// simplex with thousands of witness-driven rows and timed out.  The fix
// gates witnesses on *separation* (Z3's `new_diseq_eh` analogue) and carries
// the alias-chain bridging as level-0 upward read-over-write facts instead.
// Every test below is a shape that was wrong (false `sat`, `unknown`, or a
// timeout) under some intermediate policy during that rework; z3's verdict
// is noted for each.
// ========  ========

/// Two aliased store chains over a common base with distinct indices, values
/// that let the chains differ, and the pre-skolemized extensionality
/// disequality `select(A, sk A B) != select(B, sk A B)`.  `sat` (z3: sat).
/// The `swap_invalid_*_sf_*` family: unconditional witnesses used to unfold
/// both chains per link per round until timeout.
#[test]
fn swap_sf_two_skolem_chains_is_sat() {
    let script = concat!(
        "(set-logic QF_AUFLIA)\n",
        "(declare-fun a1 () (Array Int Int))\n",
        "(declare-fun i1 () Int) (declare-fun i2 () Int) (declare-fun i3 () Int)\n",
        "(declare-fun e1 () Int) (declare-fun e2 () Int) (declare-fun e3 () Int)\n",
        "(declare-fun f1 () Int) (declare-fun f2 () Int)\n",
        "(declare-fun a2 () (Array Int Int)) (declare-fun a3 () (Array Int Int))\n",
        "(declare-fun a4 () (Array Int Int))\n",
        "(declare-fun b2 () (Array Int Int)) (declare-fun b3 () (Array Int Int))\n",
        "(declare-fun b4 () (Array Int Int))\n",
        "(declare-fun sk ((Array Int Int) (Array Int Int)) Int)\n",
        "(assert (not (= i1 i2))) (assert (not (= i1 i3))) (assert (not (= i2 i3)))\n",
        "(assert (= a2 (store a1 i1 e1)))\n",
        "(assert (= a3 (store a2 i2 e2)))\n",
        "(assert (= a4 (store a3 i3 e3)))\n",
        "(assert (= b2 (store a1 i2 f1)))\n",
        "(assert (= b3 (store b2 i3 f2)))\n",
        "(assert (= b4 (store b3 i1 e1)))\n",
        "(assert (not (= (select a4 (sk a4 b4)) (select b4 (sk a4 b4)))))\n",
        "(check-sat)\n",
    );
    assert_eq!(script_result(script), crate::SolverResult::Sat);
}

/// Depth-8 aliased chains whose write sets differ at every index, distinct
/// indices, sk-disequality on the chain heads.  `sat` (z3: sat).  The
/// `storecomm_invalid_*_sf_*` shape: the refinement loop used to grow the
// select closure one level per round and time out on the depth-60 instances.
#[test]
fn storecomm_sf_deep_chains_is_sat() {
    let mut script = String::from("(set-logic QF_AUFLIA)\n(declare-fun a1 () (Array Int Int))\n");
    const N: usize = 8;
    for k in 1..=N {
        script.push_str(&format!(
            "(declare-fun i{k} () Int)\n(declare-fun e{k} () Int)\n"
        ));
    }
    script.push_str("(declare-fun sk ((Array Int Int) (Array Int Int)) Int)\n");
    for a in 1..=N {
        for b in (a + 1)..=N {
            script.push_str(&format!("(assert (not (= i{a} i{b})))\n"));
        }
    }
    let mut prev = "a1".to_string();
    for k in 1..=N {
        script.push_str(&format!("(declare-fun A{k} () (Array Int Int))\n"));
        script.push_str(&format!("(assert (= A{k} (store {prev} i{k} e{k})))\n"));
        prev = format!("A{k}");
    }
    let head_a = prev.clone();
    let mut prev = "a1".to_string();
    for k in 1..=N {
        let reverse = N + 1 - k;
        script.push_str(&format!("(declare-fun B{k} () (Array Int Int))\n"));
        script.push_str(&format!(
            "(assert (= B{k} (store {prev} i{k} e{reverse})))\n"
        ));
        prev = format!("B{k}");
    }
    let head_b = prev;
    script.push_str(&format!(
        "(assert (not (= (select {head_a} (sk {head_a} {head_b})) (select {head_b} (sk {head_a} {head_b})))))\n(check-sat)\n"
    ));
    assert_eq!(script_result(&script), crate::SolverResult::Sat);
}

/// The `storeinv` swap-invariant shape: two ALIASED chains that the input
/// equates (`a_5 = a_7`) while a skolem-witnessed read disequality forces the
/// bases apart.  `unsat` (z3: unsat).  Naive witness-only gating reported a
/// false `sat` here: the refutation needs the upward read-over-write facts
/// (`select(store(a1,i1,e_0), sk)` bridging the base reads through the
/// asserted alias) plus EUF congruence on the asserted chain equality, not an
/// extensionality witness.
#[test]
fn storeinv_sf_two_level_invariant_is_unsat() {
    let script = concat!(
        "(set-logic QF_AUFLIA)\n",
        "(declare-fun a1 () (Array Int Int))\n",
        "(declare-fun a2 () (Array Int Int))\n",
        "(declare-fun i1 () Int)\n(declare-fun i2 () Int)\n",
        "(declare-fun a_1 () (Array Int Int))\n(declare-fun a_3 () (Array Int Int))\n",
        "(declare-fun a_5 () (Array Int Int))\n(declare-fun a_7 () (Array Int Int))\n",
        "(declare-fun e_0 () Int)\n(declare-fun e_2 () Int)\n",
        "(declare-fun e_4 () Int)\n(declare-fun e_6 () Int)\n",
        "(declare-fun e_9 () Int)\n(declare-fun e_10 () Int)\n(declare-fun i_8 () Int)\n",
        "(declare-fun sk ((Array Int Int) (Array Int Int)) Int)\n",
        "(assert (= a_1 (store a1 i1 e_0)))\n",
        "(assert (= a_3 (store a2 i1 e_2)))\n",
        "(assert (= a_5 (store a_1 i2 e_4)))\n",
        "(assert (= a_7 (store a_3 i2 e_6)))\n",
        "(assert (= e_0 (select a2 i1)))\n",
        "(assert (= e_2 (select a1 i1)))\n",
        "(assert (= e_4 (select a_3 i2)))\n",
        "(assert (= e_6 (select a_1 i2)))\n",
        "(assert (= e_9 (select a1 i_8)))\n",
        "(assert (= e_10 (select a2 i_8)))\n",
        "(assert (= i_8 (sk a1 a2)))\n",
        "(assert (= a_5 a_7))\n",
        "(assert (not (= e_9 e_10)))\n",
        "(check-sat)\n",
    );
    assert_eq!(script_result(script), crate::SolverResult::Unsat);
}

/// The non-flattened `storeinv` shape: INLINE (unaliased) store chains
/// equated by the input, sk-disequality on the bases.  `unsat` (z3: unsat).
/// The upward pass must fire through stores with no alias variable at all –
/// this and the sat-side variant below were honest `unknown`s before the
/// generalised upward closure and the saturation-aware Context gate.
#[test]
fn storeinv_nf_inline_chains_is_unsat() {
    let script = concat!(
        "(set-logic QF_AUFLIA)\n",
        "(declare-fun a1 () (Array Int Int))\n",
        "(declare-fun a2 () (Array Int Int))\n",
        "(declare-fun i1 () Int)\n",
        "(declare-fun sk ((Array Int Int) (Array Int Int)) Int)\n",
        "(assert (= (store a1 i1 (select a2 i1)) (store a2 i1 (select a1 i1))))\n",
        "(assert (let ((?v_0 (sk a1 a2)))\n",
        "  (not (= (select a1 ?v_0) (select a2 ?v_0)))))\n",
        "(check-sat)\n",
    );
    assert_eq!(script_result(script), crate::SolverResult::Unsat);
}

/// The satisfiable non-flattened `storeinv` variant (the invariant CAN hold
/// while the bases differ outside both write sets).  `sat` (z3: sat).  The
/// Context-level array honesty gate used to downgrade this to `unknown`
/// even after the refinement loop certified the model; it must now trust a
/// fixpoint (`array_axioms_saturated`).
#[test]
fn storeinv_nf_inline_chains_sat_side_stays_sat() {
    let script = concat!(
        "(set-logic QF_AUFLIA)\n",
        "(declare-fun a1 () (Array Int Int))\n",
        "(declare-fun a2 () (Array Int Int))\n",
        "(declare-fun i1 () Int)\n(declare-fun i2 () Int)\n",
        "(declare-fun sk ((Array Int Int) (Array Int Int)) Int)\n",
        "(assert (let ((?v_0 (store a2 i1 (select a1 i1)))\n",
        "              (?v_1 (store a1 i1 (select a2 i1))))\n",
        "  (= (store ?v_1 i1 (select ?v_0 i2))\n",
        "     (store ?v_0 i2 (select ?v_1 i2)))))\n",
        "(assert (let ((?v_0 (sk a1 a2)))\n",
        "  (not (= (select a1 ?v_0) (select a2 ?v_0)))))\n",
        "(check-sat)\n",
    );
    assert_eq!(script_result(script), crate::SolverResult::Sat);
}

/// Stump-Barrett-Dill-Levitt `array_incompleteness1`: two stores equated to
/// one variable, `f(x) != f(y)` and `g(a) != g(b)`.  `unsat` (z3: unsat).
/// The refutation needs an extensionality witness for `(a, b)` – a pair with
/// NO equality atom in the input.  Demand for it arrives through the
/// interface-equality machinery (both arrays are `g` arguments, so their
/// equality atom gets encoded and decided false by the congruence conflict),
/// which is exactly Z3's `mk_interface_eqs` + `new_diseq_eh` flow.
#[test]
fn array_incompleteness1_needs_interface_witness() {
    let script = concat!(
        "(set-logic QF_AUFLIA)\n",
        "(declare-fun a () (Array Int Int))\n",
        "(declare-fun b () (Array Int Int))\n",
        "(declare-fun v () Int)\n(declare-fun w () Int)\n",
        "(declare-fun x () Int)\n(declare-fun y () Int)\n",
        "(declare-fun g ((Array Int Int)) Int)\n",
        "(declare-fun f (Int) Int)\n",
        "(assert (and (= (store a x v) b)\n",
        "             (= (store a y w) b)\n",
        "             (not (= (f x) (f y)))\n",
        "             (not (= (g a) (g b)))))\n",
        "(check-sat)\n",
    );
    assert_eq!(script_result(script), crate::SolverResult::Unsat);
}

/// A conditional (ite-embedded) equality between a store and a variable,
/// with `select(a, j)` and `select(b, j)` pinned to different values on the
/// branch that makes the equality hold – the `cvc/read8` shape.  `unsat`
/// (z3: unsat).  Guards the input-atom gating of write-index congruence: no
/// input atom reads `select(store(a,i,v), j)`, so only the congruence clause
/// `(= b (store a i v)) => (= (select b j) (select (store a i v) j))`
/// materialises that read, whose read-over-write (with `i != j`) forces
/// `select(b, j) = select(a, j)` against the two pins.  Firing congruence
/// off lemma-borne copies instead flooded the loop; not firing it at all
/// loses this refutation.
#[test]
fn conditional_store_equality_read_congruence_is_unsat() {
    let script = concat!(
        "(set-logic QF_AUFLIA)\n",
        "(declare-fun a () (Array Int Int))\n",
        "(declare-fun b () (Array Int Int))\n",
        "(declare-fun i () Int)\n(declare-fun j () Int)\n",
        "(declare-fun v () Int)\n",
        "(declare-fun c () Bool)\n",
        "(assert (not (= i j)))\n",
        "(assert (ite c (= b (store a i v)) (= b a)))\n",
        "(assert (= (select b j) 5))\n",
        "(assert (= (select a j) 7))\n",
        "(assert c)\n",
        "(check-sat)\n",
    );
    assert_eq!(script_result(script), crate::SolverResult::Unsat);
}

// ========  ========
// Model-based instantiation of synthetic reads (the `memory`-alias cascade
// fix; see agent/memory/studies/2026-09-07-memory-alias-arrangement-gap.md).
// ========  ========

/// Two 12-deep store chains over all-distinct symbolic indices with one
/// planted alias and distinct anchor values – the `memory-alias` shape in
/// miniature.  Before the fix, the refinement loop minted extensionality
/// witnesses for ~12 adjacent chain-link pairs per chain, each spawning
/// synthetic reads whose full flat read-over-write batch re-asserted per
/// round: ~60 refinement rounds of re-solving (20 s at the 50-deep large
/// size, where z3 takes 25 ms).  With synthetic reads routed through the
/// model filter, the entailed-only separation cause, and the miss-guarded
/// else, the loop converges in a handful of rounds.
#[test]
fn memory_alias_shape_converges() {
    let n = 12u32;
    let mut script = String::from("(set-logic QF_AUFLIA)\n");
    for i in 0..n {
        script.push_str(&format!("(declare-fun idx{i} () Int)\n"));
    }
    script.push_str("(declare-fun v9 () Int)\n(declare-fun v16 () Int)\n");
    script.push_str("(assert (distinct");
    for i in 0..n {
        if i != 16 % n {
            script.push_str(&format!(" idx{i}"));
        }
    }
    script.push_str("))\n");
    script.push_str("(assert (= idx9 idx4))\n"); // the planted alias (4 ≡ 16 mod 12)
    script.push_str("(assert (= v9 7))\n(assert (= v16 9))\n");
    script.push_str("(declare-fun b () (Array Int Int))\n");
    let mut a1 = "b".to_string();
    let mut a2 = "b".to_string();
    for i in 0..n {
        let v1 = if i == 9 {
            "v9"
        } else if i == 4 {
            "v16"
        } else {
            "100"
        };
        let v2 = if i == 9 {
            "v16"
        } else if i == 4 {
            "v9"
        } else {
            "100"
        };
        a1 = format!("(store {a1} idx{i} {v1})");
        a2 = format!("(store {a2} idx{i} {v2})");
    }
    script.push_str(&format!(
        "(declare-fun a1 () (Array Int Int))\n(assert (= a1 {a1}))\n"
    ));
    script.push_str(&format!(
        "(declare-fun a2 () (Array Int Int))\n(assert (= a2 {a2}))\n"
    ));
    script.push_str("(assert (distinct (select a1 idx9) (select a2 idx9)))\n(check-sat)\n");
    assert_eq!(script_result(&script), crate::SolverResult::Sat);

    // The same shape with EQUAL anchor values: both chains agree at the
    // aliased cell and everywhere else, so the read disequality is
    // refuted.
    let unsat = script
        .replace("(assert (= v9 7))", "(assert (= v9 5))")
        .replace("(assert (= v16 9))", "(assert (= v16 5))");
    assert_eq!(script_result(&unsat), crate::SolverResult::Unsat);
}

/// The synthetic-read model filter must not lose completeness when the
/// model's witness index actually LANDS on a write: the violated
/// per-level implication is asserted the round the model needs it.
#[test]
fn witness_read_landing_on_a_write_is_decided() {
    // `a != b` forced through a UF application (congruence); both are
    // chains over a common base, so the pair needs a differing read.  The
    // witness index `k` is synthetic – its read-over-write content is
    // model-filtered, and the model that puts `k` on the differing write
    // must be found (sat side), while the equal-writes variant must be
    // refuted (unsat side).
    // (a) differing write at 2, k pinned there, a and b read apart at 1:
    // the extensionality witness for the congruence-forced `a != b` finds
    // the differing read through the model-filtered instances.
    let sat_shape = concat!(
        "(set-logic QF_AUFLIA)\n",
        "(declare-fun a () (Array Int Int))\n",
        "(declare-fun b () (Array Int Int))\n",
        "(declare-fun g ((Array Int Int)) Int)\n",
        "(assert (= b (store (store a 1 10) 2 20)))\n",
        "(assert (not (= (g a) (g b))))\n",
        "(assert (= (select a 2) 5))\n",
        "(check-sat)\n",
    );
    assert_eq!(script_result(sat_shape), crate::SolverResult::Sat);

    // (b) both chains agree everywhere they are constrained (base read
    // equal, differing writes never exercised): `a != b` cannot be
    // witnessed and the conjunction is refuted.
    let unsat_shape = concat!(
        "(set-logic QF_AUFLIA)\n",
        "(declare-fun a () (Array Int Int))\n",
        "(declare-fun b () (Array Int Int))\n",
        "(declare-fun g ((Array Int Int)) Int)\n",
        "(assert (= b (store a 1 10)))\n",
        "(assert (not (= (g a) (g b))))\n",
        "(assert (= (select a 1) 10))\n",
        "(check-sat)\n",
    );
    assert_eq!(script_result(unsat_shape), crate::SolverResult::Unsat);
}
