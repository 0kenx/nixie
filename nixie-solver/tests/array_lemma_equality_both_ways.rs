//! An array equality a lemma introduces is stated both ways (issues #31, #191).
//!
//! The finite-disjunction extensionality clause and the adjacent-swap clause
//! each compare two store chains with one flat clause whose first literal is
//! `(= a b)`.  Forward alone leaves that literal free once a differ-condition
//! is settled, and the core may decide it TRUE: a true array equality is a
//! congruence merge, and the lazy theory has no read to refute it with.  In the
//! `swap` cell `swap_invalid_t3_pp_sf_ai_00003_007` two lemma-borne stores
//! over one base – `store(base, i1, e)` and `store(base, i2, e)` with
//! `e = base[i2]` and `e ≠ base[i1]` – merged in the candidate although they
//! differ at `i1`; the model rendered from the merged class falsified the
//! assertion naming one of them, the honesty net took the `sat` back, and the
//! cell answered `unknown` where it had answered `sat`.  The same merge churned
//! the Automizer cell `avg20_true-unreach-call.i_3` through 73 refinement
//! rounds into a nonlinear budget.
//!
//! Each clause now carries its reverse: `a = b` implies the cell agreements.
//! A spurious merge is a conflict the moment the values differ.  The reverse
//! is asserted only in a round whose candidate decides the equality TRUE
//! (asserted for every pair, it cost cells that never make the merge).

use nixie_solver::{Context, SolverResult};

/// The verdict of the last `check-sat`, and whether a model was published.
fn sat_with_a_model(script: &str) -> (SolverResult, bool) {
    let mut ctx = Context::new();
    let outputs = ctx
        .execute_script(&format!("{script}\n(check-sat)\n(get-model)\n"))
        .unwrap_or_default();
    let verdict = outputs
        .iter()
        .find(|o| matches!(o.trim(), "sat" | "unsat" | "unknown"))
        .map(|o| match o.trim() {
            "sat" => SolverResult::Sat,
            "unsat" => SolverResult::Unsat,
            _ => SolverResult::Unknown,
        })
        .unwrap_or(SolverResult::Unknown);
    let published = outputs
        .iter()
        .any(|o| o.trim_start().starts_with('(') && !o.contains("(error"));
    (verdict, published)
}

/// The shape of the `swap` cell: two stores over one base write the same
/// element at two indices, the element is the base's at one of them and not
/// at the other.  `c` (= `store(b, i, e)`) differs from `b`; `f` (= `store(b,
/// j, e)`) is `b` itself.  The two stores were merged in the candidate.
#[test]
fn a_decided_equality_between_two_stores_carries_their_cell_agreements() {
    let script = r#"
(set-logic QF_AUFLIA)
(declare-fun a () (Array Int Int))
(declare-fun b () (Array Int Int))
(declare-fun c () (Array Int Int))
(declare-fun d () (Array Int Int))
(declare-fun f () (Array Int Int))
(declare-fun g () (Array Int Int))
(declare-fun e () Int)
(declare-fun h () Int)
(declare-fun p () Int)
(declare-fun q () Int)
(declare-fun k () Int)
(declare-fun i () Int)
(declare-fun j () Int)
(assert (= b (store a i h)))
(assert (= c (store b i e)))
(assert (= d (store c j h)))
(assert (= f (store b j e)))
(assert (= g (store f j e)))
(assert (= e (select b j)))
(assert (= h (select b i)))
(assert (= p (select d k)))
(assert (= q (select g k)))
(assert (not (= p q)))
"#;
    let (verdict, published) = sat_with_a_model(script);
    assert_eq!(
        verdict,
        SolverResult::Sat,
        "the cell is satisfiable: {published}"
    );
    assert!(published, "a `sat` publishes its model");
}

/// The `swap` cell itself (Armando, Bonacina, Ranise, Schulz, PDPAR'05),
/// declarations and assertions.
#[test]
fn the_swap_cell_is_sat_again() {
    let script = r#"
(set-logic QF_AUFLIA)
(declare-fun a_56 () (Array Int Int))
(declare-fun a_57 () (Array Int Int))
(declare-fun a_59 () (Array Int Int))
(declare-fun a_61 () (Array Int Int))
(declare-fun a_63 () (Array Int Int))
(declare-fun a_65 () (Array Int Int))
(declare-fun a_66 () (Array Int Int))
(declare-fun a_67 () (Array Int Int))
(declare-fun e_55 () Int)
(declare-fun e_58 () Int)
(declare-fun e_60 () Int)
(declare-fun e_62 () Int)
(declare-fun e_64 () Int)
(declare-fun e_69 () Int)
(declare-fun e_70 () Int)
(declare-fun i_68 () Int)
(declare-fun a1 () (Array Int Int))
(declare-fun i0 () Int)
(declare-fun i1 () Int)
(declare-fun i2 () Int)
(declare-fun sk ((Array Int Int) (Array Int Int)) Int)
(assert (= a_56 (store a1 i0 e_55)))
(assert (= a_57 (store a_56 i0 e_55)))
(assert (= a_59 (store a_57 i1 e_58)))
(assert (= a_61 (store a_59 i2 e_60)))
(assert (= a_63 (store a_61 i1 e_62)))
(assert (= a_65 (store a_63 i2 e_64)))
(assert (= a_66 (store a_61 i2 e_62)))
(assert (= a_67 (store a_66 i2 e_62)))
(assert (= e_55 (select a1 i0)))
(assert (= e_58 (select a_57 i2)))
(assert (= e_60 (select a_57 i1)))
(assert (= e_62 (select a_61 i2)))
(assert (= e_64 (select a_61 i1)))
(assert (= e_69 (select a_65 i_68)))
(assert (= e_70 (select a_67 i_68)))
(assert (= i_68 (sk a_65 a_67)))
(assert (not (= e_69 e_70)))
"#;
    let (verdict, published) = sat_with_a_model(script);
    assert_eq!(verdict, SolverResult::Sat);
    assert!(published);
}

/// The Automizer cell `avg20_true-unreach-call.i_3` (SV-COMP 2019), nested
/// arrays over one `let` each: 73 refinement rounds and a nonlinear budget
/// before, `sat` in under two seconds now.
#[test]
fn the_avg20_cell_is_sat_again() {
    let script = r#"
(set-logic QF_ANIA)
(declare-fun |v_#memory_int_110| () (Array Int (Array Int Int)))
(declare-fun |main_~#x~0.base| () Int)
(declare-fun |main_~#x~0.offset| () Int)
(declare-fun main_~ret~1 () Int)
(declare-fun |#memory_int| () (Array Int (Array Int Int)))
(assert (let ((_cse54 (select |v_#memory_int_110| |main_~#x~0.base|)) (_cse66 (+ |main_~#x~0.offset| 28)) (_cse75 (+ |main_~#x~0.offset| 12)) (_cse58 (+ |main_~#x~0.offset| 72)) (_cse56 (+ |main_~#x~0.offset| 4)) (_cse59 (+ |main_~#x~0.offset| 76)) (_cse71 (+ |main_~#x~0.offset| 64)) (_cse65 (+ |main_~#x~0.offset| 8)) (_cse70 (+ |main_~#x~0.offset| 52)) (_cse60 (+ |main_~#x~0.offset| 44)) (_cse61 (+ |main_~#x~0.offset| 68)) (_cse69 (+ |main_~#x~0.offset| 60)) (_cse73 (+ |main_~#x~0.offset| 56)) (_cse64 (+ |main_~#x~0.offset| 40)) (_cse68 (+ |main_~#x~0.offset| 32)) (_cse63 (+ |main_~#x~0.offset| 20)) (_cse62 (+ |main_~#x~0.offset| 24)) (_cse74 (+ |main_~#x~0.offset| 48)) (_cse67 (+ |main_~#x~0.offset| 36)) (_cse76 (select |#memory_int| |main_~#x~0.base|)) (_cse72 (+ |main_~#x~0.offset| 16))) (let ((_cse9 (select _cse76 _cse72)) (_cse11 (select _cse76 _cse67)) (_cse10 (select _cse76 _cse74)) (_cse12 (select _cse76 _cse62)) (_cse13 (select _cse76 _cse63)) (_cse14 (select _cse76 _cse68)) (_cse16 (select _cse76 _cse64)) (_cse15 (select _cse76 _cse73)) (_cse17 (select _cse76 _cse69)) (_cse18 (select _cse76 _cse61)) (_cse19 (select _cse76 _cse60)) (_cse20 (select _cse76 _cse70)) (_cse21 (select _cse76 |main_~#x~0.offset|)) (_cse22 (select _cse76 _cse65)) (_cse23 (select _cse76 _cse71)) (_cse24 (select _cse76 _cse59)) (_cse25 (select _cse76 _cse56)) (_cse26 (select _cse76 _cse58)) (_cse28 (select _cse76 _cse75)) (_cse27 (select _cse76 _cse66)) (_cse55 (select _cse54 _cse56)) (_cse57 (select _cse54 |main_~#x~0.offset|))) (let ((_cse52 (+ (select _cse54 _cse58) (select _cse54 _cse59) (select _cse54 _cse60) (select _cse54 _cse61) (select _cse54 _cse62) (select _cse54 _cse63) (select _cse54 _cse64) _cse55 (select _cse54 _cse65) (select _cse54 _cse66) (select _cse54 _cse67) (select _cse54 _cse68) (select _cse54 _cse69) (select _cse54 _cse70) (select _cse54 _cse71) (select _cse54 _cse72) (select _cse54 _cse73) (select _cse54 _cse74) _cse57 (select _cse54 _cse75))) (_cse40 (+ _cse9 _cse11 _cse10 _cse12 _cse13 _cse14 _cse16 _cse15 _cse17 _cse18 _cse19 _cse20 _cse21 _cse22 _cse23 _cse24 _cse25 _cse26 _cse28 _cse27)) (_cse50 (+ _cse9 _cse10 _cse11 _cse12 _cse13 _cse14 _cse15 _cse16 _cse17 _cse18 _cse19 _cse20 _cse21 _cse22 _cse23 _cse24 _cse25 _cse26 _cse28 _cse27))) (let ((_cse45 (= |main_~#x~0.offset| 0)) (_cse49 (div _cse50 20)) (_cse51 (div _cse40 20)) (_cse53 (div _cse52 20))) (let ((_cse35 (not (= (store |v_#memory_int_110| |main_~#x~0.base| (store (store _cse54 |main_~#x~0.offset| _cse55) _cse56 _cse57)) |#memory_int|))) (_cse36 (not (<= (mod (+ _cse53 1) 4294967296) 2147483647))) (_cse37 (mod _cse53 4294967296)) (_cse38 (not (= (mod _cse52 20) 0))) (_cse2 (+ main_~ret~1 4294967296)) (_cse39 (mod _cse51 4294967296)) (_cse41 (mod (+ _cse51 1) 4294967296)) (_cse1 (= 0 (mod _cse50 20))) (_cse4 (not (< _cse50 0))) (_cse0 (mod _cse49 4294967296)) (_cse5 (not _cse45)) (_cse3 (mod (+ _cse49 1) 4294967296))) (and (or (not (< 2147483647 _cse0)) _cse1 (not (= _cse2 _cse3)) (not (< 2147483647 _cse3)) _cse4 _cse5) (let ((_cse8 (+ _cse9 _cse10 _cse11 _cse12 _cse13 _cse14 _cse15 _cse16 _cse17 _cse18 _cse19 _cse20 _cse21 _cse22 _cse23 _cse24 _cse25 _cse26 _cse27 _cse28))) (let ((_cse7 (div _cse8 20))) (let ((_cse6 (mod _cse7 4294967296))) (or (not (< 2147483647 _cse6)) (not (< 2147483647 (mod (+ _cse7 1) 4294967296))) _cse5 (not (= (mod _cse8 20) 0)) (not (= _cse2 _cse6)))))) (let ((_cse30 (+ _cse9 _cse10 _cse11 _cse12 _cse13 _cse14 _cse15 _cse16 _cse17 _cse18 _cse19 _cse20 _cse21 _cse22 _cse24 _cse23 _cse25 _cse26 _cse27 _cse28))) (let ((_cse31 (div _cse30 20))) (let ((_cse29 (mod _cse31 4294967296))) (or (not (= main_~ret~1 _cse29)) (not (<= 0 _cse30)) (not (<= (mod (+ _cse31 1) 4294967296) 2147483647)) _cse5 (not (<= _cse29 2147483647)))))) (let ((_cse32 (+ _cse9 _cse11 _cse10 _cse12 _cse13 _cse14 _cse15 _cse16 _cse17 _cse18 _cse19 _cse20 _cse21 _cse22 _cse23 _cse24 _cse25 _cse26 _cse27 _cse28))) (let ((_cse33 (div _cse32 20))) (let ((_cse34 (mod (+ _cse33 1) 4294967296))) (or (= 0 (mod _cse32 20)) (not (< _cse32 0)) (not (<= (mod _cse33 4294967296) 2147483647)) _cse5 (not (= _cse34 _cse2)) (not (< 2147483647 _cse34)))))) (or _cse35 _cse36 _cse5 (not (<= _cse37 2147483647)) _cse38 (not (= _cse37 main_~ret~1))) (or _cse35 _cse36 (not (< 2147483647 _cse37)) _cse5 (not (= _cse37 _cse2)) _cse38) (or (not (= main_~ret~1 _cse39)) (not (= 0 (mod _cse40 20))) (not (< 2147483647 _cse41)) _cse5 (not (<= _cse39 2147483647))) (let ((_cse44 (+ _cse9 _cse10 _cse11 _cse12 _cse13 _cse14 _cse16 _cse15 _cse17 _cse18 _cse19 _cse20 _cse21 _cse22 _cse24 _cse23 _cse25 _cse26 _cse28 _cse27))) (let ((_cse43 (div _cse44 20))) (let ((_cse42 (mod _cse43 4294967296))) (or (not (<= _cse42 2147483647)) (not (< 2147483647 (mod (+ _cse43 1) 4294967296))) (not (= main_~ret~1 _cse42)) _cse5 (not (<= 0 _cse44)))))) _cse45 (or (not (< 2147483647 _cse39)) (not (<= 0 _cse40)) _cse5 (not (= _cse2 _cse39)) (not (<= _cse41 2147483647))) (let ((_cse47 (+ _cse9 _cse11 _cse10 _cse12 _cse13 _cse14 _cse16 _cse15 _cse17 _cse18 _cse19 _cse20 _cse21 _cse22 _cse24 _cse23 _cse25 _cse26 _cse27 _cse28))) (let ((_cse48 (div _cse47 20))) (let ((_cse46 (mod (+ _cse48 1) 4294967296))) (or (not (= _cse46 main_~ret~1)) (not (< _cse47 0)) (not (< 2147483647 (mod _cse48 4294967296))) (not (<= _cse46 2147483647)) _cse5 (= 0 (mod _cse47 20)))))) (or _cse1 _cse4 (not (<= _cse0 2147483647)) _cse5 (not (= _cse3 main_~ret~1)) (not (<= _cse3 2147483647))))))))))
(assert (let ((_cse0 (select |v_#memory_int_110| |main_~#x~0.base|))) (= (select _cse0 (+ |main_~#x~0.offset| 8)) (select _cse0 (+ |main_~#x~0.offset| 24)))))
"#;
    let (verdict, published) = sat_with_a_model(script);
    assert_eq!(verdict, SolverResult::Sat);
    assert!(published);
}
