//! A **bounded unrolling whose every step offers several stores** stays
//! within the array refinement's instance budget (issue #191).
//!
//! The deadlock query of a five-step token ring (Apalache's `EWD840`
//! example, reduced): each step writes one of several `store`s over the
//! previous step's array. A read-over-write lemma guarded by a fresh
//! `A = store(..)` atom per array, store and read, and an extensionality
//! witness minted for every alias store against its base, together spent
//! the 20 000-instance budget and answered `unknown`; z3 answers `sat` at
//! once. Z3's axiom 2 is keyed by the store and the index, unguarded, and
//! carried to the read by congruence – so is the refinement's, for chains
//! over array variables.
use nixie_solver::Context;

const TOKEN_RING_DEADLOCK: &str = r#"(set-logic ALL)
(declare-fun active@1 () (Array Int Bool))
(declare-fun active@1$dom () (Set Int))
(declare-fun active@2 () (Array Int Bool))
(declare-fun active@2$dom () (Set Int))
(declare-fun active@3 () (Array Int Bool))
(declare-fun active@3$dom () (Set Int))
(declare-fun active@4 () (Array Int Bool))
(declare-fun active@4$dom () (Set Int))
(declare-fun color@1 () (Array Int String))
(declare-fun color@2 () (Array Int String))
(declare-fun color@2$dom () (Set Int))
(declare-fun color@3 () (Array Int String))
(declare-fun color@3$dom () (Set Int))
(declare-fun color@4 () (Array Int String))
(declare-fun color@4$dom () (Set Int))
(declare-fun tcolor@1 () String)
(declare-fun tcolor@2 () String)
(declare-fun tcolor@3 () String)
(declare-fun tcolor@4 () String)
(declare-fun tpos@2 () Int)
(declare-fun tpos@3 () Int)
(declare-fun tpos@4 () Int)
(assert (or (= active@1 active@2) (select active@1 0) (and (select active@1 0) (= active@1$dom active@2$dom) (= active@2 (store active@1 0 false)) (= color@1 color@2) (= tcolor@1 tcolor@2))))
(assert (or (and (= 0 tpos@2) (or (= "black" tcolor@2) (= "black" (select color@2 0))) (= 3 tpos@3) (= "white" tcolor@3) (= color@2$dom color@3$dom) (= color@3 (store color@2 0 "white"))) (and (= tcolor@3 (ite (= "black" (select color@2 1)) "black" tcolor@2)) (= active@2 active@3) (= color@3 (store color@2 1 "white"))) (and (= 2 tpos@2) (or (not (select active@2 2)) (= "black" (select color@2 2)) (= "black" tcolor@2)) (= 1 tpos@3) (= tcolor@3 (ite (= "black" (select color@2 2)) "black" tcolor@2)) (= active@2$dom active@3$dom) (= active@2 active@3) (= color@2$dom color@3$dom) (= color@3 (store color@2 2 "white"))) (and (= 3 tpos@2) (or (not (select active@2 3)) (= "black" (select color@2 3)) (= "black" tcolor@2)) (= 2 tpos@3) (= tcolor@3 (ite (= "black" (select color@2 3)) "black" tcolor@2)) (= active@2$dom active@3$dom) (= active@2 active@3) (= color@2$dom color@3$dom) (= color@3 (store color@2 3 "white"))) (and (select active@2 0) (or (and (= color@2$dom color@3$dom) (= color@3 (store color@2 0 "black"))) (and (= active@2$dom active@3$dom) (= active@3 (store active@2 3 true)) (= color@2$dom color@3$dom) (= color@3 (store color@2 0 "black")))) (= tpos@2 tpos@3) (= tcolor@2 tcolor@3)) (and (select active@2 0) (= active@3 (store active@2 0 false)) (= color@2$dom color@3$dom) (= color@2 color@3) (= tpos@2 tpos@3) (= tcolor@2 tcolor@3)) (and (select active@2 1) (or (and (= active@2$dom active@3$dom) (= active@3 (store active@2 0 true)) (= color@2$dom color@3$dom) (= color@3 (store color@2 1 (select color@2 1)))) (and (= active@2$dom active@3$dom) (= active@3 (store active@2 2 true)) (= color@2$dom color@3$dom) (= color@3 (store color@2 1 "black")))) (= tpos@2 tpos@3) (= tcolor@2 tcolor@3)) (and (select active@2 1) (= active@2$dom active@3$dom) (= active@3 (store active@2 1 false)) (= color@2$dom color@3$dom) (= tpos@2 tpos@3) (= tcolor@2 tcolor@3)) (and (select active@2 2) (or (and (= active@2$dom active@3$dom) (= active@3 (store active@2 0 true)) (= color@3 (store color@2 2 (select color@2 2)))) (and (= color@2$dom color@3$dom) (= color@3 (store color@2 2 (select color@2 2)))) (and (= color@2$dom color@3$dom) (= color@3 (store color@2 2 "black")))) (= tpos@2 tpos@3) (= tcolor@2 tcolor@3)) (and (select active@2 2) (= active@2$dom active@3$dom) (= active@3 (store active@2 2 false)) (= color@2$dom color@3$dom) (= color@2 color@3) (= tpos@2 tpos@3) (= tcolor@2 tcolor@3)) (and (select active@2 3) (or (and (= active@2$dom active@3$dom) (= active@3 (store active@2 0 true)) (= color@2$dom color@3$dom) (= color@3 (store color@2 3 (select color@2 3)))) (and (= active@2$dom active@3$dom) (= active@3 (store active@2 1 true)) (= color@2$dom color@3$dom) (= color@3 (store color@2 3 (select color@2 3))))) (= tpos@2 tpos@3) (= tcolor@2 tcolor@3)) (and (select active@2 3) (= active@2$dom active@3$dom) (= active@3 (store active@2 3 false)) (= color@2$dom color@3$dom) (= tpos@2 tpos@3) (= tcolor@2 tcolor@3))))
(assert (or (and (= 0 tpos@3) (or (= "black" tcolor@3) (= "black" (select color@3 0))) (= 3 tpos@4) (= "white" tcolor@4) (= active@3$dom active@4$dom) (= active@3 active@4) (= color@3$dom color@4$dom) (= color@4 (store color@3 0 "white"))) (and (= 1 tpos@3) (or (not (select active@3 1)) (= "black" (select color@3 1)) (= "black" tcolor@3)) (= 0 tpos@4) (= tcolor@4 (ite (= "black" (select color@3 1)) "black" tcolor@3)) (= active@3$dom active@4$dom) (= active@3 active@4) (= color@3$dom color@4$dom) (= color@4 (store color@3 1 "white"))) (and (= 2 tpos@3) (or (not (select active@3 2)) (= "black" (select color@3 2)) (= "black" tcolor@3)) (= 1 tpos@4) (= tcolor@4 (ite (= "black" (select color@3 2)) "black" tcolor@3)) (= active@3$dom active@4$dom) (= active@3 active@4) (= color@3$dom color@4$dom) (= color@4 (store color@3 2 "white"))) (and (or (not (select active@3 3)) (= "black" (select color@3 3)) (= "black" tcolor@3)) (= 2 tpos@4) (= tcolor@4 (ite (= "black" (select color@3 3)) "black" tcolor@3)) (= active@3$dom active@4$dom) (= active@3 active@4) (= color@3$dom color@4$dom) (= color@4 (store color@3 3 "white"))) (and (select active@3 0) (or (and (= active@3$dom active@4$dom) (= active@4 (store active@3 1 true)) (= color@3$dom color@4$dom) (= color@4 (store color@3 0 "black"))) (and (= active@3$dom active@4$dom) (= active@4 (store active@3 2 true)) (= color@3$dom color@4$dom) (= color@4 (store color@3 0 "black"))) (and (= active@3$dom active@4$dom) (= active@4 (store active@3 3 true)) (= color@3$dom color@4$dom) (= color@4 (store color@3 0 "black")))) (= tpos@3 tpos@4) (= tcolor@3 tcolor@4)) (and (select active@3 0) (= active@3$dom active@4$dom) (= active@4 (store active@3 0 false)) (= color@3$dom color@4$dom) (= color@3 color@4) (= tpos@3 tpos@4) (= tcolor@3 tcolor@4)) (and (select active@3 1) (or (and (= active@3$dom active@4$dom) (= active@4 (store active@3 0 true)) (= color@3$dom color@4$dom) (= color@4 (store color@3 1 (select color@3 1)))) (and (= active@3$dom active@4$dom) (= active@4 (store active@3 2 true)) (= color@3$dom color@4$dom) (= color@4 (store color@3 1 "black"))) (and (= active@3$dom active@4$dom) (= active@4 (store active@3 3 true)) (= color@3$dom color@4$dom) (= color@4 (store color@3 1 "black")))) (= tpos@3 tpos@4) (= tcolor@3 tcolor@4)) (and (= color@3 color@4) (= tpos@3 tpos@4) (= tcolor@3 tcolor@4)) (and (select active@3 2) (or (and (= active@3$dom active@4$dom) (= active@4 (store active@3 0 true)) (= color@3$dom color@4$dom) (= color@4 (store color@3 2 (select color@3 2)))) (and (= active@3$dom active@4$dom) (= active@4 (store active@3 1 true)) (= color@3$dom color@4$dom) (= color@4 (store color@3 2 (select color@3 2)))) (and (= active@3$dom active@4$dom) (= active@4 (store active@3 3 true)) (= color@3$dom color@4$dom) (= color@4 (store color@3 2 "black"))))) (and (select active@3 3) (or (and (= active@3$dom active@4$dom) (= active@4 (store active@3 1 true)) (= color@3$dom color@4$dom) (= color@4 (store color@3 3 (select color@3 3)))) (and (= active@4 (store active@3 2 true)) (= color@3$dom color@4$dom) (= color@4 (store color@3 3 (select color@3 3))))) (= tpos@3 tpos@4) (= tcolor@3 tcolor@4)) (and (select active@3 3) (= active@4 (store active@3 3 false)) (= color@3$dom color@4$dom) (= color@3 color@4) (= tpos@3 tpos@4) (= tcolor@3 tcolor@4))))
(check-sat)
"#;

#[test]
fn a_token_rings_deadlock_query_settles_within_the_budget() {
    let mut context = Context::new();
    let out = context
        .execute_script(TOKEN_RING_DEADLOCK)
        .expect("script executes");
    assert_eq!(out, vec!["sat".to_string()]);
}
