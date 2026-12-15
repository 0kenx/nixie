//! Two spellings of one axiom answer alike: an implication whose antecedent
//! binds a variable its consequent does not carry is not a hint macro
//! (issue #169).
//!
//! The model finder extracts a hint from `psi(v...) => h(v...)` and completes
//! `h` at each tuple by `psi`'s truth there.  For `len(v0) = enat(v1) =>
//! fin(v0)` the body mentions `v1`, which the completion never binds, so the
//! hint answered no tuple – and the defining source it registered suspended
//! the axiom in E-matching.  Nothing instantiated it: `unknown` after
//! fourteen rounds, where the same axiom written `or (not psi) h` was refuted
//! in one.  The extraction now requires every binder free in the body to be
//! an argument of the hinted function.
use nixie_solver::Context;

/// `script`'s output lines, each with its runs of blanks folded to one.
fn run(script: &str) -> Vec<String> {
    let mut context = Context::new();
    context
        .execute_script(script)
        .expect("script executes")
        .into_iter()
        .map(|l| l.split_whitespace().collect::<Vec<_>>().join(" "))
        .collect()
}

const DEFS: &str = "(set-logic UF)\n\
     (declare-sort L 0)(declare-sort E 0)(declare-sort Nat 0)\n\
     (declare-fun len (L) E)(declare-fun enat (Nat) E)(declare-fun fin (L) Bool)\n\
     (declare-fun xs () L)(declare-fun k () Nat)\n\
     (assert (not (fin xs)))\n";

/// The ground instance `v0 := xs, v1 := k` makes the antecedent true and the
/// consequent false.
const HOLDING_ANTECEDENT: &str = "(assert (= (len xs) (enat k)))\n";

#[test]
fn an_implication_is_refuted_like_its_disjunction() {
    let implication = run(&format!(
        "{DEFS}{HOLDING_ANTECEDENT}\
         (assert (forall ((v0 L) (v1 Nat)) (=> (= (len v0) (enat v1)) (fin v0))))\n\
         (check-sat)\n"
    ));
    assert_eq!(implication, ["unsat"], "{implication:?}");
    let disjunction = run(&format!(
        "{DEFS}{HOLDING_ANTECEDENT}\
         (assert (forall ((v0 L) (v1 Nat)) (or (not (= (len v0) (enat v1))) (fin v0))))\n\
         (check-sat)\n"
    ));
    assert_eq!(disjunction, ["unsat"], "{disjunction:?}");
}

/// The satisfiable sibling: the antecedent fails at `xs` for every `Nat`
/// element, so `fin` may be false there.
#[test]
fn the_same_axiom_with_a_failing_antecedent_stays_sat() {
    let out = run(&format!(
        "{DEFS}\
         (assert (forall ((v1 Nat)) (not (= (len xs) (enat v1)))))\n\
         (assert (forall ((v0 L) (v1 Nat)) (=> (= (len v0) (enat v1)) (fin v0))))\n\
         (check-sat)\n"
    ));
    assert_eq!(out, ["sat"], "{out:?}");
}

/// A hint whose body binds only the consequent's arguments is still a
/// definition: `p(v0) => h(v0)` is refuted where `p` holds and `h` is
/// denied, and satisfiable where `p` fails.
#[test]
fn a_hint_that_carries_its_binder_still_completes_the_predicate() {
    let defs = "(set-logic UF)\n\
        (declare-sort U 0)\n\
        (declare-fun p (U) Bool)(declare-fun h (U) Bool)\n\
        (declare-const u U)\n\
        (assert (not (h u)))\n\
        (assert (forall ((v0 U)) (=> (p v0) (h v0))))\n";
    let holds = run(&format!("{defs}(assert (p u))\n(check-sat)\n"));
    assert_eq!(holds, ["unsat"], "{holds:?}");
    let fails = run(&format!("{defs}(assert (not (p u)))\n(check-sat)\n"));
    assert_eq!(fails, ["sat"], "{fails:?}");
}
