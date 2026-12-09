//! A positive existential over a powerset is witnessed, not enumerated
//! (issue #185), and the skolemizing pass rewrites a quantifier only where
//! one witness is what it asks for.
//!
//! `\E b \in SUBSET p : P(b)` in a position the solver is asked to satisfy
//! is `P(p \cap f)` for a fresh set `f`: every subset of `p` is `p \cap f`
//! for some `f`, and every `p \cap f` is a subset of `p`. Enumerated, the
//! body was instantiated per subset of `p`'s candidate universe – `2^7`
//! copies of the transition for a seven-member set, which took 49 s and
//! 2 GB for one step where TLC exhausts the model in 1.4 s.
//!
//! The second half is the pass's own soundness boundary, found while
//! widening it: a witness is one choice, so a quantifier under a universal
//! binder, or in a term position, keeps its enumeration.

use nixie_core::TermManager;
use nixie_tla_check::bmc::{Bmc, Outcome, Verification};

/// A batch that takes any subset of the pending set at once.
fn batch(n: u32) -> String {
    format!(
        r#"
---- MODULE PowBatch ----
EXTENDS Naturals
N == 1..{n}
VARIABLES
    \* @type: Set(Int);
    p,
    \* @type: Set(Int);
    done
Init == p = {{}} /\ done = {{}}
Add(i) == i \notin done /\ i \notin p /\ p' = p \cup {{i}} /\ UNCHANGED done
Take(b) == b \subseteq p /\ p' = p \ b /\ done' = done \cup b
Next == (\E i \in N : Add(i)) \/ (\E b \in SUBSET p : Take(b))
InvNum == ({n} + 1) \notin done
InvDisjoint == \A x \in p : x \notin done
InvNever3 == 3 \notin done
InvPair == ~({{1, 2}} \subseteq done /\ p = {{}})
InvNoPairPending == \A b \in SUBSET p : b # {{1, 2}}
====
"#
    )
}

fn prepared(src: &str, inv: &str, tm: &mut TermManager) -> Bmc {
    let parsed = nixie_tla_syntax::parse_file(src).expect("parses");
    let spec = nixie_tla_syntax::LoadedSpec::single(parsed);
    let module = spec.root_module().expect("has a root module");
    Bmc::prepare(&spec, module, "Init", "Next", inv, &[], tm).expect("prepares")
}

fn outcome(src: &str, inv: &str, depth: u32) -> Outcome {
    let mut tm = TermManager::new();
    let mut bmc = prepared(src, inv, &mut tm);
    bmc.check(depth, &mut tm).expect("checks")
}

/// A violation that was found, replayed by the evaluator.
fn replayed(src: &str, inv: &str, depth: u32) -> Outcome {
    let mut tm = TermManager::new();
    let mut bmc = prepared(src, inv, &mut tm);
    let out = bmc.check(depth, &mut tm).expect("checks");
    assert_eq!(
        bmc.verification(),
        Some(&Verification::Replayed),
        "`{inv}`: {out:?}"
    );
    out
}

// ======== the batch ========

/// The issue's cell at TLC's diameter: nine steps over a seven-member set,
/// the invariant and the deadlock search both decided.
#[test]
fn a_batch_over_a_powerset_is_checked_to_the_diameter() {
    assert_eq!(
        outcome(&batch(7), "InvNum", 9),
        Outcome::NoViolationWithin(9)
    );
}

/// `Take(b)` moves a subset of `p`, so `p` and `done` stay disjoint. A
/// witness that was not a subset of `p` – the first experiment's – gave a
/// counterexample here that did not replay.
#[test]
fn the_witness_is_a_subset_of_its_base() {
    assert_eq!(
        outcome(&batch(4), "InvDisjoint", 4),
        Outcome::NoViolationWithin(4)
    );
}

/// The violations are still found, at their shortest length, and replay:
/// one member added and taken is two steps, and two members taken **in one
/// batch** is three – a batch of one at a time would need four.
#[test]
fn a_batch_reaches_what_the_enumeration_reached() {
    assert_eq!(
        replayed(&batch(4), "InvNever3", 4),
        Outcome::Violation { step: 2 }
    );
    assert_eq!(
        replayed(&batch(4), "InvPair", 5),
        Outcome::Violation { step: 3 }
    );
}

/// An invariant's `\A b \in SUBSET p` is the query's existential: it is
/// witnessed the same way, and the subset that breaks it is found.
#[test]
fn an_invariants_universal_over_a_powerset_is_witnessed() {
    assert_eq!(
        replayed(&batch(4), "InvNoPairPending", 4),
        Outcome::Violation { step: 2 }
    );
}

/// `Fix365_ExistsSubset.tla`: the witness's cardinality is counted over its
/// base's candidates, as each enumerated subset's was. Left to the set
/// theory's own cardinality the successor query came back undecided.
#[test]
fn a_witnesss_cardinality_is_counted_over_its_base() {
    let init = r"s = {1, 2, 3} /\ flag = TRUE";
    let next = r"flag' = flag /\ \E b \in SUBSET s : Cardinality(b) >= 2 /\ s' = b";
    assert_eq!(
        claim(init, next, r"\E x \in s : \E y \in s : x # y", 4),
        Ok(Outcome::NoViolationWithin(4))
    );
    assert_eq!(
        claim(init, next, r"1 \in s", 4),
        Ok(Outcome::Violation { step: 1 })
    );
    // With three members required of a two-member set nothing moves: the
    // deadlock is found, which is the successor query decided.
    let stuck = r"flag' = flag /\ \E b \in SUBSET s : Cardinality(b) >= 3 /\ s' = b \ {1}";
    assert_eq!(
        claim(init, stuck, "TRUE", 4),
        Ok(Outcome::Deadlock { step: 1 })
    );
}

/// A base with a candidate list of its own – a filter of a literal by the
/// state – gives the witness that list, one choice per member: its
/// cardinality is a sum over them, and a batch of two is found in one step
/// where one member at a time would take two.
#[test]
fn a_witness_over_a_filtered_literal_keeps_its_candidates() {
    let next = r"flag' = flag /\ \E b \in SUBSET {x \in 1..4 : x \notin s} :
                    Cardinality(b) <= 2 /\ s' = s \cup b";
    let init = r"s = {1} /\ flag = TRUE";
    assert_eq!(
        claim(init, next, r"~({2, 3} \subseteq s)", 3),
        Ok(Outcome::Violation { step: 1 })
    );
    // Three more members, at most two a step.
    assert_eq!(
        claim(init, next, "s # {1, 2, 3, 4}", 3),
        Ok(Outcome::Violation { step: 2 })
    );
    assert_eq!(
        claim(init, next, r"1 \in s /\ 5 \notin s", 3),
        Ok(Outcome::NoViolationWithin(3))
    );
}

/// The powerset of a **literal** keeps its enumeration: its subsets are
/// literals, and the body folds over each as it is encoded.
#[test]
fn a_literal_powerset_is_enumerated_as_before() {
    let init = r"flag = TRUE /\ \E b \in SUBSET (1..5) : Cardinality(b) > 2 /\ s = b";
    assert_eq!(
        claim(init, STAY, "s # {} /\\ s # {1, 2}", 1),
        Ok(Outcome::NoViolationWithin(1))
    );
    assert_eq!(
        claim(init, STAY, "s # {2, 4, 5}", 1),
        Ok(Outcome::Violation { step: 0 })
    );
}

// ======== where a powerset keeps its enumeration ========

fn claim(init: &str, next: &str, inv: &str, depth: u32) -> Result<Outcome, String> {
    let src = format!(
        r#"
---- MODULE Claim ----
EXTENDS Integers, FiniteSets
VARIABLES
    \* @type: Set(Int);
    s,
    \* @type: Bool;
    flag
Init == {init}
Next == {next}
Inv  == {inv}
====
"#
    );
    let parsed = nixie_tla_syntax::parse_file(&src).expect("parses");
    let spec = nixie_tla_syntax::LoadedSpec::single(parsed);
    let module = spec.root_module().expect("has a root module");
    let mut tm = TermManager::new();
    let mut bmc = Bmc::prepare(&spec, module, "Init", "Next", "Inv", &[], &mut tm)
        .map_err(|e| e.to_string())?;
    bmc.check(depth, &mut tm).map_err(|e| e.to_string())
}

const STAY: &str = "UNCHANGED <<s, flag>>";

/// An invariant's own `\E` over a powerset is the query's universal – no
/// witness serves it – and it is still decided, by the expansion.
#[test]
fn a_negative_existential_over_a_powerset_is_expanded() {
    let init = "s = {1, 2} /\\ flag = TRUE";
    assert_eq!(
        claim(init, STAY, r"\E b \in SUBSET s : b = {2}", 1),
        Ok(Outcome::NoViolationWithin(1))
    );
    assert_eq!(
        claim(init, STAY, r"\E b \in SUBSET s : 3 \in b", 1),
        Ok(Outcome::Violation { step: 0 })
    );
}

/// Under a universal binder each instance needs its own subset: `{1}` for
/// `i = 1` and `{2}` for `i = 2`. One witness for both made `Init`
/// unsatisfiable.
#[test]
fn a_powerset_existential_under_a_universal_is_not_one_witness() {
    assert_eq!(
        claim(
            r"s = {1, 2} /\ flag = TRUE /\ \A i \in {1, 2} : \E b \in SUBSET s : b = {i}",
            STAY,
            "s = {1, 2}",
            1
        ),
        Ok(Outcome::NoViolationWithin(1))
    );
}

/// A quantifier that is a **value** – the right side of an assignment, a
/// filter's predicate – is read at both truth values: `flag' = (\E b \in
/// SUBSET s : b = {3})` is `flag' = FALSE` for `s = {1, 2}`, and a witness
/// there would let the solver choose.
#[test]
fn a_powerset_existential_in_a_term_position_is_not_witnessed() {
    assert_eq!(
        claim(
            r"s = {1, 2} /\ flag = FALSE",
            r"s' = s /\ flag' = (\E b \in SUBSET s : b = {1})",
            "flag = FALSE",
            1
        ),
        Ok(Outcome::Violation { step: 1 })
    );
    assert_eq!(
        claim(
            r"s = {1, 2} /\ flag = TRUE",
            r"s' = s /\ flag' = (\E b \in SUBSET s : Cardinality(b) = 1)",
            "flag = TRUE",
            2
        ),
        Ok(Outcome::NoViolationWithin(2))
    );
    assert_eq!(
        claim(
            r"s = {1, 2} /\ flag = TRUE",
            r"s' = {i \in {1, 2, 3} : \E b \in SUBSET s : b = {i}} /\ flag' = flag",
            "s = {1, 2}",
            2
        ),
        Ok(Outcome::NoViolationWithin(2))
    );
}

/// An implication's antecedent is denied, not asserted: `(\E b \in SUBSET
/// s : b = {1}) => flag` with the antecedent true forces `flag`.
#[test]
fn an_implications_antecedent_is_a_universal_claim() {
    assert_eq!(
        claim(
            r"s = {1, 2} /\ flag \in BOOLEAN /\ ((\E b \in SUBSET s : b = {1}) => flag)",
            STAY,
            "flag = TRUE",
            1
        ),
        Ok(Outcome::NoViolationWithin(1))
    );
}

// ======== the same boundary, over the standard infinite sets ========

/// The four positions above over `Nat`, where the enumeration the
/// quantifier keeps is a refusal: each was a wrong verdict – an `Init`
/// read as unsatisfiable, and three replayed counterexamples to
/// invariants that hold – and is declined now.
#[test]
fn an_infinite_existential_outside_a_witness_position_declines() {
    for (init, next, inv) in [
        (
            r"s = {} /\ flag = TRUE /\ \A i \in {1, 2} : \E k \in Nat : k = i",
            STAY,
            "flag = TRUE",
        ),
        (
            r"s = {} /\ flag = TRUE",
            r"s' = s /\ flag' = (\E k \in Nat : k > 5)",
            "flag = TRUE",
        ),
        (
            r"s = {i \in {1, 2, 3} : \E k \in Nat : k + k = i} /\ flag = TRUE",
            STAY,
            "s = {2}",
        ),
        (
            r"s = {} /\ flag = FALSE /\ ((\E k \in Nat : k > 5) => flag)",
            STAY,
            "flag = TRUE",
        ),
    ] {
        let got = claim(init, next, inv, 1);
        assert!(
            matches!(&got, Err(why) if why.contains("Nat")),
            "`{init}` / `{next}`: {got:?}"
        );
    }
}

/// A witness under an **existential** binder that kept its enumeration is
/// still one witness: whichever instance holds, it serves that one.
#[test]
fn a_witness_under_an_enumerated_existential_is_kept() {
    assert_eq!(
        claim(
            r"flag = TRUE /\ \E i \in {1, 2} : \E k \in Nat : k = i + 5 /\ s = {k}",
            STAY,
            r"s = {6} \/ s = {7}",
            1
        ),
        Ok(Outcome::NoViolationWithin(1))
    );
    assert_eq!(
        claim(
            r"flag = TRUE /\ \E i \in {1, 2} : \E k \in Nat : k = i + 5 /\ s = {k}",
            STAY,
            "s = {6}",
            1
        ),
        Ok(Outcome::Violation { step: 0 })
    );
}

/// `Cardinality` of a state set, with the subset witness's bound reaching it
/// through a filtered literal (issue #195): `|s| # 3` is the solver's own
/// count over the state variable's members. On the tree before, the first
/// successor query was `Unknown`: the transition's disjuncts minted a
/// disequality witness each, every set a membership axiom against each, and
/// the counting sums ran past their caps where the answer is `sat`.
#[test]
fn a_cardinality_bound_on_a_state_set_is_violated_at_step_one() {
    let src = r#"
---- MODULE Card ----
EXTENDS Integers, FiniteSets
VARIABLES
    \* @type: Set(Int);
    s
Init == s = {1}
Next == \E b \in SUBSET {x \in 1..4 : x \notin s} : Cardinality(b) <= 2 /\ s' = s \cup b
InvCard3 == Cardinality(s) # 3
====
"#;
    assert_eq!(replayed(src, "InvCard3", 3), Outcome::Violation { step: 1 });
}
