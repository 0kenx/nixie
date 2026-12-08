//! `^` (issue #20, `Bug1136.tla`, `SafeMath.tla`).
//!
//! A ground base to a ground exponent is one literal, folded in unbounded
//! integers (`2^256` is past the evaluator's `i128`). A **symbolic**
//! exponent is written out exactly up to `POW_UNROLL` (16) as a chain of
//! named powers and an `ite`, and is one rigid unknown constant per
//! occurrence beyond it – the models are a superset of the true ones, so an
//! `Unsat` is a proof and a `Sat` is replayed with the true value.

use nixie_tla_check::bmc::{Bmc, Outcome};

fn module_outcome(src: &str, depth: u32, inv: &str) -> Outcome {
    let parsed = nixie_tla_syntax::parse_file(src).expect("parses");
    let spec = nixie_tla_syntax::LoadedSpec::single(parsed);
    let module = spec.root_module().expect("has a root module");
    let mut tm = nixie_core::TermManager::new();
    let mut bmc = Bmc::prepare(&spec, module, "Init", "Next", inv, &[], &mut tm).expect("prepares");
    bmc.check(depth, &mut tm).expect("checks")
}

/// `Bug1136.tla`: `exp = base^power` by the step's own multiplication.
#[test]
fn a_symbolic_exponent_is_exact_where_it_is_small() {
    let src = r#"
---- MODULE Bug1136 ----
EXTENDS Integers
VARIABLE
    \* @type: Int;
    base,
    \* @type: Int;
    power,
    \* @type: Int;
    exp
Init == /\ base = 3
        /\ power = 1
        /\ exp = 3
Next == /\ power' = power + 1
        /\ exp' = exp * base
        /\ UNCHANGED base
Inv == exp = base^power
OffByOne == exp = base^(power + 1)
====
"#;
    assert_eq!(
        module_outcome(src, 10, "Inv"),
        Outcome::NoViolationWithin(10)
    );
    // A real violation at step 0 (`3 = 3^2` is false), replayed with the
    // evaluator's `^`.
    assert_eq!(
        module_outcome(src, 10, "OffByOne"),
        Outcome::Violation { step: 0 }
    );
}

/// The chain is a function of its operands where it is exact: the same
/// power written twice is one value, and a power of a base equals the
/// product written out.
#[test]
fn a_symbolic_power_agrees_with_the_product() {
    let src = r#"
---- MODULE Powers ----
EXTENDS Integers
VARIABLE
    \* @type: Int;
    b,
    \* @type: Int;
    e
Init == /\ b = 5
        /\ e = 3
Next == UNCHANGED <<b, e>>
Inv == b^e = b * b * b
Unequal == b^e /= b^e
AtZero == b^0 = 1
BaseZero == 0^e = 0
====
"#;
    for inv in ["Inv", "AtZero", "BaseZero"] {
        assert_eq!(
            module_outcome(src, 0, inv),
            Outcome::NoViolationWithin(0),
            "{inv}"
        );
    }
    assert_eq!(
        module_outcome(src, 0, "Unequal"),
        Outcome::Violation { step: 0 }
    );
}

/// A ground power is folded exactly, past the evaluator's `i128`: `2^256`
/// and its neighbours compare as the integers they are, where the
/// evaluator's `checked_pow` has no value and the encoding used to decline.
/// A counterexample whose state carries such an integer is `Unknown` – the
/// reader and the replay are `i128` too – so the replayed violation here
/// carries `2^100`, which they can.
#[test]
fn a_ground_power_is_folded_in_unbounded_integers() {
    let big = r#"
---- MODULE BigPow ----
EXTENDS Integers
VARIABLE
    \* @type: Int;
    x
Init == x = 2^256 - 1
Next == UNCHANGED <<x>>
Inv == x < 2^256 /\ x + 2 > 2^256 /\ x = 115792089237316195423570985008687907853269984665640564039457584007913129639935
OffByOne == x = 2^256
====
"#;
    assert_eq!(module_outcome(big, 0, "Inv"), Outcome::NoViolationWithin(0));
    assert!(matches!(
        module_outcome(big, 0, "OffByOne"),
        Outcome::Unknown(_)
    ));
    let smaller = r#"
---- MODULE SmallerPow ----
EXTENDS Integers
VARIABLE
    \* @type: Int;
    x
Init == x = 2^100
Next == UNCHANGED <<x>>
Inv == x * 2 = 2^101
OffByOne == x = 2^101
====
"#;
    assert_eq!(
        module_outcome(smaller, 0, "Inv"),
        Outcome::NoViolationWithin(0)
    );
    assert_eq!(
        module_outcome(smaller, 0, "OffByOne"),
        Outcome::Violation { step: 0 }
    );
}

/// Beyond the unrolling the power is an unknown constant: the true
/// violation of `2^e < 200000` at `e = 18` is found as a candidate whose
/// value does not replay, and is `Unknown` – never a false `Error`; the
/// invariant that is false by its other half alone is a real violation.
#[test]
fn beyond_the_unrolling_the_power_is_unknown() {
    let src = r#"
---- MODULE PowLong ----
EXTENDS Integers
VARIABLE
    \* @type: Int;
    base,
    \* @type: Int;
    power,
    \* @type: Int;
    exp
Init == base = 2 /\ power = 0 /\ exp = 1
Next == power' = power + 1 /\ exp' = exp * base /\ UNCHANGED base
Inv == exp = base^power
TooBig == base^power < 200000
ByTheOtherHalf == base^power < 200000 /\ power < 17
====
"#;
    // Exact through `e = 16`.
    assert_eq!(
        module_outcome(src, 16, "Inv"),
        Outcome::NoViolationWithin(16)
    );
    // At `e = 17` the power is the unknown constant: the negation of the
    // invariant is satisfiable through it and the candidate does not replay.
    assert!(matches!(
        module_outcome(src, 30, "Inv"),
        Outcome::Unknown(_)
    ));
    assert!(matches!(
        module_outcome(src, 30, "TooBig"),
        Outcome::Unknown(_)
    ));
    // `power < 17` fails at step 17 whatever the power is.
    assert_eq!(
        module_outcome(src, 30, "ByTheOtherHalf"),
        Outcome::Violation { step: 17 }
    );
}

/// A symbolic exponent with a negative value is undefined in TLA+; the
/// chain's tail covers it, and no answer is claimed through it.
#[test]
fn a_negative_exponent_is_the_unknown_constant() {
    let src = r#"
---- MODULE NegPow ----
EXTENDS Integers
VARIABLE
    \* @type: Int;
    b,
    \* @type: Int;
    e
Init == b = 2 /\ e = -1
Next == UNCHANGED <<b, e>>
Inv == b^e = b^e
====
"#;
    // One occurrence, one constant: the equality is trivially true, and
    // the replay reads `2^-1` as the evaluator's refusal, so no `Error`.
    let out = module_outcome(src, 0, "Inv");
    assert!(
        matches!(out, Outcome::NoViolationWithin(0) | Outcome::Unknown(_)),
        "{out:?}"
    );
}
