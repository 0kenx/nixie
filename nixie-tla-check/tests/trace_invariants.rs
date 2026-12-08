//! Trace invariants (issue #20, `Invariants.tla`): an operator of **one
//! parameter**, a constant-level predicate of the trace so far, which
//! Apalache binds at every state to `<<[v |-> s_0.v, …], [v |-> s_1.v, …],
//! …>>` – a sequence of records over the state variables.
//!
//! The body is kept with its parameter free; at each step the check binds
//! it to the states so far as a structural tuple of records, so `hist[1].In`
//! is the very term of `In` at step 1, with the candidates that term has.

use nixie_core::TermManager;
use nixie_tla_check::{Bmc, Outcome, Roles, SetupError};
use nixie_tla_syntax::{LoadedSpec, TlcConfig};

const INVARIANTS: &str = r#"
---------------------------- MODULE Invariants --------------------------------
EXTENDS Integers, Sequences, FiniteSets
VARIABLES
    \* @typeAlias: set = Set(Int);
    \* @typeAlias: state = { In: $set, Done: $set, Out: $set };
    \* @type: $set;
    In,
    \* @type: $set;
    Done,
    \* @type: $set;
    Out
Init ==
    /\ \E S \in SUBSET (1..5):
        /\ Cardinality(S) > 2
        /\ In = S
    /\ Done = {}
    /\ Out = {}
Next ==
    \/ \E x \in In:
        /\ In' = In \ { x }
        /\ Done' = Done \union { x }
        /\ Out' = Out \union { 2 * x }
    \/ In = {} /\ UNCHANGED <<In, Done, Out>>
StateInv == Done \intersect In = {}
\* @type: Seq($state) => Bool;
TraceInv(hist) ==
    \/ hist[Len(hist)].In /= {}
    \/ { 2 * x: x \in hist[1].In } = hist[Len(hist)].Out
\* @type: Seq($state) => Bool;
BuggyTraceInv(hist) ==
    \/ hist[Len(hist)].In /= {}
    \/ { 3 * x: x \in hist[1].In } = hist[Len(hist)].Out
\* @type: Seq($state) => Bool;
UsesVariable(hist) == hist[1].In = In
\* @type: (Seq($state), Seq($state)) => Bool;
Two(p, q) == TRUE
\* @type: Int => Bool;
OfInt(n) == n > 0
\* @type: Seq($state) => Bool;
AlwaysTrue(hist) == TRUE
===============================================================================
"#;

fn bmc<'a>(
    spec: &'a LoadedSpec,
    module: &'a nixie_tla_syntax::Module,
    invs: &[&str],
    tm: &mut TermManager,
) -> Result<Bmc, SetupError> {
    Bmc::prepare_with_config(
        spec,
        module,
        Roles {
            init: "Init",
            next: "Next",
            inv: invs,
            constraints: &[],
        },
        &TlcConfig::default(),
        tm,
    )
}

fn check(invs: &[&str], depth: u32) -> Result<Outcome, SetupError> {
    let parsed = nixie_tla_syntax::parse_file(INVARIANTS).expect("parses");
    let spec = LoadedSpec::single(parsed);
    let module = spec.root_module().expect("has a root module");
    let mut tm = TermManager::new();
    let mut bmc = bmc(&spec, module, invs, &mut tm)?;
    bmc.check(depth, &mut tm)
}

/// `Invariants.tla`'s own two: the true trace invariant holds, the buggy one
/// is violated at state 3 – "State 3: trace invariant 0 violated", as
/// Apalache's documentation has it – and the counterexample replays.
#[test]
fn the_trace_invariants_of_invariants_tla() {
    assert_eq!(check(&["TraceInv"], 10), Ok(Outcome::NoViolationWithin(10)));
    assert_eq!(
        check(&["BuggyTraceInv"], 10),
        Ok(Outcome::Violation { step: 3 })
    );
    // Before the third step the buggy invariant happens to hold too.
    assert_eq!(
        check(&["BuggyTraceInv"], 2),
        Ok(Outcome::NoViolationWithin(2))
    );
}

/// A trace invariant mixes with state invariants in one `--inv` list, and
/// is checked at every depth from 0, where the trace is one state.
#[test]
fn a_trace_invariant_mixes_with_state_invariants() {
    assert_eq!(
        check(&["StateInv", "TraceInv"], 4),
        Ok(Outcome::NoViolationWithin(4))
    );
    assert_eq!(
        check(&["StateInv", "BuggyTraceInv"], 10),
        Ok(Outcome::Violation { step: 3 })
    );
    assert_eq!(check(&["AlwaysTrue"], 0), Ok(Outcome::NoViolationWithin(0)));
}

/// What is not a trace invariant is refused by name, in Apalache's terms:
/// one that reads a state variable, one of two parameters, one of a
/// parameter that is not a sequence of records over the state variables.
#[test]
fn what_is_not_a_trace_invariant_is_refused() {
    let refused = |inv: &str, what: &str| {
        let err = check(&[inv], 1).expect_err("refused").to_string();
        assert!(
            err.contains(what),
            "for `{inv}`: expected `{what}` in {err}"
        );
    };
    refused(
        "UsesVariable",
        "a trace invariant must be a constant-level formula",
    );
    refused("Two", "argument(s)");
    refused(
        "OfInt",
        "a predicate of a sequence of records over the names of state variables",
    );
}
