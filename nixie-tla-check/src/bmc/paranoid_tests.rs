//! `paranoid_tests`: tests for `bmc`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;

fn spec() -> nixie_tla_syntax::LoadedSpec {
    let src = "\
---- MODULE P ----
EXTENDS Naturals
VARIABLE s
Init == s = {1, 2}
Next == \\/ \\E t \\in s : s' = s \\ {t}
        \\/ s' = s
Inv == \\A x \\in s : x < 10
====
";
    let parsed = nixie_tla_syntax::parse_file(src).expect("parses");
    nixie_tla_syntax::LoadedSpec::single(parsed)
}

fn prepared(tm: &mut TermManager) -> Bmc {
    let spec = spec();
    let module = spec.root_module().expect("root");
    Bmc::prepare(&spec, module, "Init", "Next", "Inv", &[], tm).expect("prepares")
}

/// A sound frame discharges every containment obligation: the check
/// runs to its ordinary verdict with the probes on.
#[test]
fn paranoid_probe_passes_a_sound_frame() {
    let mut tm = TermManager::new();
    let mut bmc = prepared(&mut tm);
    bmc.set_paranoid(true);
    match bmc.check(2, &mut tm) {
        Ok(Outcome::NoViolationWithin(_)) => {}
        other => panic!("expected a clean verdict under paranoid, got {other:?}"),
    }
}

/// A frame that really misses a member is caught: with `2` removed
/// from `s`'s universe, the escape probe finds `s@0 = {1,2}` not
/// contained in `{1}` and the check **fails closed**, naming the
/// variable, the step, and the falsified obligation – never answering
/// `NoViolation` on a quantifier that skipped the missing member.
#[test]
fn paranoid_probe_fails_closed_on_a_broken_frame() {
    let mut tm = TermManager::new();
    let mut bmc = prepared(&mut tm);
    // The universe is `{1, 2}` in derivation order; index 1 is `2`.
    // (Element order is the analysis's, so the test first asserts the
    // shape it is tampering with.)
    let (sets, _) = bmc.encoder.framed_names();
    assert!(sets.contains(&"s".to_string()), "the spec frames `s`");
    bmc.encoder.drop_frame_element_for_test("s", 1);
    bmc.set_paranoid(true);
    match bmc.check(1, &mut tm) {
        Err(SetupError::FrameEscaped { var, step, .. }) => {
            assert_eq!(var, "s");
            assert_eq!(step, 0);
        }
        other => panic!("expected fail-closed FrameEscaped, got {other:?}"),
    }
}
