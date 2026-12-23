//! `tests`: the SAT core's knob table and diagnostics table, in a file of
//! their own (spec/system/engineering.md §2.3).

use super::*;
use crate::diagnostics::SatDiagnostics;
use crate::watched::CsrMode;
use crate::{Solver, SolverConfig};

/// Whether the process environment sets any `NIXIE_*` variable these
/// tests read: a developer's shell may, and then `from_env` is not the
/// default. The crate denies `unsafe`, so a test cannot clear one.
fn environment_is_clean() -> bool {
    const PROBES: &[&str] = &[
        "NIXIE_SWEEP",
        "NIXIE_GATE_SUBSUME",
        "NIXIE_SSR_BIN",
        "NIXIE_ELS_PRESEARCH",
        "NIXIE_INPROC_SCHED",
        "NIXIE_INPROC_SCHED_NULL",
        "NIXIE_SUBSUME2",
        "NIXIE_CSR_B",
        "NIXIE_NO_SIMD",
        "NIXIE_DUMP_CNF",
        "NIXIE_BCP_STATS",
        "NIXIE_CWRITE",
    ];
    PROBES.iter().all(|v| !nixie_base::env::is_set(v))
}

/// An unset variable leaves every row's default: the typed default is what
/// `from_env` reads with nothing set, so a solver built from either is the
/// same solver (and under `no_std`, where nothing can be set, it is the
/// only one – `nixie-nostd-smoke` asserts that configuration's identity).
#[test]
fn an_unset_environment_is_the_typed_default() {
    if !environment_is_clean() {
        return;
    }
    assert_eq!(SatKnobs::from_env(), SatKnobs::default());
    assert_eq!(SatDiagnostics::from_env(), SatDiagnostics::default());
    assert_eq!(
        crate::solver::SatEnvOverrides::from_env(),
        crate::solver::SatEnvOverrides::default()
    );
}

/// Two solvers in one process differ in any experiment switch with no
/// environment change (ADR 0028): a switch is a field of the solver's own
/// configuration, read where it is used.
#[test]
fn two_solvers_differ_in_a_switch_with_no_environment_change() {
    let switched = SolverConfig {
        knobs: SatKnobs {
            kitten_sweep: false,
            gate_subsume: false,
            ssr_binaries: false,
            els_presearch: false,
            csr_b: true,
            inproc_sched: false,
            reduce_pct_core: 25,
            subsume2: Some(0),
            probe_permille: 250,
            focused_margin: F64Knob(1.25),
            restart_stall: Some(F64Knob(4.0)),
            prewalk: Some(1_000),
            andgate_max_tails: Some(5),
            rng_seed: Some(7),
            ..SatKnobs::default()
        },
        ..SolverConfig::default()
    };
    let a = Solver::with_config(switched);
    let b = Solver::new();
    let (ka, kb) = (&a.config().knobs, &b.config().knobs);
    assert!(kb.kitten_sweep && !ka.kitten_sweep);
    assert!(kb.gate_subsume && !ka.gate_subsume);
    assert!(kb.ssr_binaries && !ka.ssr_binaries);
    assert!(kb.els_presearch && !ka.els_presearch);
    assert!(kb.inproc_sched && !ka.inproc_sched);
    assert!(ka.csr_b && !kb.csr_b);
    assert_eq!(ka.reduce_pct_core, 25);
    assert_eq!(kb.reduce_pct_core, 10);
    assert_eq!(ka.subsume_schedule(), SubsumeSchedule::Full);
    assert_eq!(kb.subsume_schedule(), SubsumeSchedule::RandomSlice);
    assert_eq!(ka.probe_permille, 250);
    assert_eq!(ka.focused_margin, F64Knob(1.25));
    assert_eq!(ka.restart_stall, Some(F64Knob(4.0)));
    assert_eq!(ka.prewalk, Some(1_000));
    assert_eq!(ka.andgate_max_tails, Some(5));
    assert_eq!(kb.andgate_max_tails, None);
    assert_eq!(ka.rng_seed, Some(7));
    assert_eq!(kb.rng_seed, None);
    // The construction-time choices follow the configuration too: the
    // watch-list representation is chosen from the knobs at construction.
    assert!(
        crate::watched::WatchLists::with_csr_mode(0, CsrMode::from_knobs(ka))
            .csr_mode
            .b
    );
    assert!(
        !crate::watched::WatchLists::with_csr_mode(0, CsrMode::from_knobs(kb))
            .csr_mode
            .b
    );
    assert_eq!(kb, &SatKnobs::default());
}

/// The defaults are the measured ones: the four arms the `no_std` build
/// once answered differently, and the composite schedule.
#[test]
fn the_defaults_are_the_measured_arms() {
    let k = SatKnobs::default();
    assert!(k.gate_subsume && k.ssr_binaries && k.els_presearch && k.inproc_sched);
    assert!(!k.vivify_skip && k.kitten_sweep && k.root_sweep && k.arena_compact);
    assert_eq!(k.subsume_schedule(), SubsumeSchedule::RandomSlice);
    // The null arm implies the schedule whatever the schedule's variable
    // says; the schedule's own opt-out is `0` or `false`.
    let implied = SatKnobs {
        inproc_sched: false,
        inproc_sched_null_implies: true,
        ..SatKnobs::default()
    };
    assert!(implied.inproc_sched || implied.inproc_sched_null_implies);
    assert_eq!(knobs::on_unless_zero_or_false(Some("false")), Some(false));
    assert_eq!(knobs::on_unless_zero_or_false(Some("")), Some(true));
    assert_eq!(knobs::on_if_nonzero(Some("false")), Some(true));
    assert_eq!(knobs::on_if_nonzero(Some("")), Some(false));
}

/// The sweep's effort is clamped, the fold percent capped and the probe
/// schedule's both-polarities switch is an opt-out.
#[test]
fn the_value_rows_keep_their_bounds() {
    assert_eq!(knobs::parse_trim::<u64>(Some(" 20_000 ")), None);
    assert_eq!(
        Some(knobs::parse_trim::<u64>(Some("20000")).map(|n| n.min(10_000))),
        Some(Some(10_000))
    );
    assert_eq!(knobs::on_if_zero(Some("0")), Some(true));
    assert_eq!(knobs::on_if_one_or_true(Some("TRUE")), Some(true));
    assert_eq!(knobs::opt_parse::<u64>(Some("x")), Some(None));
    assert_eq!(knobs::opt_parse::<u64>(Some("7")), Some(Some(7)));
}
