//! `tests`: tests for `config_presets`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;

#[test]
fn test_all_presets_available() {
    let presets = ConfigPreset::all_presets();
    assert_eq!(presets.len(), 10);
}

#[test]
fn test_preset_name_roundtrip() {
    for preset in ConfigPreset::all_presets() {
        let name = preset.name();
        assert_eq!(ConfigPreset::from_name(name), Some(*preset));
        // ASCII case-insensitive
        let upper = name.to_ascii_uppercase();
        assert_eq!(ConfigPreset::from_name(&upper), Some(*preset));
    }
}

#[test]
fn test_preset_from_name_rejects_unknown() {
    assert_eq!(ConfigPreset::from_name("bogus"), None);
    assert_eq!(ConfigPreset::from_name(""), None);
    assert_eq!(ConfigPreset::from_name("cadical "), None);
    // Names from the *other* preset domain (the CLI's SMT presets) must
    // not resolve here either – no silent cross-domain fallback.
    for smt_name in ["fast", "balanced", "thorough", "minimal"] {
        assert_eq!(ConfigPreset::from_name(smt_name), None);
    }
}

#[test]
fn test_preset_configs() {
    // Test that all presets can be created
    for preset in ConfigPreset::all_presets() {
        let config = preset.config();
        assert!(config.var_decay > 0.0 && config.var_decay < 1.0);
        assert!(config.clause_decay > 0.0 && config.clause_decay < 1.0);
    }
}

#[test]
fn test_industrial_config() {
    let config = ConfigPreset::Industrial.config();
    assert_eq!(config.restart_strategy, RestartStrategy::Glucose);
    assert!(config.use_lrb_branching);
    assert!(
        !config.enable_inprocessing,
        "inprocessing is disabled in all presets (measured net-negative; see module doc)"
    );
}

#[test]
fn test_random_config() {
    let config = ConfigPreset::Random.config();
    assert_eq!(config.restart_strategy, RestartStrategy::Geometric);
    assert!(!config.use_lrb_branching);
    assert!(!config.enable_inprocessing);
}

#[test]
fn test_aggressive_config() {
    let config = ConfigPreset::Aggressive.config();
    assert!(config.restart_interval < 50);
    assert!(config.clause_deletion_threshold < 10000);
}

#[test]
fn test_conservative_config() {
    let config = ConfigPreset::Conservative.config();
    assert!(config.restart_interval > 200);
    assert!(config.clause_deletion_threshold > 20000);
}

#[test]
fn test_preset_descriptions() {
    for preset in ConfigPreset::all_presets() {
        let desc = preset.description();
        assert!(!desc.is_empty());
        assert!(desc.len() > 10);
    }
}

#[test]
fn test_preset_display() {
    assert_eq!(format!("{}", ConfigPreset::Default), "Default");
    assert_eq!(format!("{}", ConfigPreset::Industrial), "Industrial");
    assert_eq!(format!("{}", ConfigPreset::Glucose), "Glucose");
}

/// The names of the fields of `$p` that differ from `SolverConfig::default()`.
macro_rules! differing_from_default {
    ($p:expr, $out:expr, $($field:ident),* $(,)?) => {{
        let p = $p;
        let d = SolverConfig::default();
        $(
            if p.$field != d.$field {
                $out.push(stringify!($field));
            }
        )*
        assert_eq!(
            p.external_branching.is_some(),
            d.external_branching.is_some(),
            "a preset installs no external branching heuristic"
        );
    }};
}

/// Each preset is `SolverConfig::default()` plus the fields it lists (the
/// literals spread `..SolverConfig::default()`), so a change to a default
/// reaches every preset that does not list the field.  This pins the delta
/// of each preset: a failing name is a default that moved into a preset –
/// intended or not.
#[test]
fn test_preset_deltas_from_default() {
    macro_rules! delta {
        ($preset:expr) => {{
            let mut out: Vec<&'static str> = Vec::new();
            differing_from_default!(
                $preset,
                out,
                restart_interval,
                restart_multiplier,
                clause_deletion_threshold,
                var_decay,
                clause_decay,
                random_polarity_prob,
                random_polarity_prob_stable,
                restart_strategy,
                enable_lazy_hyper_binary,
                use_chb_branching,
                use_lrb_branching,
                enable_inprocessing,
                enable_equiv_substitution,
                enable_gate_congruence,
                enable_bve,
                enable_sbva,
                enable_mid_bva,
                mid_bva_null,
                enable_mid_andgate,
                mid_andgate_null,
                inprocessing_interval,
                elim_interval,
                enable_chronological_backtrack,
                chrono_reuse,
                restart_maxgap,
                restart_drought_maxgap,
                chrono_reuse_after,
                chrono_always,
                presearch_collapse,
                els_presearch,
                enable_factoring,
                enable_xor_reasoning,
                chrono_backtrack_threshold,
                luby_cap,
                enable_stabilize,
                enable_shrink,
                stabilize_base,
                focused_luby_cap,
                use_vmtf,
                focused_vmtf,
                rephase,
                rephase_interval,
                target,
                walk,
                walk_nonstable,
                walk_effort,
                walk_warmup,
                reuse_trail,
                enable_failed_literal_probing,
                enable_hyper_binary_probing,
                enable_lucky,
                sat_caching,
                knobs
            );
            out
        }};
    }
    // The two probing passes are on in every preset and inert outside
    // inprocessing (module doc); only CaDiCaL runs inprocessing.
    let probing = [
        "enable_failed_literal_probing",
        "enable_hyper_binary_probing",
    ];
    let mut expected;

    expected = vec![
        "clause_deletion_threshold",
        "random_polarity_prob_stable",
        "use_lrb_branching",
    ];
    expected.extend(probing);
    assert_eq!(delta!(ConfigPreset::Industrial.config()), expected);

    expected = vec![
        "restart_interval",
        "restart_multiplier",
        "var_decay",
        "clause_decay",
        "random_polarity_prob",
        "restart_strategy",
        "inprocessing_interval",
        "enable_chronological_backtrack",
    ];
    expected.extend(probing);
    assert_eq!(delta!(ConfigPreset::Random.config()), expected);

    expected = vec![
        "restart_interval",
        "restart_multiplier",
        "clause_deletion_threshold",
        "var_decay",
        "random_polarity_prob",
        "random_polarity_prob_stable",
        "restart_strategy",
        "use_chb_branching",
        "inprocessing_interval",
        "chrono_backtrack_threshold",
    ];
    expected.extend(probing);
    assert_eq!(delta!(ConfigPreset::Cryptographic.config()), expected);

    expected = vec![
        "restart_interval",
        "restart_multiplier",
        "clause_deletion_threshold",
        "random_polarity_prob_stable",
        "use_lrb_branching",
        "inprocessing_interval",
    ];
    expected.extend(probing);
    assert_eq!(delta!(ConfigPreset::Hardware.config()), expected);

    expected = vec![
        "restart_interval",
        "restart_multiplier",
        "clause_deletion_threshold",
        "var_decay",
        "clause_decay",
        "random_polarity_prob",
        "restart_strategy",
        "inprocessing_interval",
        "enable_chronological_backtrack",
    ];
    expected.extend(probing);
    assert_eq!(delta!(ConfigPreset::Aggressive.config()), expected);

    expected = vec![
        "restart_interval",
        "restart_multiplier",
        "clause_deletion_threshold",
        "var_decay",
        "random_polarity_prob",
        "random_polarity_prob_stable",
        "restart_strategy",
        "use_lrb_branching",
        "inprocessing_interval",
        "chrono_backtrack_threshold",
    ];
    expected.extend(probing);
    assert_eq!(delta!(ConfigPreset::Conservative.config()), expected);

    expected = vec![
        "random_polarity_prob_stable",
        "inprocessing_interval",
        "enable_chronological_backtrack",
    ];
    expected.extend(probing);
    assert_eq!(delta!(ConfigPreset::Glucose.config()), expected);

    expected = vec![
        "clause_deletion_threshold",
        "random_polarity_prob",
        "random_polarity_prob_stable",
        "restart_strategy",
        "inprocessing_interval",
        "enable_chronological_backtrack",
    ];
    expected.extend(probing);
    assert_eq!(delta!(ConfigPreset::MiniSat.config()), expected);

    expected = vec![
        "restart_multiplier",
        "clause_deletion_threshold",
        "random_polarity_prob",
        "random_polarity_prob_stable",
        "enable_inprocessing",
        "enable_bve",
        "inprocessing_interval",
        "enable_factoring",
    ];
    expected.extend(probing);
    assert_eq!(delta!(ConfigPreset::CaDiCaL.config()), expected);

    assert_eq!(delta!(ConfigPreset::Default.config()), Vec::<&str>::new());
}
