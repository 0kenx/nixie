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
