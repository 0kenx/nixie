//! `tests`: tests for `lto_config`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;

#[test]
fn test_lto_modes() {
    assert_eq!(LtoMode::Off.cargo_name(), "false");
    assert_eq!(LtoMode::Thin.cargo_name(), "thin");
    assert_eq!(LtoMode::Fat.cargo_name(), "fat");

    assert_eq!(LtoMode::Fat.size_reduction(), 25.0);
    assert_eq!(LtoMode::Fat.compile_time_multiplier(), 3.0);
}

#[test]
fn test_opt_levels() {
    assert_eq!(OptLevel::O0.cargo_name(), "0");
    assert_eq!(OptLevel::Oz.cargo_name(), "z");

    assert!(OptLevel::Os.is_size_optimized());
    assert!(!OptLevel::O3.is_size_optimized());
}

#[test]
fn test_panic_strategies() {
    assert_eq!(PanicStrategy::Unwind.cargo_name(), "unwind");
    assert_eq!(PanicStrategy::Abort.cargo_name(), "abort");

    assert!(PanicStrategy::Unwind.size_impact() > 0);
    assert_eq!(PanicStrategy::Abort.size_impact(), 0);
}

#[test]
fn test_lto_config_presets() {
    let dev = LtoConfig::development();
    assert_eq!(dev.lto_mode, LtoMode::Off);
    assert_eq!(dev.codegen_units, 16);

    let prod = LtoConfig::production();
    assert_eq!(prod.lto_mode, LtoMode::Thin);
    assert_eq!(prod.codegen_units, 1);
    assert!(prod.strip);

    let size = LtoConfig::size_optimized();
    assert_eq!(size.lto_mode, LtoMode::Fat);
    assert_eq!(size.opt_level, OptLevel::Oz);
}

#[test]
fn test_cargo_toml_generation() {
    let config = LtoConfig::production();
    let toml = config.to_cargo_toml();

    assert!(toml.contains("[profile.release]"));
    assert!(toml.contains("lto = thin"));
    assert!(toml.contains("codegen-units = 1"));
    assert!(toml.contains("panic = \"abort\""));
}

#[test]
fn test_rustflags_generation() {
    let config = LtoConfig::new()
        .add_rustflag("-C")
        .add_rustflag("target-cpu=native");

    let flags = config.to_rustflags();
    assert!(flags.contains("-C target-cpu=native"));
}

#[test]
fn test_estimated_reduction() {
    let minimal = LtoConfig::development();
    assert_eq!(minimal.estimated_reduction(), 0.0);

    let maximal = LtoConfig::size_optimized();
    assert!(maximal.estimated_reduction() > 40.0);
}

#[test]
fn test_compile_time_estimation() {
    let dev = LtoConfig::development();
    let prod = LtoConfig::production();

    assert!(prod.estimated_compile_time() > dev.estimated_compile_time());
}

#[test]
fn test_lto_stats() {
    let stats = LtoStats {
        build_time_seconds: 120.0,
        original_size: 10_000_000,
        optimized_size: 7_000_000,
        functions_inlined: 500,
        dead_code_bytes: 1_000_000,
    };

    assert_eq!(stats.reduction_percent(), 30.0);
    assert_eq!(stats.bytes_saved(), 3_000_000);
}
