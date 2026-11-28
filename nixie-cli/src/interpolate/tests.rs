//! `tests`: tests for `interpolate`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;

/// Guards [`test_temp_proof_log_is_cleaned_up`]'s before/after scan of
/// the OS temp directory against sibling tests in this module
/// concurrently creating their own (legitimately temporary)
/// `nixie-interpolate-*` scratch proof logs. `cargo test` runs unit
/// tests as threads within one process, so without this guard a
/// sibling's file could be created after the "before" snapshot and not
/// yet removed by the "after" snapshot, reading as a false leak that
/// isn't actually this test's. Ordinary interpolation tests take a
/// shared (read) lock via [`execute_interpolation_for_test`] -- still
/// fully concurrent with each other -- while the directory-scanning
/// test takes an exclusive (write) lock for its whole
/// before/execute/after window, so no sibling's scratch file can appear
/// or disappear mid-scan.
static TEMP_PROOF_LOG_SCAN_GUARD: std::sync::RwLock<()> = std::sync::RwLock::new(());

/// Test-only wrapper around [`execute_interpolation`] that holds
/// [`TEMP_PROOF_LOG_SCAN_GUARD`]'s read lock for the duration of the
/// call; every test below except the scan test itself must go through
/// this instead of calling `execute_interpolation` directly.
fn execute_interpolation_for_test(
    script: &str,
    format: InterpolateFormat,
    algorithm: Option<InterpolationAlgorithm>,
) -> String {
    let _guard = TEMP_PROOF_LOG_SCAN_GUARD
        .read()
        .expect("scan guard lock poisoned");
    execute_interpolation(script, format, algorithm)
}

#[test]
fn test_missing_partition_is_error() {
    let script = "(assert-partition A p)\n";
    let output = execute_interpolation_for_test(script, InterpolateFormat::Smtlib, None);
    assert!(output.starts_with("error"));
    assert!(output.contains("Both A and B partitions"));
}

#[test]
fn test_sat_conjunction_reports_sat_not_placeholder() {
    let script = r#"
            (declare-const p Bool)
            (declare-const q Bool)
            (assert-partition A p)
            (assert-partition B q)
        "#;
    let output = execute_interpolation_for_test(script, InterpolateFormat::Smtlib, None);
    assert!(output.starts_with("sat"));
    assert!(output.contains("no Craig interpolant exists"));
    assert!(!output.contains("(interpolant true)"));
}

#[test]
fn test_unsat_conjunction_is_honest_not_fabricated() {
    let script = r#"
            (declare-const p Bool)
            (assert-partition A p)
            (assert-partition B (not p))
        "#;
    let output = execute_interpolation_for_test(script, InterpolateFormat::Smtlib, None);
    assert!(output.starts_with("unsat"));
    // Must not silently claim a fabricated interpolant of "true" as
    // though it were a verified result.
    assert!(!output.contains("(interpolant true)"));
    assert!(output.contains("(error"));
}

#[test]
fn test_multiline_formula_is_parsed_whole() {
    // A formula spanning multiple lines must not be split into bogus
    // fragments by a naive line-based parser.
    let script = "(declare-const p Bool)\n(declare-const q Bool)\n\
                       (assert-partition A\n  (and p\n       q))\n\
                       (assert-partition B (not p))\n";
    let parsed = parse_interpolation_script(script);
    assert_eq!(parsed.a_assertions.len(), 1);
    assert_eq!(parsed.a_assertions[0], "(and p\n       q)");
    assert_eq!(parsed.b_assertions.len(), 1);
}

#[test]
fn test_undeclared_symbol_is_reported_as_error_not_unknown() {
    let script = "(assert-partition A p)\n(assert-partition B (not p))\n";
    let output = execute_interpolation_for_test(script, InterpolateFormat::Smtlib, None);
    // `p` was never declared, so this must be a parse/type error, not a
    // silently swallowed "unknown".
    assert!(output.starts_with("error"));
}

#[test]
fn test_algorithm_selection_is_recorded_in_json_stats() {
    let script = r#"
            (declare-const p Bool)
            (declare-const q Bool)
            (assert-partition A p)
            (assert-partition B q)
        "#;
    let output = execute_interpolation_for_test(
        script,
        InterpolateFormat::Json,
        Some(InterpolationAlgorithm::McMillan),
    );
    assert!(output.contains("McMillan"));
}

/// [`build_premise_tracker`] must register every A and B formula under a
/// real [`PremiseId`], with A and B premises kept in distinct partitions
/// -- this is the actual, no-longer-private premise API this module now
/// uses end-to-end.
#[test]
fn test_build_premise_tracker_registers_real_partitions() {
    let a = vec!["(> x 0)".to_string(), "(> y 0)".to_string()];
    let b = vec!["(< x 100)".to_string()];

    let (tracker, a_ids, b_ids) = build_premise_tracker(&a, &b);

    assert_eq!(a_ids.len(), 2);
    assert_eq!(b_ids.len(), 1);
    // No overlap between the two sides' premise IDs.
    for id in &a_ids {
        assert!(!b_ids.contains(id));
    }

    let partition = InterpolantPartition::new(a_ids.clone(), b_ids.clone());
    for id in &a_ids {
        assert!(partition.is_a_premise(*id));
        assert!(!partition.is_b_premise(*id));
    }
    for id in &b_ids {
        assert!(partition.is_b_premise(*id));
        assert!(!partition.is_a_premise(*id));
    }

    // The tracker resolves each original formula's text back to its
    // registered ID, exactly as `CraigInterpolator` looks axioms up.
    assert_eq!(tracker.get_id("(> x 0)"), Some(a_ids[0]));
    assert_eq!(tracker.get_id("(< x 100)"), Some(b_ids[0]));
    assert_eq!(tracker.get_id("(not registered anywhere)"), None);
}

/// The current honest-limitation message must name the *actual* remaining
/// gap (nixie-solver's proof log using synthetic per-clause labels instead
/// of real assertion text) rather than the now-fixed "premise module is
/// private" reason from before `premise` became public.
#[test]
fn test_unsat_error_names_current_limitation_not_stale_one() {
    let script = r#"
            (declare-const p Bool)
            (assert-partition A p)
            (assert-partition B (not p))
        "#;
    let output = execute_interpolation_for_test(script, InterpolateFormat::Smtlib, None);
    assert!(output.starts_with("unsat"));
    assert!(output.contains("input-clause"));
    assert!(!output.contains("private to nixie-proof"));
}

/// A completed interpolation attempt (honest-error path here, since
/// nixie-solver's proof log does not yet carry real assertion text) must
/// not leave its scratch binary proof log behind in the OS temp
/// directory.
#[test]
fn test_temp_proof_log_is_cleaned_up() {
    // Exclusive lock: no sibling test in this module may create or
    // remove its own `nixie-interpolate-*` scratch file while this scan
    // is in flight. See `TEMP_PROOF_LOG_SCAN_GUARD`.
    let _guard = TEMP_PROOF_LOG_SCAN_GUARD
        .write()
        .expect("scan guard lock poisoned");

    // `cargo test` runs a module's tests as threads of one process (the
    // lock above covers that world); `cargo nextest` runs EVERY test as
    // its own process, where a static lock guards nothing – a sibling
    // test process's scratch file could appear between the before and
    // after snapshots and read as a false leak. The scratch name embeds
    // the creating process's id, so the scan filters by OUR pid: other
    // processes' files are not ours to judge, whatever the runner.
    let own_prefix = format!("nixie-interpolate-{}-", std::process::id());
    let is_own = move |p: &std::path::PathBuf| {
        p.file_name()
            .and_then(|n| n.to_str())
            .is_some_and(|n| n.starts_with(&own_prefix))
    };

    let before: std::collections::HashSet<_> = std::fs::read_dir(std::env::temp_dir())
        .map(|entries| {
            entries
                .filter_map(|e| e.ok())
                .map(|e| e.path())
                .filter(|p| is_own(p))
                .collect()
        })
        .unwrap_or_default();

    let script = r#"
            (declare-const p Bool)
            (assert-partition A p)
            (assert-partition B (not p))
        "#;
    let _ = execute_interpolation(script, InterpolateFormat::Smtlib, None);

    let after: Vec<_> = std::fs::read_dir(std::env::temp_dir())
        .map(|entries| {
            entries
                .filter_map(|e| e.ok())
                .map(|e| e.path())
                .filter(|p| is_own(p))
                .filter(|p| !before.contains(p))
                .collect()
        })
        .unwrap_or_default();

    assert!(
        after.is_empty(),
        "interpolation left scratch proof log(s) behind: {after:?}"
    );
}
