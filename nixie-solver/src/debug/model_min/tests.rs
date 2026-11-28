//! `tests`: tests for `model_min`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;

fn make_assignment(id: u32, name: &str, value: &str) -> ModelAssignment {
    ModelAssignment {
        var_id: id,
        name: name.to_string(),
        value: value.to_string(),
        is_bool: true,
    }
}

#[test]
fn test_empty_model() {
    let minimizer = ModelMinimizer::new();
    let result = minimizer.minimize_linear(|_| true);
    assert_eq!(result.essential_vars.len(), 0);
    assert_eq!(result.optional_vars.len(), 0);
    assert_eq!(result.total_vars(), 0);
}

#[test]
fn test_all_essential() {
    let mut minimizer = ModelMinimizer::new();
    minimizer.add_assignment(make_assignment(1, "x", "true"));
    minimizer.add_assignment(make_assignment(2, "y", "false"));

    // Both are essential: removing either makes it unsatisfying.
    let result = minimizer.minimize_linear(|assignments| assignments.len() >= 2);

    assert_eq!(result.essential_vars.len(), 2);
    assert_eq!(result.optional_vars.len(), 0);
}

#[test]
fn test_all_optional() {
    let mut minimizer = ModelMinimizer::new();
    minimizer.add_assignment(make_assignment(1, "x", "true"));
    minimizer.add_assignment(make_assignment(2, "y", "false"));
    minimizer.add_assignment(make_assignment(3, "z", "true"));

    // Always satisfying regardless of assignments.
    let result = minimizer.minimize_linear(|_| true);

    assert_eq!(result.essential_vars.len(), 0);
    assert_eq!(result.optional_vars.len(), 3);
    assert!((result.reduction_ratio() - 1.0).abs() < f64::EPSILON);
}

#[test]
fn test_mixed_essential_optional() {
    let mut minimizer = ModelMinimizer::new();
    minimizer.add_assignment(make_assignment(1, "x", "true"));
    minimizer.add_assignment(make_assignment(2, "y", "false"));
    minimizer.add_assignment(make_assignment(3, "z", "true"));

    // Only var 1 is essential: need at least one assignment with var_id=1.
    let result =
        minimizer.minimize_linear(|assignments| assignments.iter().any(|(id, _)| *id == 1));

    assert_eq!(result.essential_vars.len(), 1);
    assert_eq!(result.essential_vars[0].var_id, 1);
    assert_eq!(result.optional_vars.len(), 2);
}

#[test]
fn test_binary_minimization() {
    let mut minimizer = ModelMinimizer::new();
    for i in 0..8 {
        minimizer.add_assignment(make_assignment(i, &format!("v{}", i), "true"));
    }

    // Only vars 0 and 4 are essential.
    let result = minimizer.minimize_binary(|assignments| {
        let has_0 = assignments.iter().any(|(id, _)| *id == 0);
        let has_4 = assignments.iter().any(|(id, _)| *id == 4);
        has_0 && has_4
    });

    // Essential set should contain vars 0 and 4.
    let essential_ids: Vec<u32> = result.essential_vars.iter().map(|v| v.var_id).collect();
    assert!(essential_ids.contains(&0), "var 0 should be essential");
    assert!(essential_ids.contains(&4), "var 4 should be essential");
}

#[test]
fn test_model_min_result_format() {
    let result = ModelMinResult {
        essential_vars: vec![make_assignment(1, "x", "true")],
        optional_vars: vec![
            make_assignment(2, "y", "false"),
            make_assignment(3, "z", "true"),
        ],
        stats: MinStats {
            checks_performed: 5,
            removals_attempted: 3,
            successful_removals: 2,
        },
    };

    let text = result.format();
    assert!(text.contains("Model Minimization Result"));
    assert!(text.contains("Original model size: 3"));
    assert!(text.contains("Essential variables:  1"));
    assert!(text.contains("Optional variables:   2"));
    assert!(text.contains("x = true"));
    assert!(text.contains("y = false (removable)"));
}

/// Semantic pin for the recursive -> iterative conversion of
/// `binary_search_minimal`: the *exact* essential set, optional set and
/// check counts produced by the original recursion on a hand-checked
/// input.
#[test]
fn test_binary_minimization_exact_semantics_pin() {
    let mut minimizer = ModelMinimizer::new();
    for i in 0..8 {
        minimizer.add_assignment(make_assignment(i, &format!("v{}", i), "true"));
    }

    // Every variable is required: this drives the `both halves are needed`
    // arm at every internal node, i.e. the one arm that had a resume point
    // in the middle of the old recursion.
    let result = minimizer.minimize_binary(|assignments| assignments.len() == 8);

    let mut essential_ids: Vec<u32> = result.essential_vars.iter().map(|v| v.var_id).collect();
    essential_ids.sort_unstable();
    assert_eq!(essential_ids, vec![0, 1, 2, 3, 4, 5, 6, 7]);
    assert!(result.optional_vars.is_empty());
    assert_eq!(result.stats.checks_performed, 22);
    assert_eq!(result.stats.removals_attempted, 8);
    assert_eq!(result.stats.successful_removals, 0);
}

/// Semantic pin for the mixed case (one half sufficient at the root).
#[test]
fn test_binary_minimization_left_half_sufficient_pin() {
    let mut minimizer = ModelMinimizer::new();
    for i in 0..8 {
        minimizer.add_assignment(make_assignment(i, &format!("v{}", i), "true"));
    }

    // Only var 0 matters, and it sits in the left half at every level.
    let result = minimizer.minimize_binary(|a| a.iter().any(|(id, _)| *id == 0));

    let essential_ids: Vec<u32> = result.essential_vars.iter().map(|v| v.var_id).collect();
    assert_eq!(essential_ids, vec![0]);
    assert_eq!(result.optional_vars.len(), 7);
    assert_eq!(result.stats.checks_performed, 4);
    assert_eq!(result.stats.removals_attempted, 1);
    assert_eq!(result.stats.successful_removals, 4 + 2 + 1);
}

/// The converted walk must return rather than overflow the native stack.
///
/// Honest scaling note: unlike a term walk, this driver's *nesting depth*
/// is logarithmic in the input (each frame halves its index range), so a
/// 50 000-level nesting is not constructible here at all – 2^50000
/// assignments do not fit in memory. The deepest tree an input of `n`
/// assignments can produce is `log2(n)` levels, and it is produced by
/// forcing the two-way `both halves are needed` arm at every node, which
/// is exactly what this test does. The input is sized so the O(n^2) subset
/// rebuilding stays fast, and it runs on a deliberately small 1 MiB stack
/// so that a regression back to recursion would have to fit its whole
/// tree there.
///
/// The stack stays at 1 MiB, unlike the crate's other deep-nesting tests
/// that were scaled down to 128 KiB together with their depths: this one
/// nests only `log2(1024) = 10` levels, so there is no stack/depth ratio
/// to preserve and nothing quadratic to shrink.
#[cfg(feature = "std")]
#[test]
fn test_binary_minimization_returns_on_small_stack() {
    const N: u32 = 1024;
    let handle = std::thread::Builder::new()
        .stack_size(1 << 20)
        .spawn(|| {
            let mut minimizer = ModelMinimizer::new();
            minimizer.set_max_checks(u64::MAX);
            for i in 0..N {
                minimizer.add_assignment(make_assignment(i, &format!("v{}", i), "true"));
            }
            // Every variable required => the two-way arm fires at every
            // internal node, giving the deepest tree this input admits.
            let result = minimizer.minimize_binary(|a| a.len() >= N as usize);
            (result.total_vars(), result.essential_vars.len())
        })
        .expect("spawn minimization thread");

    let (total, essential) = handle.join().expect("minimization thread panicked");
    assert_eq!(total, N as usize);
    assert_eq!(essential, N as usize);
}

#[test]
fn test_max_checks_limit() {
    let mut minimizer = ModelMinimizer::new();
    minimizer.set_max_checks(2);

    for i in 0..10 {
        minimizer.add_assignment(make_assignment(i, &format!("v{}", i), "true"));
    }

    let result = minimizer.minimize_linear(|_| true);

    // Should stop after max_checks.
    assert!(result.stats.checks_performed <= 2);
    // Remaining should be marked essential (budget exceeded).
    assert!(result.essential_vars.len() + result.optional_vars.len() == 10);
}
