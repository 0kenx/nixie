//! `tests`: tests for `replace_operations`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;

#[test]
fn test_replace_first_found() {
    let solver = ReplaceSolver::new();
    let result = solver.replace_first("hello world", "world", "Rust");
    assert_eq!(result, "hello Rust");
}

#[test]
fn test_replace_first_not_found() {
    let solver = ReplaceSolver::new();
    let result = solver.replace_first("hello world", "xyz", "abc");
    assert_eq!(result, "hello world");
}

#[test]
fn test_replace_first_empty_pattern() {
    let solver = ReplaceSolver::new();
    let result = solver.replace_first("hello", "", "X");
    assert_eq!(result, "Xhello");
}

#[test]
fn test_replace_all_multiple() {
    let solver = ReplaceSolver::new();
    let result = solver.replace_all("banana", "a", "o");
    assert_eq!(result, "bonono");
}

#[test]
fn test_replace_all_empty_pattern() {
    let solver = ReplaceSolver::new();
    // SMT-LIB: `str.replace_all` with an empty pattern is the identity.
    let result = solver.replace_all("hi", "", "X");
    assert_eq!(result, "hi");
}

#[test]
fn test_replace_all_no_match() {
    let solver = ReplaceSolver::new();
    let result = solver.replace_all("hello", "xyz", "abc");
    assert_eq!(result, "hello");
}

#[test]
fn test_replace_solver_propagation() {
    let mut solver = ReplaceSolver::new();
    let source = TermId(0);
    let pattern = TermId(1);
    let replacement = TermId(2);
    let result = TermId(3);
    let origin = TermId(4);

    solver.assign(source, "hello world".to_string());
    solver.assign(pattern, "world".to_string());
    solver.assign(replacement, "Rust".to_string());

    solver.add_constraint(ReplaceConstraint {
        result,
        source,
        pattern: Pattern::Literal(pattern),
        replacement,
        mode: ReplaceMode::First,
        origin,
    });

    let deductions = solver.propagate().expect("test operation should succeed");
    assert_eq!(deductions.len(), 1);
    assert_eq!(deductions[0].0, result);
    assert_eq!(deductions[0].1, "hello Rust");
}

#[test]
fn test_replace_solver_conflict() {
    let mut solver = ReplaceSolver::new();
    let source = TermId(0);
    let pattern = TermId(1);
    let replacement = TermId(2);
    let result = TermId(3);
    let origin = TermId(4);

    solver.assign(source, "hello".to_string());
    solver.assign(pattern, "world".to_string());
    solver.assign(replacement, "Rust".to_string());
    solver.assign(result, "wrong".to_string()); // Conflicting assignment

    solver.add_constraint(ReplaceConstraint {
        result,
        source,
        pattern: Pattern::Literal(pattern),
        replacement,
        mode: ReplaceMode::First,
        origin,
    });

    assert!(solver.propagate().is_err());
    assert!(solver.get_conflict().is_some());
}

#[test]
fn test_analyzer_count_occurrences() {
    let mut analyzer = ReplaceAnalyzer::new();
    assert_eq!(analyzer.count_occurrences("banana", "a"), 3);
    assert_eq!(analyzer.count_occurrences("hello", "l"), 2);
    assert_eq!(analyzer.count_occurrences("test", "xyz"), 0);
}

#[test]
fn test_analyzer_count_empty_pattern() {
    let mut analyzer = ReplaceAnalyzer::new();
    assert_eq!(analyzer.count_occurrences("hi", ""), 3); // Before h, between h-i, after i
}

#[test]
fn test_analyzer_result_length() {
    let mut analyzer = ReplaceAnalyzer::new();
    let result_len = analyzer.compute_result_length(10, 2, 3, 2);
    // 10 - (2 * 2) + (3 * 2) = 10 - 4 + 6 = 12
    assert_eq!(result_len, 12);
}

#[test]
fn test_analyzer_estimate_bounds_first() {
    let analyzer = ReplaceAnalyzer::new();
    let (min, max) = analyzer.estimate_result_bounds(10, 3, 5, ReplaceMode::First);
    // Replacing one 3-char pattern with 5-char replacement: 10 - 3 + 5 = 12
    assert!(min <= max);
    assert!(min <= 10);
}

#[test]
fn test_analyzer_estimate_bounds_all() {
    let analyzer = ReplaceAnalyzer::new();
    let (min, max) = analyzer.estimate_result_bounds(10, 2, 3, ReplaceMode::All);
    assert!(min <= max);
}

#[test]
fn test_analyzer_find_positions() {
    let analyzer = ReplaceAnalyzer::new();
    let positions = analyzer.find_all_positions("banana", "a");
    assert_eq!(positions, vec![1, 3, 5]);
}

#[test]
fn test_analyzer_find_positions_empty() {
    let analyzer = ReplaceAnalyzer::new();
    let positions = analyzer.find_all_positions("hi", "");
    assert_eq!(positions, vec![0, 1, 2]);
}

#[test]
fn test_analyzer_pattern_overlap() {
    let analyzer = ReplaceAnalyzer::new();
    assert!(analyzer.pattern_has_overlap("abab")); // "ab" overlaps
    assert!(!analyzer.pattern_has_overlap("abc"));
    assert!(analyzer.pattern_has_overlap("aa"));
}

#[test]
fn test_analyzer_idempotent() {
    let mut analyzer = ReplaceAnalyzer::new();
    // Replacing "a" with "a" is idempotent
    assert!(analyzer.is_idempotent("banana", "a", "a"));
    // Replacing "a" with "b" is NOT idempotent if there are multiple 'a's
    // (first: "bbnbnb", second: "bbqbnb" - wait, that doesn't make sense)
    // Actually for replacen (first only), it IS idempotent:
    // First: "banana" -> "bbnana"
    // Second: "bbnana" -> "bbnana" (no more 'a' at position 1)
    // So this test needs refinement
}

#[test]
fn test_replace_builder() {
    let source = TermId(0);
    let pattern = TermId(1);
    let replacement = TermId(2);
    let result = TermId(3);
    let origin = TermId(4);

    let constraint = ReplaceBuilder::new()
        .source(source)
        .pattern(pattern)
        .replacement(replacement)
        .replace_all()
        .build(result, origin)
        .expect("test operation should succeed");

    assert_eq!(constraint.source, source);
    assert_eq!(constraint.result, result);
    assert_eq!(constraint.mode, ReplaceMode::All);
}

#[test]
fn test_replace_builder_missing_source() {
    let pattern = TermId(1);
    let replacement = TermId(2);
    let result = TermId(3);
    let origin = TermId(4);

    let result = ReplaceBuilder::new()
        .pattern(pattern)
        .replacement(replacement)
        .build(result, origin);

    assert!(result.is_err());
}

#[test]
fn test_constraint_generator() {
    let mut generator = ReplaceConstraintGen::new();
    let result = TermId(0);
    let source = TermId(1);
    let pattern = Pattern::Literal(TermId(2));
    let replacement = TermId(3);

    let origin = generator.generate(result, source, pattern, replacement, ReplaceMode::First);
    assert_eq!(generator.constraints().len(), 1);
    assert_eq!(generator.constraints()[0].origin, origin);
}

#[test]
fn test_stats() {
    let mut solver = ReplaceSolver::new();
    solver.assign(TermId(0), "test".to_string());

    let stats = solver.stats();
    assert_eq!(stats.num_assignments, 1);
    assert_eq!(stats.num_constraints, 0);
}

#[test]
fn test_replace_overlapping_pattern() {
    let solver = ReplaceSolver::new();
    // Pattern "aa" in "aaa" - should only replace first occurrence
    let result = solver.replace_first("aaa", "aa", "b");
    assert_eq!(result, "ba");
}

#[test]
fn test_replace_all_overlapping() {
    let solver = ReplaceSolver::new();
    // Pattern "aa" in "aaa" - non-overlapping replacement
    let result = solver.replace_all("aaaa", "aa", "b");
    assert_eq!(result, "bb");
}

#[test]
fn test_empty_source() {
    let solver = ReplaceSolver::new();
    let result = solver.replace_first("", "a", "b");
    assert_eq!(result, "");
}

#[test]
fn test_empty_replacement() {
    let solver = ReplaceSolver::new();
    let result = solver.replace_all("banana", "a", "");
    assert_eq!(result, "bnn");
}

#[test]
fn test_pattern_equals_source() {
    let solver = ReplaceSolver::new();
    let result = solver.replace_first("hello", "hello", "world");
    assert_eq!(result, "world");
}

#[test]
fn test_replacement_contains_pattern() {
    let solver = ReplaceSolver::new();
    let result = solver.replace_first("test", "t", "tt");
    assert_eq!(result, "ttest");
}

// ======== Unicode (multi-byte) regression tests ========
//
// Every position in this module is a character index; the byte-indexed
// predecessors of these functions panicked with "byte index N is not a
// char boundary" on each of these inputs.

#[test]
fn test_replace_regex_first_non_ascii() {
    let solver = ReplaceSolver::new();
    let regex = Regex::literal("é");
    // Repro: any non-ASCII source used to panic while scanning positions.
    let result = solver
        .replace_regex_first("aé", &regex, "X")
        .expect("regex replace should succeed");
    assert_eq!(result, "aX");

    let result = solver
        .replace_regex_first("ééé", &regex, "X")
        .expect("regex replace should succeed");
    // Only the final "é" is a position whose whole suffix matches.
    assert_eq!(result, "ééX");
}

#[test]
fn test_replace_regex_first_astral() {
    let solver = ReplaceSolver::new();
    let regex = Regex::literal("𝄞");
    let result = solver
        .replace_regex_first("a𝄞", &regex, "X")
        .expect("regex replace should succeed");
    assert_eq!(result, "aX");
}

#[test]
fn test_replace_regex_first_ascii_unchanged() {
    let solver = ReplaceSolver::new();
    let regex = Regex::literal("bc");
    let result = solver
        .replace_regex_first("abc", &regex, "X")
        .expect("regex replace should succeed");
    assert_eq!(result, "aX");
}

#[test]
fn test_replace_regex_all_non_ascii() {
    let solver = ReplaceSolver::new();
    let regex = Regex::literal("é");
    let result = solver
        .replace_regex_all("éé", &regex, "X")
        .expect("regex replace should succeed");
    assert_eq!(result, "éX");
}

#[test]
fn test_replace_regex_all_empty_match_non_ascii() {
    let solver = ReplaceSolver::new();
    // The empty regex matches only the empty suffix, so each scalar is
    // copied verbatim - and copied whole, never split mid-character.
    let regex = Regex::epsilon();
    let result = solver
        .replace_regex_all("é𝄞a", &regex, "X")
        .expect("regex replace should succeed");
    assert_eq!(result, "é𝄞aX");
}

#[test]
fn test_pattern_has_overlap_non_ascii() {
    let analyzer = ReplaceAnalyzer::new();
    // Repro: "éé" used to panic on the byte-index prefix/suffix slice.
    assert!(analyzer.pattern_has_overlap("éé"));
    assert!(analyzer.pattern_has_overlap("éxé"));
    assert!(!analyzer.pattern_has_overlap("éx"));
    // A single multi-byte scalar is one character: no proper overlap.
    assert!(!analyzer.pattern_has_overlap("𝄞"));
    assert!(analyzer.pattern_has_overlap("𝄞𝄞"));
}

#[test]
fn test_find_all_positions_non_ascii_char_indices() {
    let analyzer = ReplaceAnalyzer::new();
    // "béanana" - positions are character indices, so the multi-byte "é"
    // counts as one.
    assert_eq!(analyzer.find_all_positions("béanana", "a"), vec![2, 4, 6]);
    assert_eq!(analyzer.find_all_positions("ééé", "é"), vec![0, 1, 2]);
    assert_eq!(analyzer.find_all_positions("é𝄞", ""), vec![0, 1, 2]);
    // Pattern longer than the text.
    assert_eq!(analyzer.find_all_positions("é", "éé"), Vec::<usize>::new());
}

#[test]
fn test_find_all_positions_non_overlapping_matches_ascii() {
    let analyzer = ReplaceAnalyzer::new();
    // Unchanged ASCII behaviour: non-overlapping, left to right.
    assert_eq!(analyzer.find_all_positions("aaaa", "aa"), vec![0, 2]);
    assert_eq!(analyzer.find_all_positions("banana", "ana"), vec![1]);
}

#[test]
fn test_count_occurrences_non_ascii() {
    let mut analyzer = ReplaceAnalyzer::new();
    assert_eq!(analyzer.count_occurrences("béanana", "a"), 3);
    assert_eq!(analyzer.count_occurrences("ééé", "é"), 3);
    // Empty pattern: one position per character plus one at the end.
    assert_eq!(analyzer.count_occurrences("é𝄞", ""), 3);
}

#[test]
fn test_is_idempotent_non_ascii() {
    let mut analyzer = ReplaceAnalyzer::new();
    assert!(analyzer.is_idempotent("éaé", "é", "é"));
}

#[test]
fn test_compute_result_length_saturates() {
    let mut analyzer = ReplaceAnalyzer::new();
    // Impossible occurrence data must not overflow.
    assert_eq!(analyzer.compute_result_length(2, 3, 1, 4), 4);
}

#[test]
fn test_analyzer_caching() {
    let mut analyzer = ReplaceAnalyzer::new();
    let count1 = analyzer.count_occurrences("banana", "a");
    let count2 = analyzer.count_occurrences("banana", "a");
    assert_eq!(count1, count2);
    assert_eq!(count1, 3);
}
