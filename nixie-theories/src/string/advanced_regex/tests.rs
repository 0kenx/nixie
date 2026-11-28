//! `tests`: tests for `advanced_regex`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;

/// The stack the small-stack regressions below run on: a scaled-down model
/// of an embedder's worker thread.
///
/// This constant and [`DEEP_NESTING`] are scaled **together**, and only
/// their ratio -- about 21 bytes of stack per nesting level -- decides what
/// those tests detect. A recursive walk needs tens of bytes per frame at
/// the very least, so it still overflows; an iterative one uses O(1) native
/// stack, so it still returns. Never raise one without the other.
const WORKER_STACK: usize = 1 << 17;

/// Nesting depth paired with [`WORKER_STACK`].
const DEEP_NESTING: usize = 6_250;

/// Build `Group(Group(... Char(c) ...))` nested `depth` levels deep.
fn nested_groups(depth: usize, c: char) -> AdvancedRegex {
    let mut regex = AdvancedRegex::Char(c);
    for _ in 0..depth {
        regex = AdvancedRegex::Group(Box::new(regex));
    }
    regex
}

#[test]
fn test_match_deeply_nested_pattern_small_stack() {
    // `match_regex` used to recurse once per nesting level of a
    // caller-supplied pattern, and its return type is a bare `bool` -- a
    // depth cap could only report "no match" for a pattern that matches.
    // Run on a deliberately small (128 KiB) stack: a stack overflow aborts
    // the process, so "the thread returned at all" is part of the
    // assertion. Dropping the pattern afterwards exercises the iterative
    // `Drop`, and formatting it exercises the iterative `Display`.
    let handle = std::thread::Builder::new()
        .stack_size(WORKER_STACK)
        .spawn(|| {
            let depth = DEEP_NESTING;

            let rendered = nested_groups(depth, 'a').to_string();
            assert!(rendered.starts_with("(?:(?:"));
            assert!(rendered.ends_with("))"));
            assert_eq!(rendered.matches('a').count(), 1);

            let matcher = RegexMatcher::new(nested_groups(depth, 'a'));
            assert!(matcher.is_match("a"));
            assert!(!matcher.is_match("b"));
        })
        .expect("spawning a thread with an explicit stack size must succeed");
    handle
        .join()
        .expect("a deeply nested regex must not overflow a 128 KiB stack");
}

#[test]
fn test_deeply_nested_pattern_drop_small_stack() {
    // Compiler-generated drop glue recurses once per level; the explicit
    // `Drop` dismantles the tree with a worklist instead.
    let handle = std::thread::Builder::new()
        .stack_size(WORKER_STACK)
        .spawn(|| {
            let regex = AdvancedRegex::Alt(vec![
                nested_groups(DEEP_NESTING, 'a'),
                AdvancedRegex::Star(Box::new(nested_groups(DEEP_NESTING, 'b'))),
            ]);
            drop(regex);
        })
        .expect("spawning a thread with an explicit stack size must succeed");
    handle
        .join()
        .expect("dropping a deeply nested regex must not overflow a 128 KiB stack");
}

#[test]
fn test_conditional_lookahead_condition_does_not_leak_state() {
    // Semantic pin for the machine's temp-state handling: the conditional's
    // look-ahead runs on a throwaway copy, so the branch it selects starts
    // from the outer position and sees no captures from the condition.
    let regex = AdvancedRegex::Conditional {
        condition: Condition::Lookahead(Box::new(AdvancedRegex::Char('a'))),
        yes_branch: Box::new(AdvancedRegex::Concat(vec![
            AdvancedRegex::Char('a'),
            AdvancedRegex::Char('b'),
        ])),
        no_branch: Some(Box::new(AdvancedRegex::Char('z'))),
    };
    let matcher = RegexMatcher::new(regex);
    assert!(matcher.is_match("ab"));
    assert!(!matcher.is_match("b"));

    let no_branch_only = RegexMatcher::new(AdvancedRegex::Conditional {
        condition: Condition::GroupExists(1),
        yes_branch: Box::new(AdvancedRegex::Char('a')),
        no_branch: Some(Box::new(AdvancedRegex::Char('z'))),
    });
    assert!(no_branch_only.is_match("z"));
}

#[test]
fn test_repeat_range_reversed_bounds_still_matches_minimum() {
    // `{5,2}` is writable; the optional-repetition count saturates to zero
    // instead of wrapping, and the mandatory five still have to match.
    let regex = AdvancedRegex::RepeatRange(Box::new(AdvancedRegex::Char('a')), 5, Some(2));
    let matcher = RegexMatcher::new(regex);
    assert!(matcher.is_match("aaaaa"));
    assert!(!matcher.is_match("aaa"));
}

#[test]
fn test_star_over_empty_matching_body_terminates() {
    // `(x{0})*` matches the empty string forever; the greedy loop stops as
    // soon as an iteration consumes nothing.
    let regex = AdvancedRegex::Star(Box::new(AdvancedRegex::Repeat(
        Box::new(AdvancedRegex::Char('x')),
        0,
    )));
    let matcher = RegexMatcher::new(regex);
    assert!(matcher.is_match(""));
}

#[test]
fn test_repeat_range_unbounded_over_empty_matching_body_terminates() {
    // `{0,}` (an unbounded `max`) sets the optional-repetition count to
    // `usize::MAX`; a body that matches the empty string used to loop
    // that many times instead of failing or advancing. The same
    // empty-progress guard the greedy `Star` loop already has now applies
    // to the `RepeatRange` "extra" phase too, so this must terminate
    // (and still report a match, since zero-width repetition adds
    // nothing either way).
    let empty_body = AdvancedRegex::Repeat(Box::new(AdvancedRegex::Char('x')), 0);
    let regex = AdvancedRegex::RepeatRange(Box::new(empty_body), 0, None);
    let matcher = RegexMatcher::new(regex);
    assert!(matcher.is_match(""));

    // Same shape via `Star` of an empty literal, and with a non-empty
    // mandatory minimum in front of the unbounded optional phase.
    let star_empty = AdvancedRegex::Star(Box::new(AdvancedRegex::Repeat(
        Box::new(AdvancedRegex::Char('y')),
        0,
    )));
    let with_min = AdvancedRegex::RepeatRange(Box::new(star_empty), 2, None);
    let matcher = RegexMatcher::new(AdvancedRegex::Concat(vec![
        AdvancedRegex::Char('a'),
        AdvancedRegex::Char('a'),
        with_min,
    ]));
    assert!(matcher.is_match("aa"));
}

#[test]
fn test_deep_clone_eq_and_drop_small_stack() {
    // The derived recursive `Clone`/`PartialEq` were the last remaining
    // native-stack walks over this type once `Drop` was made iterative;
    // both would overflow on a pattern deep enough to build. Run on a
    // deliberately small (128 KiB) stack: a stack overflow aborts the
    // process, so "the thread returned at all" is part of the assertion.
    let handle = std::thread::Builder::new()
        .stack_size(WORKER_STACK)
        .spawn(|| {
            let depth = DEEP_NESTING;
            let regex = nested_groups(depth, 'a');
            let cloned = regex.clone();

            assert_eq!(regex, cloned);

            drop(regex);
            drop(cloned);
        })
        .expect("spawning a thread with an explicit stack size must succeed");
    handle.join().expect(
        "cloning, comparing and dropping a deeply nested pattern must not overflow a 128 KiB stack",
    );
}

#[test]
fn test_char_class_digit() {
    let cls = CharacterClass::digit();
    assert!(cls.matches('0'));
    assert!(cls.matches('9'));
    assert!(!cls.matches('a'));
}

#[test]
fn test_char_class_word() {
    let cls = CharacterClass::word();
    assert!(cls.matches('a'));
    assert!(cls.matches('Z'));
    assert!(cls.matches('0'));
    assert!(cls.matches('_'));
    assert!(!cls.matches(' '));
}

#[test]
fn test_char_class_negation() {
    let cls = CharacterClass::digit().negate();
    assert!(!cls.matches('5'));
    assert!(cls.matches('a'));
}

#[test]
fn test_simple_char_match() {
    let regex = AdvancedRegex::Char('a');
    let matcher = RegexMatcher::new(regex);
    assert!(matcher.is_match("a"));
    assert!(!matcher.is_match("b"));
}

#[test]
fn test_concat_match() {
    let regex = AdvancedRegex::Concat(vec![
        AdvancedRegex::Char('a'),
        AdvancedRegex::Char('b'),
        AdvancedRegex::Char('c'),
    ]);
    let matcher = RegexMatcher::new(regex);
    assert!(matcher.is_match("abc"));
    assert!(!matcher.is_match("ab"));
}

#[test]
fn test_alt_match() {
    let regex = AdvancedRegex::Alt(vec![AdvancedRegex::Char('a'), AdvancedRegex::Char('b')]);
    let matcher = RegexMatcher::new(regex);
    assert!(matcher.is_match("a"));
    assert!(matcher.is_match("b"));
    assert!(!matcher.is_match("c"));
}

#[test]
fn test_star_match() {
    let regex = AdvancedRegex::Star(Box::new(AdvancedRegex::Char('a')));
    let matcher = RegexMatcher::new(regex);
    assert!(matcher.is_match(""));
    assert!(matcher.is_match("a"));
    assert!(matcher.is_match("aaa"));
}

#[test]
fn test_plus_match() {
    let regex = AdvancedRegex::Plus(Box::new(AdvancedRegex::Char('a')));
    let matcher = RegexMatcher::new(regex);
    assert!(!matcher.is_match(""));
    assert!(matcher.is_match("a"));
    assert!(matcher.is_match("aaa"));
}

#[test]
fn test_optional_match() {
    let regex = AdvancedRegex::Optional(Box::new(AdvancedRegex::Char('a')));
    let matcher = RegexMatcher::new(regex);
    assert!(matcher.is_match(""));
    assert!(matcher.is_match("a"));
}

#[test]
fn test_capture_group() {
    let regex = AdvancedRegex::Capture(
        Box::new(AdvancedRegex::Concat(vec![
            AdvancedRegex::Char('a'),
            AdvancedRegex::Char('b'),
        ])),
        CaptureGroup::numbered(1),
    );
    let matcher = RegexMatcher::new(regex);
    let m = matcher.find("ab").expect("should match");
    assert_eq!(m.get(0), Some("ab"));
    assert_eq!(m.get(1), Some("ab"));
}

#[test]
fn test_named_capture() {
    let regex = AdvancedRegex::Capture(
        Box::new(AdvancedRegex::Char('x')),
        CaptureGroup::named(1, "test".to_string()),
    );
    let matcher = RegexMatcher::new(regex);
    let m = matcher.find("x").expect("should match");
    assert_eq!(m.name("test"), Some("x"));
}

#[test]
fn test_backreference() {
    let regex = AdvancedRegex::Concat(vec![
        AdvancedRegex::Capture(
            Box::new(AdvancedRegex::Char('a')),
            CaptureGroup::numbered(1),
        ),
        AdvancedRegex::Backref(1),
    ]);
    let matcher = RegexMatcher::new(regex);
    assert!(matcher.is_match("aa"));
    assert!(!matcher.is_match("ab"));
}

#[test]
fn test_lookahead_positive() {
    let regex = AdvancedRegex::Concat(vec![
        AdvancedRegex::Char('a'),
        AdvancedRegex::LookaheadPos(Box::new(AdvancedRegex::Char('b'))),
    ]);
    let matcher = RegexMatcher::new(regex);
    let m = matcher.find("ab");
    assert!(m.is_some());
    let m = m.expect("matched");
    assert_eq!(m.text, "a"); // Lookahead doesn't consume
}

#[test]
fn test_lookahead_negative() {
    let regex = AdvancedRegex::Concat(vec![
        AdvancedRegex::Char('a'),
        AdvancedRegex::LookaheadNeg(Box::new(AdvancedRegex::Char('b'))),
    ]);
    let matcher = RegexMatcher::new(regex);
    assert!(!matcher.is_match("ab"));
    assert!(matcher.is_match("ac"));
}

#[test]
fn test_word_boundary() {
    let regex = AdvancedRegex::Concat(vec![
        AdvancedRegex::WordBoundary,
        AdvancedRegex::Char('a'),
        AdvancedRegex::WordBoundary,
    ]);
    let matcher = RegexMatcher::new(regex);
    assert!(matcher.find("a").is_some());
    assert!(matcher.find(" a ").is_some());
}

#[test]
fn test_start_anchor() {
    let regex = AdvancedRegex::Concat(vec![AdvancedRegex::StartAnchor, AdvancedRegex::Char('a')]);
    let matcher = RegexMatcher::new(regex);
    assert!(matcher.is_match("a"));
    assert!(matcher.is_match("abc"));
}

#[test]
fn test_end_anchor() {
    let regex = AdvancedRegex::Concat(vec![AdvancedRegex::Char('a'), AdvancedRegex::EndAnchor]);
    let matcher = RegexMatcher::new(regex);
    assert!(matcher.is_match("a"));
}

#[test]
fn test_repeat_exact() {
    let regex = AdvancedRegex::Repeat(Box::new(AdvancedRegex::Char('a')), 3);
    let matcher = RegexMatcher::new(regex);
    assert!(!matcher.is_match("aa"));
    assert!(matcher.is_match("aaa"));
    assert!(!matcher.is_match("aaaa"));
}

#[test]
fn test_repeat_range() {
    let regex = AdvancedRegex::RepeatRange(Box::new(AdvancedRegex::Char('a')), 2, Some(4));
    let matcher = RegexMatcher::new(regex);
    assert!(!matcher.is_match("a"));
    assert!(matcher.is_match("aa"));
    assert!(matcher.is_match("aaa"));
    assert!(matcher.is_match("aaaa"));
}

#[test]
fn test_unicode_category() {
    let prop = UnicodeProperty::Category(UnicodeCategory::Letter);
    assert!(prop.matches('a'));
    assert!(prop.matches('Z'));
    assert!(!prop.matches('1'));
}

#[test]
fn test_unicode_script() {
    assert!(UnicodeScript::Latin.contains('a'));
    assert!(UnicodeScript::Greek.contains('α'));
    assert!(UnicodeScript::Cyrillic.contains('Б'));
}

#[test]
fn test_binary_property() {
    assert!(BinaryProperty::Alphabetic.matches('a'));
    assert!(BinaryProperty::Lowercase.matches('a'));
    assert!(!BinaryProperty::Lowercase.matches('A'));
}

#[test]
fn test_regex_builder() {
    let regex = RegexBuilder::new()
        .start_anchor()
        .literal("hello")
        .end_anchor()
        .build();

    let matcher = RegexMatcher::new(regex);
    assert!(matcher.is_match("hello"));
    assert!(!matcher.is_match("hello world"));
}

#[test]
fn test_find_all() {
    let regex = AdvancedRegex::Char('a');
    let matcher = RegexMatcher::new(regex);
    let matches = matcher.find_all("banana");
    assert_eq!(matches.len(), 3);
}

#[test]
fn test_any_char() {
    let regex = AdvancedRegex::AnyChar;
    let matcher = RegexMatcher::new(regex);
    assert!(matcher.is_match("a"));
    assert!(matcher.is_match("1"));
    assert!(matcher.is_match("!"));
    assert!(!matcher.is_match(""));
}

#[test]
fn test_display() {
    let regex = AdvancedRegex::Star(Box::new(AdvancedRegex::Char('a')));
    assert_eq!(format!("{}", regex), "(a)*");
}
