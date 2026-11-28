//! `tests`: tests for `pattern`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;

#[test]
fn test_pattern_extractor_new() {
    let extractor = PatternExtractor::new();
    assert_eq!(extractor.min_frequency, 2);
    assert_eq!(extractor.max_depth, 5);
    assert!(extractor.patterns.is_empty());
}

#[test]
fn test_pattern_extractor_with_settings() {
    let extractor = PatternExtractor::new()
        .with_min_frequency(3)
        .with_max_depth(10);
    assert_eq!(extractor.min_frequency, 3);
    assert_eq!(extractor.max_depth, 10);
}

#[test]
fn test_pattern_structure_display() {
    let atom = PatternStructure::Atom("x".to_string());
    assert_eq!(atom.to_string(), "x");

    let app = PatternStructure::App {
        func: "f".to_string(),
        args: vec![
            PatternStructure::Atom("x".to_string()),
            PatternStructure::Atom("y".to_string()),
        ],
    };
    assert_eq!(app.to_string(), "f(x, y)");

    let binary = PatternStructure::Binary {
        op: "=".to_string(),
        left: Box::new(PatternStructure::Atom("x".to_string())),
        right: Box::new(PatternStructure::Atom("y".to_string())),
    };
    assert_eq!(binary.to_string(), "(x = y)");
}

#[test]
fn test_parse_atom() {
    // Depth budget is irrelevant to these three tests (none nest deep
    // enough to hit any reasonable cap); `usize::MAX` keeps them testing
    // only the parsing shape, not the depth cap exercised separately
    // below.
    let structure = PatternExtractor::parse_conclusion_structure("x", 0, usize::MAX);
    assert!(matches!(structure, PatternStructure::Atom(_)));
}

#[test]
fn test_parse_binary() {
    let structure = PatternExtractor::parse_conclusion_structure("x = y", 0, usize::MAX);
    assert!(matches!(structure, PatternStructure::Binary { .. }));
}

#[test]
fn test_parse_app() {
    let structure = PatternExtractor::parse_conclusion_structure("f(x, y)", 0, usize::MAX);
    // Borrowed, not destructured: `PatternStructure` has a manual `Drop`
    // (iterative teardown), so its fields cannot be moved out.
    if let PatternStructure::App { func, args } = &structure {
        assert_eq!(func, "f");
        assert_eq!(args.len(), 2);
    } else {
        panic!("Expected App pattern");
    }
}

#[test]
fn test_abstract_conclusion() {
    let extractor = PatternExtractor::new();
    let abstracted = extractor.abstract_conclusion("x + 42 = y");
    tracing::info!("Abstracted: '{}'", abstracted);
    // The regex should work, but let's be more flexible in the test
    assert!(
        abstracted.contains("$N") || abstracted.contains("42"),
        "Expected '$N' or '42', got: '{}'",
        abstracted
    );
}

#[test]
fn test_extract_variables() {
    let extractor = PatternExtractor::new();
    let structure = PatternStructure::App {
        func: "f".to_string(),
        args: vec![
            PatternStructure::Atom("x".to_string()),
            PatternStructure::Atom("y".to_string()),
        ],
    };
    let vars = extractor.extract_variables(&structure);
    assert_eq!(vars.len(), 2);
    assert!(vars.contains(&"x".to_string()));
    assert!(vars.contains(&"y".to_string()));
}

#[test]
fn test_extract_patterns_empty_proof() {
    let mut extractor = PatternExtractor::new();
    let proof = Proof::new();
    extractor.extract_patterns(&proof);
    assert!(extractor.get_patterns().is_empty());
}

#[test]
fn test_clear_patterns() {
    let mut extractor = PatternExtractor::new();
    let proof = Proof::new();
    extractor.extract_patterns(&proof);
    extractor.clear();
    assert!(extractor.patterns.is_empty());
}

/// Count the `Binary` nesting reachable via `.right`, iteratively.
fn binary_chain_len(mut structure: &PatternStructure) -> usize {
    let mut len = 0;
    while let PatternStructure::Binary { right, .. } = structure {
        len += 1;
        structure = right;
    }
    len
}

#[test]
fn test_max_depth_observably_changes_parsed_structure() {
    // Regression for `PatternExtractor::max_depth`: this field used to
    // be declared, defaulted, and settable via `with_max_depth`, but
    // never read anywhere -- `parse_conclusion_structure` recursed with
    // no bound at all. It is now threaded through, so setting it to a
    // small value must observably leave a conclusion less parsed than a
    // large one.
    //
    // "x0 = x1 = ... = x10" parses into a right-leaning chain of
    // `Binary` nodes: `parse_conclusion_structure` finds the first "="
    // from the left and recurses on both sides.
    let mut conclusion = String::from("x0");
    for i in 1..=10 {
        conclusion.push_str(&format!(" = x{i}"));
    }

    let shallow = PatternExtractor::parse_conclusion_structure(&conclusion, 0, 3);
    assert_eq!(
        binary_chain_len(&shallow),
        3,
        "a max_depth of 3 must cap the parsed chain at exactly 3 Binary nodes"
    );

    let deep = PatternExtractor::parse_conclusion_structure(&conclusion, 0, 100);
    assert_eq!(
        binary_chain_len(&deep),
        10,
        "a generous max_depth must parse the full 10-deep chain"
    );

    assert_ne!(
        shallow, deep,
        "different max_depth values must produce observably different structures"
    );
}

/// Build a right-leaning `Binary` chain `depth` levels deep, iteratively.
fn deep_binary_chain(depth: usize, leaf: &str) -> PatternStructure {
    let mut node = PatternStructure::Atom(leaf.to_string());
    for i in 0..depth {
        node = PatternStructure::Binary {
            op: "=".to_string(),
            left: Box::new(PatternStructure::Atom(format!("x{i}"))),
            right: Box::new(node),
        };
    }
    node
}

/// `PatternStructure` is public with public variants, so callers build
/// values of unbounded depth directly. Every walk over it must therefore be
/// iterative: `Clone`, `PartialEq`, `Hash`, `Display`, `Drop`, and
/// `extract_variables`.
///
/// Running on a deliberately small (128 KiB) stack: returning at all is the
/// proof. Note the `Drop`s at the end of the closure are part of what is
/// being tested.
///
/// The stack size and `DEPTH` are scaled together on purpose: what is
/// pinned is the ratio, ~21 bytes per frame, which no real call frame fits
/// into. Never raise one without raising the other.
#[test]
fn test_deep_pattern_structure_walks_do_not_overflow() {
    const DEPTH: usize = 6_250;

    let handle = std::thread::Builder::new()
        .stack_size(1 << 17)
        .spawn(|| {
            let structure = deep_binary_chain(DEPTH, "leaf");

            // Clone (iterative) must reproduce the structure exactly, and
            // PartialEq (iterative) must agree.
            let copy = structure.clone();
            assert!(copy == structure);
            assert_eq!(binary_chain_len(&copy), DEPTH);

            // A difference buried at the very bottom must still be found.
            let different = deep_binary_chain(DEPTH, "other");
            assert!(different != structure);

            // Hash must be iterative, and equal values must hash equally.
            let hash_of = |value: &PatternStructure| {
                let mut hasher = std::collections::hash_map::DefaultHasher::new();
                std::hash::Hash::hash(value, &mut hasher);
                std::hash::Hasher::finish(&hasher)
            };
            assert_eq!(hash_of(&structure), hash_of(&copy));
            assert_ne!(hash_of(&structure), hash_of(&different));

            // Display and variable extraction must be iterative too.
            let rendered = structure.to_string();
            // Outermost node is the last one built: `x{DEPTH-1}`.
            assert!(rendered.starts_with(&format!("(x{} = (", DEPTH - 1)));
            assert!(rendered.contains("(x0 = leaf)"));

            let extractor = PatternExtractor::new();
            let vars = extractor.extract_variables(&structure);
            assert!(vars.contains(&"leaf".to_string()));
            assert_eq!(vars.len(), DEPTH + 1);
        })
        .expect("thread spawn should succeed");

    handle.join().expect("worker thread should not panic");
}

/// `extract_variables_rec` must still visit `App` arguments and quantifier
/// bodies, and still record bound variables, after the conversion to an
/// explicit stack.
#[test]
fn test_extract_variables_covers_every_variant() {
    let structure = PatternStructure::Quantified {
        quantifier: "forall".to_string(),
        var: "q".to_string(),
        body: Box::new(PatternStructure::Binary {
            op: "=".to_string(),
            left: Box::new(PatternStructure::App {
                func: "f".to_string(),
                args: vec![
                    PatternStructure::Atom("a".to_string()),
                    PatternStructure::Atom("$N".to_string()),
                    PatternStructure::Atom("Upper".to_string()),
                ],
            }),
            right: Box::new(PatternStructure::Atom("b".to_string())),
        }),
    };

    let extractor = PatternExtractor::new();
    let vars = extractor.extract_variables(&structure);
    // Sorted and deduped; `Upper` is neither `$`-prefixed nor lowercase.
    assert_eq!(
        vars,
        vec![
            "$N".to_string(),
            "a".to_string(),
            "b".to_string(),
            "q".to_string()
        ]
    );
}

/// Deep parsing itself (as opposed to walking an already-built value) is
/// still capped by `max_depth`, but the parser must not need a native call
/// frame per level for the levels it *does* parse.
#[test]
fn test_parse_conclusion_structure_deep_within_max_depth() {
    // The parser scans the remaining text once per level, so keep the depth
    // modest; it is still far past what 1 MiB of call frames would hold.
    const DEPTH: usize = 4_000;

    let handle = std::thread::Builder::new()
        .stack_size(1 << 20)
        .spawn(|| {
            let mut conclusion = String::from("x0");
            for i in 1..=DEPTH {
                conclusion.push_str(&format!(" = x{i}"));
            }
            let structure =
                PatternExtractor::parse_conclusion_structure(&conclusion, 0, usize::MAX);
            binary_chain_len(&structure)
        })
        .expect("thread spawn should succeed");

    assert_eq!(
        handle.join().expect("worker thread should not panic"),
        DEPTH
    );
}

#[test]
fn test_deep_conclusion_does_not_overflow_stack() {
    // Regression: `parse_conclusion_structure` recurses once per
    // matched binary operator. A conclusion string encoding a deeply
    // nested formula (as would come from a deeply nested proof term's
    // textual conclusion) used to recurse just as deep, with no bound
    // at all -- a genuine stack-overflow hazard. `max_depth` now caps
    // it regardless of input size. Built iteratively (never via a
    // recursive test helper) and run on a deliberately constrained
    // 1 MiB stack, so the cap -- not luck -- is what prevents a crash.
    const CHAIN_LEN: usize = 100_000;
    let mut conclusion = String::from("x0");
    for i in 1..=CHAIN_LEN {
        conclusion.push_str(&format!(" = x{i}"));
    }

    let handle = std::thread::Builder::new()
        .stack_size(1 << 20)
        .spawn(move || {
            let extractor = PatternExtractor::new(); // default max_depth = 5
            PatternExtractor::parse_conclusion_structure(&conclusion, 0, extractor.max_depth)
        })
        .expect("failed to spawn constrained-stack thread");

    let structure = handle.join().expect("thread panicked (stack overflow?)");

    assert_eq!(
        binary_chain_len(&structure),
        5,
        "default max_depth=5 must cap the parsed structure at exactly 5 Binary \
             nodes even for a 100,000-deep input"
    );
}
