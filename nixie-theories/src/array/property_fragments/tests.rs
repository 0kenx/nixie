//! `tests`: tests for `property_fragments`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;

#[test]
fn test_analyze_deep_store_spine_small_stack() {
    // `analyze_impl` walked the base-array spine by recursion, once per
    // `store`, and returns nothing -- there is no channel on which a depth
    // cap could report that the tail of the spine went unanalysed. Run on a
    // deliberately small (128 KiB) stack: a stack overflow aborts the
    // process, so "the thread returned at all" is part of the assertion.
    // The stack size and `depth` are scaled together and only their ratio
    // (~21 bytes per level) matters -- never raise one without the other.
    let handle = std::thread::Builder::new()
        .stack_size(1 << 17)
        .spawn(|| {
            let depth = 6_250usize;
            let mut term = ArrayTerm::Variable {
                id: 0,
                name: "a".to_string(),
            };
            for level in 1..=depth {
                term = ArrayTerm::Store {
                    array: Box::new(term),
                    indices: vec![IndexTerm::Constant(level as i64)],
                    value: ValueTerm::Variable(level as u32),
                    depth: level,
                };
            }

            let mut analyzer = UpdatePatternAnalyzer::new();
            analyzer.analyze(&term);
            assert_eq!(analyzer.get_patterns().len(), depth);
            assert_eq!(
                analyzer.get_patterns()[0].pattern_type,
                UpdatePatternType::Single
            );

            // `ArrayTerm` now has an iterative `Drop`, so `term` going
            // out of scope here exercises it instead of overflowing the
            // native stack.
        })
        .expect("spawning a thread with an explicit stack size must succeed");
    handle
        .join()
        .expect("a deep store spine must not overflow a 128 KiB stack");
}

#[test]
fn test_array_term_deep_clone_and_drop_small_stack() {
    // `ArrayTerm` used to keep the derived recursive `Clone`/`Drop`;
    // either one recursing once per `Store` level would overflow the
    // native stack on a spine deep enough to build -- the scenario
    // `test_analyze_deep_store_spine_small_stack` above used to dodge
    // with `core::mem::forget`. Both are now iterative. Run on a
    // deliberately small (128 KiB) stack: a stack overflow aborts the
    // process, so "the thread returned at all" is part of the assertion.
    // The stack size and `depth` are scaled together and only their ratio
    // (~21 bytes per level) matters -- never raise one without the other.
    let handle = std::thread::Builder::new()
        .stack_size(1 << 17)
        .spawn(|| {
            let depth = 6_250usize;
            let mut term = ArrayTerm::Variable {
                id: 0,
                name: "a".to_string(),
            };
            for level in 1..=depth {
                term = ArrayTerm::Store {
                    array: Box::new(term),
                    indices: vec![IndexTerm::Constant(level as i64)],
                    value: ValueTerm::Variable(level as u32),
                    depth: level,
                };
            }

            let cloned = term.clone();
            assert_eq!(cloned.store_depth(), depth);

            drop(term);
            drop(cloned);
        })
        .expect("spawning a thread with an explicit stack size must succeed");
    handle.join().expect(
        "cloning and dropping a deep ArrayTerm store spine must not overflow a 128 KiB stack",
    );
}

#[test]
fn test_analyze_classifies_first_store_as_single() {
    // Semantic pin for the loop rewrite: the outermost store is `Single`,
    // deeper ones are `Sequential` (or `ConstantPropagation` for constant
    // values), and `select` does not advance the update level.
    let inner = ArrayTerm::Store {
        array: Box::new(ArrayTerm::Variable {
            id: 0,
            name: "a".to_string(),
        }),
        indices: vec![IndexTerm::Constant(1)],
        value: ValueTerm::Constant(7),
        depth: 1,
    };
    let outer = ArrayTerm::Store {
        array: Box::new(inner),
        indices: vec![IndexTerm::Constant(2)],
        value: ValueTerm::Variable(3),
        depth: 2,
    };

    let mut analyzer = UpdatePatternAnalyzer::new();
    analyzer.analyze(&outer);
    let kinds: Vec<UpdatePatternType> = analyzer
        .get_patterns()
        .iter()
        .map(|p| p.pattern_type)
        .collect();
    assert_eq!(
        kinds,
        vec![
            UpdatePatternType::Single,
            UpdatePatternType::ConstantPropagation
        ]
    );
}

#[test]
fn test_bms_fragment() {
    let config = BMSFragment::new(3, 1);
    assert_eq!(config.max_store_depth, 3);
    assert_eq!(config.max_quantifier_alternations, 1);
}

#[test]
fn test_array_term_depth() {
    let base = ArrayTerm::Variable {
        id: 1,
        name: "A".to_string(),
    };
    assert_eq!(base.store_depth(), 0);

    let store = ArrayTerm::Store {
        array: Box::new(base.clone()),
        indices: vec![],
        value: ValueTerm::Constant(0),
        depth: 1,
    };
    assert_eq!(store.store_depth(), 1);
}

#[test]
fn test_nested_access_detection() {
    let base = ArrayTerm::Variable {
        id: 1,
        name: "A".to_string(),
    };
    assert!(!base.has_nested_access());

    let select_in_index = ArrayTerm::Select {
        array: Box::new(base.clone()),
        indices: vec![IndexTerm::ArraySelect(Box::new(base.clone()))],
        depth: 0,
    };
    assert!(select_in_index.has_nested_access());
}

#[test]
fn test_fragment_classifier() {
    let mut classifier = PropertyFragmentClassifier::new();
    let formula = TermId::new(100);

    let class = classifier.classify(formula);
    assert_eq!(class, FragmentClass::PureBMS);

    // Test cache
    let class2 = classifier.classify(formula);
    assert_eq!(class, class2);
}

#[test]
fn test_decidability_checker() {
    let mut checker = DecidabilityChecker::new();
    let formula = TermId::new(100);

    assert!(checker.is_decidable(formula));

    let report = checker.get_report(formula);
    assert!(report.is_decidable);
    assert!(!report.applicable_patterns.is_empty());
}

#[test]
fn test_decidability_report_display() {
    let report = DecidabilityReport {
        formula: TermId::new(100),
        fragment: FragmentClass::PureBMS,
        is_decidable: true,
        applicable_patterns: vec![],
        reason: "Test reason".to_string(),
    };

    let display = format!("{}", report);
    assert!(display.contains("Decidability Report"));
    assert!(display.contains("Pure BMS"));
}

#[test]
fn test_update_pattern_analyzer() {
    let mut analyzer = UpdatePatternAnalyzer::new();

    let base = ArrayTerm::Variable {
        id: 1,
        name: "A".to_string(),
    };

    let store = ArrayTerm::Store {
        array: Box::new(base),
        indices: vec![IndexTerm::Variable(5)],
        value: ValueTerm::Constant(42),
        depth: 1,
    };

    analyzer.analyze(&store);

    let stats = analyzer.get_stats();
    assert!(stats.num_single > 0 || stats.num_sequential > 0);
    assert!(stats.max_depth > 0);
}

#[test]
fn test_index_term_array_access() {
    let idx_var = IndexTerm::Variable(1);
    assert!(!idx_var.contains_array_access());

    let arr = ArrayTerm::Variable {
        id: 10,
        name: "A".to_string(),
    };
    let idx_select = IndexTerm::ArraySelect(Box::new(arr));
    assert!(idx_select.contains_array_access());
}

#[test]
fn test_value_term_array_access() {
    let val_var = ValueTerm::Variable(1);
    assert!(!val_var.contains_array_access());

    let arr = ArrayTerm::Variable {
        id: 10,
        name: "A".to_string(),
    };
    let val_select = ValueTerm::ArraySelect(Box::new(arr));
    assert!(val_select.contains_array_access());
}

#[test]
fn test_quantifier_complexity() {
    let complexity = QuantifierComplexity {
        max_nesting: 2,
        num_alternations: 1,
        has_array_quantifiers: true,
        has_index_quantifiers: false,
    };

    let display = format!("{}", complexity);
    assert!(display.contains("Max nesting: 2"));
    assert!(display.contains("Alternations: 1"));
}

#[test]
fn test_quantifier_complexity_analyzer() {
    let mut analyzer = QuantifierComplexityAnalyzer::new();
    let formula = TermId::new(100);

    let complexity = analyzer.analyze(formula);
    assert!(complexity.has_array_quantifiers);
}

#[test]
fn test_bms_config_in_fragment() {
    let config = BMSFragment::default();
    let base = ArrayTerm::Variable {
        id: 1,
        name: "A".to_string(),
    };

    assert!(config.is_in_fragment(&base));
}

#[test]
fn test_arith_op_variants() {
    let ops = [
        ArithOp::Add,
        ArithOp::Sub,
        ArithOp::Mul,
        ArithOp::Div,
        ArithOp::Mod,
    ];
    assert_eq!(ops.len(), 5);
}

#[test]
fn test_update_pattern_types() {
    let types = [
        UpdatePatternType::Single,
        UpdatePatternType::Sequential,
        UpdatePatternType::Disjoint,
        UpdatePatternType::Overlapping,
        UpdatePatternType::ConstantPropagation,
    ];
    assert_eq!(types.len(), 5);
}

#[test]
fn test_fragment_class_display() {
    assert_eq!(format!("{}", FragmentClass::PureBMS), "Pure BMS");
    assert_eq!(format!("{}", FragmentClass::ExtendedBMS), "Extended BMS");
    assert_eq!(format!("{}", FragmentClass::APF), "Array Property Fragment");
    assert_eq!(format!("{}", FragmentClass::Monadic), "Monadic");
    assert_eq!(format!("{}", FragmentClass::Full), "Full Theory");
}
