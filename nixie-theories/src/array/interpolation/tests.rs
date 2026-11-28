//! `tests`: tests for `interpolation`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;

#[test]
fn test_interpolation_problem() {
    let problem = InterpolationProblem::new(TermId::new(1), TermId::new(2))
        .with_shared_vars(vec![5, 6])
        .with_local_a(vec![1, 2])
        .with_local_b(vec![3, 4]);

    assert!(problem.is_well_formed());
    assert_eq!(problem.shared_vars.len(), 2);
    assert_eq!(problem.local_vars_a.len(), 2);
    assert_eq!(problem.local_vars_b.len(), 2);
}

#[test]
fn test_ill_formed_problem() {
    let problem = InterpolationProblem::new(TermId::new(1), TermId::new(2))
        .with_shared_vars(vec![5, 6])
        .with_local_a(vec![5, 7]); // 5 is shared, so this is ill-formed

    assert!(!problem.is_well_formed());
}

#[test]
fn test_interpolant() {
    let interpolant = Interpolant::new(TermId::new(100), vec![1, 2, 3]);

    assert!(interpolant.is_valid(&[1, 2, 3, 4, 5]));
    assert!(!interpolant.is_valid(&[1, 2]));
}

#[test]
fn test_interpolation_engine() {
    let mut engine = ArrayInterpolationEngine::new();

    let problem =
        InterpolationProblem::new(TermId::new(1), TermId::new(2)).with_shared_vars(vec![5]);

    let result = engine.compute_interpolant(&problem);
    assert!(result.is_ok());
}

#[test]
fn test_interpolation_strategies() {
    let strategies = vec![
        InterpolationStrategy::Symmetric,
        InterpolationStrategy::AsymmetricStrong,
        InterpolationStrategy::AsymmetricWeak,
        InterpolationStrategy::ArraySpecific,
    ];

    for strategy in strategies {
        let engine = ArrayInterpolationEngine::new().with_strategy(strategy);
        assert_eq!(engine.strategy, strategy);
    }
}

#[test]
fn test_sequence_interpolation() {
    let mut engine = SequenceInterpolationEngine::new();

    let formulas = vec![TermId::new(1), TermId::new(2), TermId::new(3)];

    let result = engine.compute_sequence(&formulas);
    assert!(result.is_ok());

    let interpolants = result.expect("test operation should succeed");
    assert_eq!(interpolants.len(), formulas.len() - 1);
}

#[test]
fn test_sequence_interpolation_too_few_formulas() {
    let mut engine = SequenceInterpolationEngine::new();

    let formulas = vec![TermId::new(1)];

    let result = engine.compute_sequence(&formulas);
    assert!(result.is_err());
}

#[test]
fn test_tree_interpolation() {
    let mut engine = TreeInterpolationEngine::new();

    let mut problem = TreeInterpolationProblem {
        root: TreeNode { id: 1 },
        node_formulas: FxHashMap::default(),
        edges: FxHashMap::default(),
    };

    problem.node_formulas.insert(1, TermId::new(1));
    problem.node_formulas.insert(2, TermId::new(2));
    problem.node_formulas.insert(3, TermId::new(3));

    problem.edges.insert(1, vec![2, 3]);

    let result = engine.compute_tree_interpolants(&problem);
    assert!(result.is_ok());
}

#[test]
fn test_interpolation_cache() {
    let mut engine = ArrayInterpolationEngine::new();

    let problem =
        InterpolationProblem::new(TermId::new(1), TermId::new(2)).with_shared_vars(vec![5]);

    // First computation
    let result1 = engine
        .compute_interpolant(&problem)
        .expect("test operation should succeed");

    // Second computation should use cache
    let result2 = engine
        .compute_interpolant(&problem)
        .expect("test operation should succeed");

    assert_eq!(result1.formula, result2.formula);

    // Cache should have one entry
    assert_eq!(engine.interpolant_cache.len(), 1);
}

#[test]
fn test_clear_cache() {
    let mut engine = ArrayInterpolationEngine::new();

    let problem =
        InterpolationProblem::new(TermId::new(1), TermId::new(2)).with_shared_vars(vec![5]);

    engine
        .compute_interpolant(&problem)
        .expect("test operation should succeed");
    assert_eq!(engine.interpolant_cache.len(), 1);

    engine.clear_cache();
    assert_eq!(engine.interpolant_cache.len(), 0);
}

#[test]
fn test_verification() {
    let mut verifier = InterpolationVerifier::new();

    let property = TermId::new(100);
    let program = vec![TermId::new(1), TermId::new(2)];

    let result = verifier
        .verify(property, &program)
        .expect("test operation should succeed");
    assert_eq!(result, VerificationResult::Verified);

    assert_eq!(verifier.trace().len(), 1);
}

#[test]
fn test_strength_analyzer() {
    let mut analyzer = InterpolationStrengthAnalyzer::new();

    let weak = Interpolant {
        formula: TermId::new(1),
        variables: vec![1, 2],
        strength: 0.3,
    };

    let strong = Interpolant {
        formula: TermId::new(2),
        variables: vec![3, 4, 5],
        strength: 0.8,
    };

    let metrics1 = analyzer.analyze(&weak);
    assert!(metrics1.is_weak);
    assert!(!metrics1.is_strong);

    let metrics2 = analyzer.analyze(&strong);
    assert!(metrics2.is_strong);
    assert!(!metrics2.is_weak);

    let avg = analyzer.average_strength();
    assert!((avg - 0.55).abs() < 0.01);
}

#[test]
fn test_strength_metrics_display() {
    let metrics = StrengthMetrics {
        strength: 0.75,
        num_variables: 5,
        is_strong: true,
        is_weak: false,
    };

    let display = format!("{}", metrics);
    assert!(display.contains("Strength: 0.75"));
    assert!(display.contains("Variables: 5"));
    assert!(display.contains("Strong"));
}

#[test]
fn test_verification_result_variants() {
    let verified = VerificationResult::Verified;
    let violated = VerificationResult::Violated {
        counterexample: vec![TermId::new(1)],
    };
    let unknown = VerificationResult::Unknown;

    assert_eq!(verified, VerificationResult::Verified);
    assert!(matches!(violated, VerificationResult::Violated { .. }));
    assert_eq!(unknown, VerificationResult::Unknown);
}

#[test]
fn test_step_result_variants() {
    let results = [StepResult::Verified, StepResult::Failed, StepResult::Refine];
    assert_eq!(results.len(), 3);
}

#[test]
fn test_tree_node() {
    let node1 = TreeNode { id: 1 };
    let node2 = TreeNode { id: 2 };
    let node3 = TreeNode { id: 1 };

    assert_eq!(node1, node3);
    assert_ne!(node1, node2);
}

#[test]
fn test_post_order_traversal() {
    let engine = TreeInterpolationEngine::new();

    let mut problem = TreeInterpolationProblem {
        root: TreeNode { id: 1 },
        node_formulas: FxHashMap::default(),
        edges: FxHashMap::default(),
    };

    problem.edges.insert(1, vec![2, 3]);
    problem.edges.insert(2, vec![4, 5]);

    let order = engine
        .post_order_traversal(&problem)
        .expect("test operation should succeed");

    // Post-order should visit children before parent
    let pos_4 = order
        .iter()
        .position(|&x| x == 4)
        .expect("element should be found");
    let pos_5 = order
        .iter()
        .position(|&x| x == 5)
        .expect("element should be found");
    let pos_2 = order
        .iter()
        .position(|&x| x == 2)
        .expect("element should be found");
    let pos_1 = order
        .iter()
        .position(|&x| x == 1)
        .expect("element should be found");

    assert!(pos_4 < pos_2);
    assert!(pos_5 < pos_2);
    assert!(pos_2 < pos_1);
}
