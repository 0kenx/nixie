//! `tests`: tests for `heuristic`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;

#[test]
fn test_strategy_learner_new() {
    let learner = StrategyLearner::new();
    assert_eq!(learner.min_support, 2);
    assert_eq!(learner.min_confidence, 0.5);
    assert!(learner.heuristics.is_empty());
}

#[test]
fn test_strategy_learner_with_settings() {
    let learner = StrategyLearner::new()
        .with_min_support(3)
        .with_min_confidence(0.7);
    assert_eq!(learner.min_support, 3);
    assert_eq!(learner.min_confidence, 0.7);
}

#[test]
fn test_heuristic_type_display() {
    let rule_ordering = HeuristicType::RuleOrdering {
        preferred_sequence: vec!["resolution".to_string(), "unit_prop".to_string()],
    };
    assert_eq!(
        rule_ordering.to_string(),
        "RuleOrdering[resolution → unit_prop]"
    );

    let branching = HeuristicType::BranchingStrategy {
        criteria: "disjunction".to_string(),
    };
    assert_eq!(branching.to_string(), "BranchingStrategy[disjunction]");
}

#[test]
fn test_proof_heuristic_display() {
    let heuristic = ProofHeuristic {
        name: "test_heuristic".to_string(),
        heuristic_type: HeuristicType::RuleOrdering {
            preferred_sequence: vec!["resolution".to_string()],
        },
        confidence: 0.8,
        support_count: 10,
        avg_improvement: 0.15,
    };
    let display = format!("{}", heuristic);
    assert!(display.contains("test_heuristic"));
    assert!(display.contains("0.80"));
    assert!(display.contains("10 proofs"));
}

#[test]
fn test_clear_heuristics() {
    let mut learner = StrategyLearner::new();
    learner.heuristics.push(ProofHeuristic {
        name: "test".to_string(),
        heuristic_type: HeuristicType::RuleOrdering {
            preferred_sequence: vec![],
        },
        confidence: 0.5,
        support_count: 2,
        avg_improvement: 0.0,
    });
    learner.clear();
    assert!(learner.heuristics.is_empty());
}

#[test]
fn test_get_top_heuristics() {
    let mut learner = StrategyLearner::new();
    learner.heuristics.push(ProofHeuristic {
        name: "h1".to_string(),
        heuristic_type: HeuristicType::RuleOrdering {
            preferred_sequence: vec![],
        },
        confidence: 0.9,
        support_count: 2,
        avg_improvement: 0.0,
    });
    learner.heuristics.push(ProofHeuristic {
        name: "h2".to_string(),
        heuristic_type: HeuristicType::RuleOrdering {
            preferred_sequence: vec![],
        },
        confidence: 0.7,
        support_count: 2,
        avg_improvement: 0.0,
    });
    let top = learner.get_top_heuristics(1);
    assert_eq!(top.len(), 1);
    assert_eq!(top[0].name, "h1");
}

#[test]
fn test_abstract_branching_pattern() {
    let learner = StrategyLearner::new();
    assert_eq!(learner.abstract_branching_pattern("x or y"), "disjunction");
    assert_eq!(learner.abstract_branching_pattern("x and y"), "conjunction");
    assert_eq!(
        learner.abstract_branching_pattern("forall x. P(x)"),
        "universal"
    );
}

#[test]
fn test_extract_lemma_pattern() {
    let learner = StrategyLearner::new();
    assert_eq!(learner.extract_lemma_pattern("x = y"), "equality");
    assert_eq!(learner.extract_lemma_pattern("x <= y"), "inequality");
    assert_eq!(
        learner.extract_lemma_pattern("congruence f(x) f(y)"),
        "congruence"
    );
}

#[test]
fn test_infer_theory_from_rule() {
    let learner = StrategyLearner::new();
    assert_eq!(learner.infer_theory_from_rule("arith_lemma"), "arithmetic");
    assert_eq!(learner.infer_theory_from_rule("euf_congruence"), "euf");
    assert_eq!(
        learner.infer_theory_from_rule("array_extensionality"),
        "arrays"
    );
    assert_eq!(learner.infer_theory_from_rule("bv_solve"), "bitvectors");
}
