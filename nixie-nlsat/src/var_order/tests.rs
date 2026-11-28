//! `tests`: tests for `var_order`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;

#[test]
fn test_static_ordering() {
    // p1 = x + y, p2 = x^2 + 1
    let p1 = Polynomial::from_coeffs_int(&[(1, &[(0, 1)]), (1, &[(1, 1)])]);
    let p2 = Polynomial::from_coeffs_int(&[(1, &[(0, 2)]), (1, &[])]);

    let ordering = VariableOrdering::new(OrderingStrategy::Static, vec![p1, p2]);
    let order = ordering.compute();

    assert_eq!(order.len(), 2);
    assert!(order.contains(&0));
    assert!(order.contains(&1));
}

#[test]
fn test_degree_ordering() {
    // p1 = x (degree 1), p2 = y^2 (degree 2), p3 = z^3 (degree 3)
    let p1 = Polynomial::from_coeffs_int(&[(1, &[(0, 1)])]);
    let p2 = Polynomial::from_coeffs_int(&[(1, &[(1, 2)])]);
    let p3 = Polynomial::from_coeffs_int(&[(1, &[(2, 3)])]);

    let ordering = VariableOrdering::new(
        OrderingStrategy::MinDegree,
        vec![p1.clone(), p2.clone(), p3.clone()],
    );
    let order = ordering.compute();

    // Should order: x (deg 1), y (deg 2), z (deg 3)
    assert_eq!(order, vec![0, 1, 2]);

    let ordering_max = VariableOrdering::new(OrderingStrategy::MaxDegree, vec![p1, p2, p3]);
    let order_max = ordering_max.compute();

    // Should order: z (deg 3), y (deg 2), x (deg 1)
    assert_eq!(order_max, vec![2, 1, 0]);
}

#[test]
fn test_occurrence_ordering() {
    // p1 = x, p2 = x + y, p3 = x + y + z
    // x appears in 3, y appears in 2, z appears in 1
    let p1 = Polynomial::from_coeffs_int(&[(1, &[(0, 1)])]);
    let p2 = Polynomial::from_coeffs_int(&[(1, &[(0, 1)]), (1, &[(1, 1)])]);
    let p3 = Polynomial::from_coeffs_int(&[(1, &[(0, 1)]), (1, &[(1, 1)]), (1, &[(2, 1)])]);

    let ordering = VariableOrdering::new(
        OrderingStrategy::MinOccurrence,
        vec![p1.clone(), p2.clone(), p3.clone()],
    );
    let order = ordering.compute();

    // z appears least (1), y appears more (2), x appears most (3)
    assert_eq!(order, vec![2, 1, 0]);

    let ordering_max = VariableOrdering::new(OrderingStrategy::MaxOccurrence, vec![p1, p2, p3]);
    let order_max = ordering_max.compute();

    // x appears most (3), y appears less (2), z appears least (1)
    assert_eq!(order_max, vec![0, 1, 2]);
}

#[test]
fn test_brown_ordering() {
    // Simple case: x^2 + 1, y + 1
    // x has higher degree, y has lower degree
    // Brown's heuristic should prefer y first (lower degree, simpler)
    let p1 = Polynomial::from_coeffs_int(&[(1, &[(0, 2)]), (1, &[])]);
    let p2 = Polynomial::from_coeffs_int(&[(1, &[(1, 1)]), (1, &[])]);

    let ordering = VariableOrdering::new(OrderingStrategy::Brown, vec![p1, p2]);
    let order = ordering.compute();

    // Should prefer y first (simpler, linear)
    assert_eq!(order[0], 1);
    assert_eq!(order[1], 0);
}

#[test]
fn test_ordering_stats() {
    let p1 = Polynomial::from_coeffs_int(&[(1, &[(0, 2)]), (2, &[(0, 1)]), (1, &[])]);
    let p2 = Polynomial::from_coeffs_int(&[(1, &[(1, 1)]), (1, &[])]);

    let ordering = VariableOrdering::new(OrderingStrategy::Static, vec![p1, p2]);
    let stats = ordering.stats();

    assert_eq!(stats.num_vars, 2);
    assert_eq!(stats.num_polys, 2);
    assert_eq!(stats.max_degree, 2);
    assert_eq!(stats.avg_terms, 2.5); // (3 + 2) / 2
}

#[test]
fn test_ordering_analyzer() {
    let p1 = Polynomial::from_coeffs_int(&[(1, &[(0, 2)]), (-4, &[])]);
    let p2 = Polynomial::from_coeffs_int(&[(1, &[(1, 1)]), (-1, &[])]);

    let analyzer = OrderingAnalyzer::new(vec![p1, p2]);

    // Test cell estimation
    let estimate1 = analyzer.estimate_cells(&[0, 1]);
    let estimate2 = analyzer.estimate_cells(&[1, 0]);

    // Both should be positive
    assert!(estimate1 > 0.0);
    assert!(estimate2 > 0.0);

    // Test strategy comparison
    let best = analyzer.best_strategy();
    assert!(matches!(
        best,
        OrderingStrategy::Brown
            | OrderingStrategy::MinDegree
            | OrderingStrategy::MaxDegree
            | OrderingStrategy::MinOccurrence
            | OrderingStrategy::MaxOccurrence
    ));
}

#[test]
fn test_compare_all_strategies() {
    let p1 = Polynomial::from_coeffs_int(&[(1, &[(0, 2)]), (1, &[(1, 1)]), (-1, &[])]);
    let p2 = Polynomial::from_coeffs_int(&[(1, &[(0, 1)]), (1, &[(1, 2)])]);

    let analyzer = OrderingAnalyzer::new(vec![p1, p2]);
    let comparison = analyzer.compare_all();

    // Should have all strategies
    assert_eq!(comparison.len(), 6);
    assert!(comparison.contains_key(&OrderingStrategy::Brown));
    assert!(comparison.contains_key(&OrderingStrategy::MinDegree));
    assert!(comparison.contains_key(&OrderingStrategy::MaxDegree));
    assert!(comparison.contains_key(&OrderingStrategy::MinOccurrence));
    assert!(comparison.contains_key(&OrderingStrategy::MaxOccurrence));
    assert!(comparison.contains_key(&OrderingStrategy::Static));
}
