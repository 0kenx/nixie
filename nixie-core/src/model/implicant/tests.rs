//! `tests`: tests for `implicant`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;
use crate::ast::TermManager;

/// `add_children_to_worklist` used to carry a partial `TermKind` match
/// with a `_ => {}` catch-all, so the relevant-term walk stopped dead at
/// the first `Select`/`Store`/`Apply`/string/FP/quantifier/datatype node
/// and produced an implicant that silently omitted every literal beneath
/// it. It now delegates to the exhaustive `get_children`.
#[test]
fn children_of_a_select_reach_the_worklist() {
    let mut manager = TermManager::new();
    let int_sort = manager.sorts.int_sort;
    let array_sort = manager.sorts.array(int_sort, int_sort);
    let arr = manager.mk_var("a", array_sort);
    let idx = manager.mk_var("i", int_sort);
    let select = manager.mk_select(arr, idx);

    let extractor = ImplicantExtractor::new();
    let mut worklist = Vec::new();
    let kind = manager.get(select).map(|t| t.kind.clone()).expect("term");
    extractor.add_children_to_worklist(&kind, &mut worklist);

    assert!(
        worklist.contains(&arr),
        "Select's array operand was dropped"
    );
    assert!(
        worklist.contains(&idx),
        "Select's index operand was dropped"
    );
}

/// Semantic pin for a shape the old partial match already covered.
#[test]
fn children_of_a_conjunction_still_reach_the_worklist() {
    let mut manager = TermManager::new();
    let bool_sort = manager.sorts.bool_sort;
    let p = manager.mk_var("p", bool_sort);
    let q = manager.mk_var("q", bool_sort);
    let conj = manager.mk_and(vec![p, q]);

    let extractor = ImplicantExtractor::new();
    let mut worklist = Vec::new();
    let kind = manager.get(conj).map(|t| t.kind.clone()).expect("term");
    extractor.add_children_to_worklist(&kind, &mut worklist);

    assert_eq!(worklist, vec![p, q]);
}

#[test]
fn test_implicant_config() {
    let config = ImplicantConfig::default();
    assert_eq!(config.max_iterations, 1000);
    assert!(config.ordered_removal);
    assert!(config.use_cache);
}

#[test]
fn test_prime_implicant() {
    let mut literals = HashMap::new();
    let t1 = TermId::from(1u32);
    let t2 = TermId::from(2u32);
    literals.insert(t1, Value::Bool(true));
    literals.insert(t2, Value::Int(42));

    let formula = TermId::from(100u32);
    let implicant = PrimeImplicant::new(literals, formula);

    assert_eq!(implicant.len(), 2);
    assert!(!implicant.is_empty());
    assert_eq!(implicant.get(t1), Some(&Value::Bool(true)));
    assert_eq!(implicant.get(t2), Some(&Value::Int(42)));
}

#[test]
fn test_implicant_to_model() {
    let mut literals = HashMap::new();
    let t1 = TermId::from(1u32);
    literals.insert(t1, Value::Bool(true));

    let formula = TermId::from(100u32);
    let implicant = PrimeImplicant::new(literals, formula);

    let model = implicant.to_model();
    assert_eq!(model.get(t1), Some(&Value::Bool(true)));
}

#[test]
fn test_extractor_creation() {
    let extractor = ImplicantExtractor::new();
    assert_eq!(extractor.stats().extractions, 0);
}

#[test]
fn test_stats_compression_ratio() {
    let stats = ImplicantStats {
        original_literals: 10,
        final_literals: 3,
        ..Default::default()
    };

    assert!((stats.compression_ratio() - 0.7).abs() < 0.001);
}

#[test]
fn test_empty_compression_ratio() {
    let stats = ImplicantStats::default();
    assert_eq!(stats.compression_ratio(), 0.0);
}
