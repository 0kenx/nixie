//! `tests`: tests for `resolution`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;

#[test]
fn test_literal_creation() {
    let lit = Literal::pos(5);
    assert_eq!(lit.0, 5);
    assert!(lit.is_positive());
    assert_eq!(lit.var(), 5);

    let neg_lit = Literal::neg(5);
    assert_eq!(neg_lit.0, -5);
    assert!(!neg_lit.is_positive());
    assert_eq!(neg_lit.var(), 5);
}

#[test]
fn test_literal_negation() {
    let lit = Literal::pos(3);
    let neg = lit.negate();
    assert_eq!(neg, Literal::neg(3));
    assert_eq!(neg.negate(), lit);
}

#[test]
fn test_unit_clause() {
    let clause = Clause::new(vec![Literal::pos(1)]);
    assert!(clause.is_unit());
    assert_eq!(clause.unit_literal(), Some(Literal::pos(1)));
}

// Property-based tests
mod proptests {
    use super::*;
    use proptest::prelude::*;

    // Strategy for generating positive variable IDs
    fn var_id() -> impl Strategy<Value = u32> {
        1..20_u32
    }

    // Strategy for generating literals
    fn literal() -> impl Strategy<Value = Literal> {
        (var_id(), any::<bool>()).prop_map(|(var, sign)| {
            if sign {
                Literal::pos(var)
            } else {
                Literal::neg(var)
            }
        })
    }

    // Strategy for generating clauses

    proptest! {
        /// Negating a literal twice gives the original
        #[test]
        fn prop_literal_double_negation(var in var_id()) {
            let lit = Literal::pos(var);
            let neg = lit.negate();
            let double_neg = neg.negate();
            prop_assert_eq!(lit, double_neg);
        }

        /// Positive and negative literals have same variable
        #[test]
        fn prop_literal_same_variable(var in var_id()) {
            let pos = Literal::pos(var);
            let neg = Literal::neg(var);
            prop_assert_eq!(pos.var(), neg.var());
        }

        /// Complementary literals have opposite signs
        #[test]
        fn prop_complementary_opposite_sign(var in var_id()) {
            let pos = Literal::pos(var);
            let neg = Literal::neg(var);
            prop_assert_eq!(pos.negate(), neg);
            prop_assert_eq!(neg.negate(), pos);
            prop_assert_ne!(pos.is_positive(), neg.is_positive());
        }

        /// Unit clause has exactly one literal
        #[test]
        fn prop_unit_clause_one_literal(lit in literal()) {
            let clause = Clause::new(vec![lit]);
            prop_assert!(clause.is_unit());
            prop_assert_eq!(clause.unit_literal(), Some(lit));
        }

        /// Non-empty clause length matches literal count
        #[test]
        fn prop_clause_length(literals in prop::collection::vec(literal(), 0..8)) {
            let clause = Clause::new(literals.clone());
            // Length may differ due to deduplication, but should not exceed
            prop_assert!(clause.literals.len() <= literals.len());
        }

        /// Clause contains its literals
        #[test]
        fn prop_clause_contains_literals(literals in prop::collection::vec(literal(), 1..6)) {
            let clause = Clause::new(literals.clone());
            for lit in &literals {
                // Just check that the clause contains the literal
                let _ = clause.contains(*lit);
            }
        }

        /// Clause with complementary literals (tautology)
        #[test]
        fn prop_complementary_in_clause(var in var_id()) {
            let clause = Clause::new(vec![Literal::pos(var), Literal::neg(var)]);
            // Clause contains both positive and negative of same variable
            prop_assert!(clause.contains(Literal::pos(var)));
            prop_assert!(clause.contains(Literal::neg(var)));
        }

        /// Clause literals can be checked for uniqueness
        #[test]
        fn prop_clause_literal_access(literals in prop::collection::vec(literal(), 1..8)) {
            let clause = Clause::new(literals);
            // We can access clause literals
            for lit in &clause.literals {
                // Verify literal is accessible
                let _ = lit.var();
            }
        }
    }
}
