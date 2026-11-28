//! `tests`: tests for `clause_learning`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;

#[test]
fn test_usefulness_prediction() {
    let pred = UsefulnessPrediction::new(0.8, 0.9);
    assert!(pred.should_keep);
    assert!(pred.score > 0.5);
}
