//! `tests`: tests for `training`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;

#[test]
fn test_training_stats_default() {
    let stats = TrainingStats::default();
    assert_eq!(stats.num_examples, 0);
}
