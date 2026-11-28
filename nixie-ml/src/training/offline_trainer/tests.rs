//! `tests`: tests for `offline_trainer`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;
use crate::models::LinearRegression;

#[test]
fn test_offline_trainer_creation() {
    let trainer = OfflineTrainer::default_config();
    assert_eq!(trainer.config.epochs, 100);
}

#[test]
fn test_offline_trainer_train() {
    let trainer = OfflineTrainer::default_config();
    let mut model = LinearRegression::new(2);

    let mut dataset = DataSet::new("test".to_string());
    for i in 0..50 {
        dataset.add_example(super::super::TrainingExample::new(
            vec![i as f64, (i + 1) as f64],
            vec![(i * 2) as f64],
        ));
    }

    let result = trainer.train(&mut model, &dataset);
    assert!(result.is_ok());

    let result = result.expect("test operation should succeed");
    assert!(result.stats.epochs > 0);
}
