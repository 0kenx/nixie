//! `tests`: tests for `data_collection`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;

#[test]
fn test_training_example() {
    let example = TrainingExample::new(vec![1.0, 2.0], vec![3.0]);
    assert_eq!(example.features.len(), 2);
    assert_eq!(example.target.len(), 1);
}

#[test]
fn test_dataset() {
    let mut dataset = DataSet::new("test".to_string());
    assert!(dataset.is_empty());

    dataset.add_example(TrainingExample::new(vec![1.0], vec![2.0]));
    assert_eq!(dataset.len(), 1);
}

#[test]
fn test_dataset_split() {
    let mut dataset = DataSet::new("test".to_string());

    for i in 0..10 {
        dataset.add_example(TrainingExample::new(vec![i as f64], vec![i as f64 * 2.0]));
    }

    let (train, test) = dataset.split(0.8);
    assert_eq!(train.len(), 8);
    assert_eq!(test.len(), 2);
}

#[test]
fn test_data_collector() {
    let mut collector = DataCollector::new("test".to_string(), 100);

    collector.collect(vec![1.0], vec![2.0]);
    collector.collect(vec![3.0], vec![4.0]);

    assert_eq!(collector.len(), 2);
}

#[test]
fn test_data_collector_max_size() {
    let mut collector = DataCollector::new("test".to_string(), 2);

    collector.collect(vec![1.0], vec![1.0]);
    collector.collect(vec![2.0], vec![2.0]);
    collector.collect(vec![3.0], vec![3.0]);

    assert_eq!(collector.len(), 2);
}
