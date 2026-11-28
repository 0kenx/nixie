//! `tests`: tests for `sample`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;

#[test]
fn test_sample_point_creation() {
    let coords = vec![BigRational::zero(), BigRational::one()];
    let sample = SamplePoint::new(coords);

    assert_eq!(sample.dimension(), 2);
    assert!(sample.exact);
    assert_eq!(sample.coord(0), Some(&BigRational::zero()));
}

#[test]
fn test_selector_creation() {
    let selector = SampleSelector::default_config();
    assert_eq!(selector.stats().samples_selected, 0);
}

#[test]
fn test_point_cell_sampling() {
    let mut selector = SampleSelector::default_config();

    let pt = BigRational::from_integer(5.into());
    let sample = selector.select_in_interval(Some(&pt), None, CellType::Point);

    assert_eq!(sample.coords[0], pt);
    assert_eq!(selector.stats().samples_selected, 1);
}

#[test]
fn test_bounded_sector_sampling() {
    let mut selector = SampleSelector::default_config();

    let lower = BigRational::from_integer(0.into());
    let upper = BigRational::from_integer(10.into());

    let sample = selector.select_in_interval(Some(&lower), Some(&upper), CellType::Sector);

    // Sample should be in (0, 10)
    assert!(sample.coords[0] > lower);
    assert!(sample.coords[0] < upper);
}

#[test]
fn test_simple_sample_preference() {
    let mut selector = SampleSelector::new(SampleConfig {
        prefer_simple: true,
        ..Default::default()
    });

    let lower = BigRational::from_integer((-2).into());
    let upper = BigRational::from_integer(2.into());

    let sample = selector.select_in_interval(Some(&lower), Some(&upper), CellType::Sector);

    // Should prefer 0, 1, or -1
    let simple_values = [BigRational::zero(), BigRational::one(), -BigRational::one()];
    assert!(simple_values.contains(&sample.coords[0]));
    assert!(selector.stats().simple_samples > 0);
}

#[test]
fn test_unbounded_above_sampling() {
    let mut selector = SampleSelector::default_config();

    let lower = BigRational::from_integer(5.into());
    let sample = selector.select_in_interval(Some(&lower), None, CellType::Sector);

    // Should be > 5
    assert!(sample.coords[0] > lower);
}

#[test]
fn test_unbounded_below_sampling() {
    let mut selector = SampleSelector::default_config();

    let upper = BigRational::from_integer(5.into());
    let sample = selector.select_in_interval(None, Some(&upper), CellType::Sector);

    // Should be < 5
    assert!(sample.coords[0] < upper);
}

#[test]
fn test_full_line_sampling() {
    let mut selector = SampleSelector::default_config();

    let sample = selector.select_in_interval(None, None, CellType::Full);

    // Should return a simple sample (default: 0)
    assert_eq!(sample.coords[0], BigRational::zero());
    assert!(selector.stats().simple_samples > 0);
}

#[test]
fn test_stats() {
    let mut selector = SampleSelector::default_config();

    let lower = BigRational::zero();
    let upper = BigRational::one();

    selector.select_in_interval(Some(&lower), Some(&upper), CellType::Sector);

    assert_eq!(selector.stats().samples_selected, 1);
    assert!(selector.stats().rational_samples > 0);
}
