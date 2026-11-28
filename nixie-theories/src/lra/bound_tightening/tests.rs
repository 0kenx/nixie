//! `tests`: tests for `bound_tightening`, kept in a file of their own so the
//! production module holds no test code (issue #64).

    use super::*;
    use num_bigint::BigInt;

    fn rat(n: i64) -> BigRational {
        BigRational::from_integer(BigInt::from(n))
    }

    #[test]
    fn test_bound_creation() {
        let bound = Bound::new();
        assert!(bound.lower.is_none());
        assert!(bound.upper.is_none());
        assert!(bound.is_consistent());
    }

    #[test]
    fn test_bound_consistency() {
        let mut bound = Bound::new();
        bound.lower = Some(rat(5));
        bound.upper = Some(rat(10));
        assert!(bound.is_consistent());

        bound.upper = Some(rat(3));
        assert!(!bound.is_consistent());
    }

    #[test]
    fn test_bound_width() {
        let mut bound = Bound::new();
        bound.lower = Some(rat(5));
        bound.upper = Some(rat(10));

        assert_eq!(bound.width(), Some(rat(5)));
    }

    #[test]
    fn test_tighten_lower() {
        let mut tightener = BoundTightener::new();

        let result = tightener.tighten_lower(0, rat(5), false, 0);
        assert!(result.is_ok());
        assert_eq!(result.expect("test operation should succeed"), true);

        let bound = tightener.get_bound(0);
        assert_eq!(bound.lower, Some(rat(5)));
    }

    #[test]
    fn test_tighten_conflict() {
        let mut tightener = BoundTightener::new();

        tightener.tighten_lower(0, rat(10), false, 0).expect("test operation should succeed");
        let result = tightener.tighten_upper(0, rat(5), false, 1);

        assert!(result.is_err());
    }

    #[test]
    fn test_fixed_variable() {
        let mut tightener = BoundTightener::new();

        tightener.tighten_lower(0, rat(5), false, 0).expect("test operation should succeed");
        tightener.tighten_upper(0, rat(5), false, 1).expect("test operation should succeed");

        let fixed = tightener.get_fixed_variables();
        assert_eq!(fixed.len(), 1);
        assert_eq!(fixed[0], (0, rat(5)));
    }

    #[test]
    fn test_interval_evaluation() {
        let mut bounds = FxHashMap::default();

        let mut bound0 = Bound::new();
        bound0.lower = Some(rat(1));
        bound0.upper = Some(rat(3));
        bounds.insert(0, bound0);

        let mut bound1 = Bound::new();
        bound1.lower = Some(rat(2));
        bound1.upper = Some(rat(4));
        bounds.insert(1, bound1);

        // Expression: 2*x0 + x1
        let expr = vec![(0, rat(2)), (1, rat(1))];

        let (lower, upper) = IntervalAnalyzer::evaluate_expression(&expr, &bounds);

        assert_eq!(lower, Some(rat(4)));  // 2*1 + 2 = 4
        assert_eq!(upper, Some(rat(10))); // 2*3 + 4 = 10
    }

    #[test]
    fn test_sign_analysis() {
        let mut bounds = FxHashMap::default();

        let mut bound = Bound::new();
        bound.lower = Some(rat(5));
        bound.upper = Some(rat(10));
        bounds.insert(0, bound);

        let expr = vec![(0, rat(1))];

        let sign = IntervalAnalyzer::sign_analysis(&expr, &bounds);
        assert_eq!(sign, SignResult::Positive);
    }
