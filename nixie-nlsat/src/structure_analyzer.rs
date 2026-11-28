// NLSAT status (0.3.0): pub(crate), not part of the public API. WIRED: the
// solver classifies the problem once during preprocessing
// (`solver::inprocess::classify_problem`) and uses the classification for
// strategy selection (`inprocessing_beneficial`). Note: the classification is
// deliberately NOT used to reorder arithmetic variables – this solver assigns
// arithmetic variables without per-variable backtracking, so the variable order
// is completeness-critical and a naive reorder can make SAT instances
// unsolvable. The connectivity/independent-group helpers remain unused.
//! Problem structure analyzer for NLSAT.
//!
//! This module analyzes the structure of polynomial constraint problems to
//! detect special cases that can be solved more efficiently. Key features:
//!
//! - **Linearity Detection**: Identify purely linear problems (can use simplex)
//! - **Univariate Detection**: Detect single-variable problems (can use root isolation)
//! - **Degree Analysis**: Analyze polynomial degree distribution
//! - **Sparsity Analysis**: Measure constraint sparsity and variable connectivity
//! - **Problem Classification**: Classify problems for algorithm selection
//!
//! Reference: Z3's preprocessing and problem classification strategies

use nixie_math::polynomial::Polynomial;
use rustc_hash::FxHashSet;

/// Classification of a polynomial constraint problem.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ProblemClass {
    /// All constraints are linear (degree ≤ 1).
    Linear,
    /// All constraints involve only one variable.
    Univariate,
    /// All constraints are quadratic (degree ≤ 2).
    Quadratic,
    /// Problem has low degree (max degree ≤ 3).
    LowDegree,
    /// Problem has high degree (max degree > 3).
    HighDegree,
    /// Problem is sparse (few variables per constraint).
    Sparse,
    /// Problem is dense (many variables per constraint).
    Dense,
    /// General non-linear problem.
    General,
}

/// Detailed statistics about problem structure.
#[derive(Debug, Clone)]
pub struct StructureStats {
    /// Total number of variables.
    pub num_variables: usize,
    /// Maximum degree across all polynomials.
    pub max_degree: usize,
    /// Sparsity ratio (average vars per constraint / total vars).
    pub sparsity_ratio: f64,
}

impl StructureStats {
    /// Check if the problem is linear.
    pub fn is_linear(&self) -> bool {
        self.max_degree <= 1
    }

    /// Check if the problem is univariate.
    pub fn is_univariate(&self) -> bool {
        self.num_variables <= 1
    }

    /// Check if the problem is quadratic.
    pub fn is_quadratic(&self) -> bool {
        self.max_degree <= 2
    }

    /// Check if the problem is sparse (sparsity < 0.3).
    pub fn is_sparse(&self) -> bool {
        self.sparsity_ratio < 0.3
    }

    /// Classify the problem based on its structure.
    pub fn classify(&self) -> ProblemClass {
        if self.is_linear() {
            ProblemClass::Linear
        } else if self.is_univariate() {
            ProblemClass::Univariate
        } else if self.is_quadratic() {
            ProblemClass::Quadratic
        } else if self.max_degree <= 3 {
            ProblemClass::LowDegree
        } else if self.is_sparse() {
            ProblemClass::Sparse
        } else if self.sparsity_ratio > 0.7 {
            ProblemClass::Dense
        } else if self.max_degree > 3 {
            ProblemClass::HighDegree
        } else {
            ProblemClass::General
        }
    }
}

/// Problem structure analyzer.
pub struct StructureAnalyzer {
    /// Polynomials in the problem.
    polynomials: Vec<Polynomial>,
    /// Cached statistics.
    stats: Option<StructureStats>,
}

impl StructureAnalyzer {
    /// Create a new structure analyzer.
    pub fn new() -> Self {
        Self {
            polynomials: Vec::new(),
            stats: None,
        }
    }

    /// Add a polynomial to analyze.
    pub fn add_polynomial(&mut self, poly: Polynomial) {
        self.polynomials.push(poly);
        self.stats = None; // Invalidate cache
    }

    /// Analyze the problem structure and return statistics.
    pub fn analyze(&mut self) -> &StructureStats {
        // Take the cached value (or compute it when there is none) and put it
        // back: `Option::insert` hands out a reference to what it stores.
        let stats = match self.stats.take() {
            Some(stats) => stats,
            None => self.compute_stats(),
        };
        self.stats.insert(stats)
    }

    /// Compute structure statistics.
    fn compute_stats(&self) -> StructureStats {
        if self.polynomials.is_empty() {
            return StructureStats {
                num_variables: 0,
                max_degree: 0,
                sparsity_ratio: 0.0,
            };
        }

        // Collect all variables
        let mut all_vars = FxHashSet::default();
        for poly in &self.polynomials {
            all_vars.extend(poly.vars());
        }
        let num_variables = all_vars.len();
        let num_constraints = self.polynomials.len();

        // Analyze degrees and variable occurrences
        let mut max_degree = 0;
        let mut total_vars = 0;
        for poly in &self.polynomials {
            max_degree = max_degree.max(poly.total_degree() as usize);
            total_vars += poly.vars().len();
        }
        let avg_vars_per_constraint = total_vars as f64 / num_constraints as f64;

        let sparsity_ratio = if num_variables > 0 {
            avg_vars_per_constraint / num_variables as f64
        } else {
            0.0
        };

        StructureStats {
            num_variables,
            max_degree,
            sparsity_ratio,
        }
    }

    /// Classify the problem.
    pub fn classify(&mut self) -> ProblemClass {
        self.analyze().classify()
    }
}

impl Default for StructureAnalyzer {
    fn default() -> Self {
        Self::new()
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use num_bigint::BigInt;
    use num_rational::BigRational;

    fn constant(n: i32) -> Polynomial {
        Polynomial::constant(BigRational::from_integer(BigInt::from(n)))
    }

    #[test]
    fn test_analyzer_new() {
        let analyzer = StructureAnalyzer::new();
        assert_eq!(analyzer.polynomials.len(), 0);
    }

    #[test]
    fn test_linear_detection() {
        let mut analyzer = StructureAnalyzer::new();

        // Linear: 2x + 3y + 5 = 0
        let x = Polynomial::from_var(0);
        let y = Polynomial::from_var(1);
        let two = constant(2);
        let three = constant(3);
        let five = constant(5);

        let poly = Polynomial::add(&Polynomial::mul(&two, &x), &Polynomial::mul(&three, &y));
        let poly = Polynomial::add(&poly, &five);

        analyzer.add_polynomial(poly);

        let stats = analyzer.analyze();
        assert!(stats.is_linear());
        assert_eq!(analyzer.classify(), ProblemClass::Linear);
    }

    #[test]
    fn test_quadratic_detection() {
        let mut analyzer = StructureAnalyzer::new();

        // Quadratic: x² + y = 0
        let x = Polynomial::from_var(0);
        let y = Polynomial::from_var(1);
        let x_squared = Polynomial::mul(&x, &x);
        let poly = Polynomial::add(&x_squared, &y);

        analyzer.add_polynomial(poly);

        let stats = analyzer.analyze();
        assert!(stats.is_quadratic());
        assert_eq!(analyzer.classify(), ProblemClass::Quadratic);
    }

    #[test]
    fn test_univariate_detection() {
        let mut analyzer = StructureAnalyzer::new();

        // Univariate: x³ - 2x + 1 = 0
        let x = Polynomial::from_var(0);
        let x_cubed = Polynomial::mul(&Polynomial::mul(&x, &x), &x);
        let two = constant(2);
        let one = constant(1);
        let two_x = Polynomial::mul(&two, &x);
        let poly = Polynomial::sub(&x_cubed, &two_x);
        let poly = Polynomial::add(&poly, &one);

        analyzer.add_polynomial(poly);

        let stats = analyzer.analyze();
        assert!(stats.is_univariate());
    }

    #[test]
    fn test_sparsity() {
        let mut analyzer = StructureAnalyzer::new();

        // Add constraints using only 2 variables out of many
        // Create 5 constraints, each using 2 out of 20 total variables
        for i in 0..5 {
            let x = Polynomial::from_var(i * 4);
            let y = Polynomial::from_var(i * 4 + 1);
            let poly = Polynomial::add(&x, &y);
            analyzer.add_polynomial(poly);
        }

        let stats = analyzer.analyze();
        // With 20 variables and average of 2 per constraint, sparsity = 2/20 = 0.1 < 0.3
        assert!(stats.is_sparse());
    }
}
