//! Optimization Support for Linear Real Arithmetic (LRA)
//!
//! Implements maximize and minimize operations for LRA using the Simplex tableau.

// The names this module uses come from `std`'s prelude under `std` and
// from the crate prelude without it (the glob is unused under `std`).
use super::simplex::LinExpr;
#[cfg(test)]
use super::simplex::{Simplex, SimplexOptStatus, VarId};
#[cfg(not(feature = "std"))]
#[cfg(any(test, feature = "std"))]
use crate::prelude::*;
#[cfg(test)]
use nixie_core::error::Result;
#[cfg(test)]
use num_rational::Rational64;
#[cfg(test)]
use num_traits::{One, Zero};

/// Optimization objective
#[derive(Debug, Clone)]
pub enum Objective {
    /// Maximize the objective function
    Maximize(LinExpr),
    /// Minimize the objective function
    Minimize(LinExpr),
}

/// Optimization result
#[derive(Debug, Clone, PartialEq)]
#[cfg(test)]
pub(crate) enum OptResult {
    /// Optimal solution found with the optimal value
    Optimal(Rational64),
    /// Problem is unbounded
    Unbounded,
    /// Problem is infeasible
    Infeasible,
    /// Unknown (timeout or other)
    Unknown,
}

/// LRA Optimizer using Simplex
#[derive(Debug)]
#[cfg(test)]
pub(crate) struct LraOptimizer {
    /// Underlying Simplex solver
    simplex: Simplex,
    /// Objective function
    objective: Option<Objective>,
    /// Optimal value (if found)
    optimal_value: Option<Rational64>,
}

#[cfg(test)]
impl Default for LraOptimizer {
    fn default() -> Self {
        Self::new()
    }
}

#[cfg(test)]
impl LraOptimizer {
    /// Create a new LRA optimizer
    #[must_use]
    #[cfg(test)]
    pub fn new() -> Self {
        Self {
            simplex: Simplex::new(),
            objective: None,
            optimal_value: None,
        }
    }

    /// Create a new variable
    #[cfg(test)]
    pub fn new_var(&mut self) -> VarId {
        self.simplex.new_var()
    }

    /// Add a constraint: expr <= 0
    #[cfg(test)]
    pub fn add_le(&mut self, expr: LinExpr, reason: u32) {
        self.simplex.add_le(expr, reason);
    }

    /// Add a constraint: expr >= 0
    #[cfg(test)]
    pub fn add_ge(&mut self, expr: LinExpr, reason: u32) {
        self.simplex.add_ge(expr, reason);
    }

    /// Add an equality constraint: expr = 0
    #[cfg(test)]
    pub fn add_eq(&mut self, expr: LinExpr, reason: u32) {
        self.simplex.add_eq(expr, reason);
    }

    /// Set the optimization objective
    #[cfg(test)]
    pub fn set_objective(&mut self, objective: Objective) {
        self.objective = Some(objective);
    }

    /// Optimize the objective function
    #[cfg(test)]
    pub fn optimize(&mut self) -> Result<OptResult> {
        // First check if the constraints are feasible
        match self.simplex.check() {
            Ok(()) => {
                // Feasible, proceed with optimization
                if let Some(obj) = self.objective.clone() {
                    self.optimize_objective(&obj)
                } else {
                    // No objective, just report feasible
                    Ok(OptResult::Optimal(Rational64::zero()))
                }
            }
            Err(_) => {
                // Infeasible
                Ok(OptResult::Infeasible)
            }
        }
    }

    #[cfg(test)]
    fn optimize_objective(&mut self, objective: &Objective) -> Result<OptResult> {
        match objective {
            Objective::Maximize(expr) => {
                // To maximize f, we minimize -f
                let mut neg_expr = expr.clone();
                neg_expr.negate();
                self.optimize_min(&neg_expr).map(|result| match result {
                    OptResult::Optimal(v) => OptResult::Optimal(-v),
                    other => other,
                })
            }
            Objective::Minimize(expr) => self.optimize_min(expr),
        }
    }

    #[cfg(test)]
    fn optimize_min(&mut self, expr: &LinExpr) -> Result<OptResult> {
        match self.simplex.optimize_linexpr(expr) {
            SimplexOptStatus::Optimal(v) => {
                self.optimal_value = Some(v);
                Ok(OptResult::Optimal(v))
            }
            SimplexOptStatus::Unbounded => Ok(OptResult::Unbounded),
            SimplexOptStatus::Infeasible => Ok(OptResult::Infeasible),
            SimplexOptStatus::Unknown => Ok(OptResult::Unknown),
        }
    }
}

/// Objective function builder
#[derive(Debug, Default)]
#[cfg(test)]
pub(crate) struct ObjectiveBuilder {
    /// Linear expression being built
    expr: LinExpr,
}

#[cfg(test)]
impl ObjectiveBuilder {
    /// Create a new objective builder
    #[must_use]
    #[cfg(test)]
    pub fn new() -> Self {
        Self {
            expr: LinExpr::new(),
        }
    }

    /// Add a term to the objective
    #[cfg(test)]
    pub fn add_term(&mut self, var: VarId, coef: Rational64) -> &mut Self {
        self.expr.add_term(var, coef);
        self
    }

    /// Add a constant to the objective
    #[cfg(test)]
    pub fn add_constant(&mut self, c: Rational64) -> &mut Self {
        self.expr.add_constant(c);
        self
    }

    /// Build a maximize objective
    #[must_use]
    #[cfg(test)]
    pub fn maximize(self) -> Objective {
        Objective::Maximize(self.expr)
    }

    /// Build a minimize objective
    #[must_use]
    #[cfg(test)]
    pub fn minimize(self) -> Objective {
        Objective::Minimize(self.expr)
    }
}

/// Optimization Model for easier API
#[derive(Debug)]
#[cfg(test)]
pub(crate) struct OptModel {
    /// The optimizer
    optimizer: LraOptimizer,
    /// Variables created
    vars: Vec<VarId>,
}

#[cfg(test)]
impl Default for OptModel {
    fn default() -> Self {
        Self::new()
    }
}

#[cfg(test)]
impl OptModel {
    /// Create a new optimization model
    #[must_use]
    #[cfg(test)]
    pub fn new() -> Self {
        Self {
            optimizer: LraOptimizer::new(),
            vars: Vec::new(),
        }
    }

    /// Add a new variable
    #[cfg(test)]
    pub fn new_var(&mut self) -> VarId {
        let var = self.optimizer.new_var();
        self.vars.push(var);
        var
    }

    /// Set variable bounds: lower <= var <= upper
    #[cfg(test)]
    pub(crate) fn set_bounds(
        &mut self,
        var: VarId,
        lower: Option<Rational64>,
        upper: Option<Rational64>,
    ) {
        if let Some(lb) = lower {
            let mut expr = LinExpr::new();
            expr.add_term(var, Rational64::one());
            expr.add_constant(-lb);
            self.optimizer.add_ge(expr, 0);
        }

        if let Some(ub) = upper {
            let mut expr = LinExpr::new();
            expr.add_term(var, Rational64::one());
            expr.add_constant(-ub);
            self.optimizer.add_le(expr, 0);
        }
    }

    /// Add a linear constraint
    #[cfg(test)]
    pub fn add_constraint(&mut self, expr: LinExpr, sense: ConstraintSense) {
        match sense {
            ConstraintSense::Le => self.optimizer.add_le(expr, 0),
            ConstraintSense::Ge => self.optimizer.add_ge(expr, 0),
            ConstraintSense::Eq => self.optimizer.add_eq(expr, 0),
        }
    }

    /// Set the objective function
    #[cfg(test)]
    pub fn set_objective(&mut self, objective: Objective) {
        self.optimizer.set_objective(objective);
    }

    /// Optimize the model
    #[cfg(test)]
    pub fn optimize(&mut self) -> Result<OptResult> {
        self.optimizer.optimize()
    }
}

/// Constraint sense (direction)
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ConstraintSense {
    /// Less than or equal (<=)
    Le,
    /// Greater than or equal (>=)
    Ge,
    /// Equal (=)
    Eq,
}

#[cfg(test)]
mod tests;
