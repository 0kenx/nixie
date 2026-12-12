//! Linear Programming and Mixed Integer Programming.

pub(crate) mod branch_cut;
pub mod cutting_planes;
pub mod dual_simplex;
pub mod farkas;

pub use branch_cut::{
    BranchCutConfig, BranchCutResult, BranchCutSolver, BranchCutStats, BranchingStrategy,
    NodeSelection, VarType,
};
pub use cutting_planes::{CuttingPlaneConfig, CuttingPlaneGenerator, CuttingPlaneStats};
pub use dual_simplex::{DualSimplexResult, DualSimplexSolver, DualSimplexStats};
pub use farkas::{FarkasCertificate, FarkasConfig, FarkasGenerator, FarkasStats, LinearConstraint};

// Use the cutting_planes module's types as canonical
pub use cutting_planes::{CutType, CuttingPlane};
/// Variable identifier (shared across LP modules)
pub type VarId = usize;
