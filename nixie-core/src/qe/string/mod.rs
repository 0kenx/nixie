//! String theory quantifier elimination.
pub mod plugin;
pub use plugin::{
    LengthOp, StringConstraint, StringQeConfig, StringQePlugin, StringQeStats, VarId as StringVarId,
};
