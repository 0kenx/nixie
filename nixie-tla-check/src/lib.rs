//! Encoding TLA+ kernel terms into Nixie's SMT solver.
//!
//! Milestone 3 of `agent/memory/guides/tla-frontend-design.md`. See [`encode`].

#![deny(unsafe_code)]
#![warn(missing_docs)]

pub mod arena;
pub mod bmc;
pub mod encode;
pub mod fairness;
mod inductive;
pub mod itf;
#[cfg(feature = "server")]
pub mod server;
pub mod settings;
pub mod sorts;
pub mod temporal;
pub mod tlc;
pub mod trace;

/// The state search, a crate of its own: it asks no solver.
pub use nixie_tla_explicit as explicit;
pub use nixie_tla_explicit::{frames, library};

pub use arena::{Member, SetCell, Value};
pub use bmc::{Bmc, Outcome, Roles, Scope, SetupError, SpecRoles};
pub use encode::{EncodeError, Encoder, SetEncoding};
pub use frames::Frames;
pub use inductive::{Inductive, inductive};
pub use sorts::{NoSort, sort_of};
