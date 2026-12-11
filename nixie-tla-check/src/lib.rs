//! Encoding TLA+ kernel terms into Nixie's SMT solver.
//!
//! Milestone 3 of `agent/memory/guides/tla-frontend-design.md`. See [`encode`].

#![deny(unsafe_code)]
#![warn(missing_docs)]

pub mod arena;
pub mod bmc;
pub mod encode;
pub mod fairness;
pub mod frames;
pub mod itf;
pub mod library;
/// The `server` mode: Apalache's command executor over gRPC (issue #30).
#[cfg(feature = "server")]
pub mod server;
pub mod settings;
pub mod sorts;
pub mod temporal;
pub mod trace;

pub use arena::{Member, SetCell, Value};
pub use bmc::{Bmc, Outcome, Roles, Scope, SetupError, SpecRoles};
pub use encode::{EncodeError, Encoder, SetEncoding};
pub use frames::Frames;
pub use sorts::{NoSort, sort_of};
