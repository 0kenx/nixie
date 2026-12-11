//! Command-line interface library components for the Nixie SMT solver.
//!
//! Provides dashboard and auxiliary modules used by the nixie-cli binary.
//! The dashboard is compiled into this library as well as the binary (each
//! root declares it), so whatever it reaches for through `crate::` has to be
//! declared here too: the memory reader its page uses.

pub mod dashboard;
pub mod memory;
