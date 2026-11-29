//! Prelude for no_std / std compatibility.

// A prelude is an API surface: it re-exports the same names in both
// configurations whether or not every module uses each one, so an unused
// re-export here is not dead code.
#![allow(
    unused_imports,
    reason = "a prelude is an API surface: it re-exports the same names in both configurations whether or not every module uses each one"
)]

#[cfg(not(feature = "std"))]
pub(crate) use alloc::{boxed::Box, format, string::String, string::ToString, vec, vec::Vec};

#[cfg(feature = "std")]
pub(crate) use std::{boxed::Box, format, string::String, string::ToString, vec};
