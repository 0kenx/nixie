//! The workspace prelude: the `no_std` / `std` names every library crate
//! re-exports the same way, defined once here (issue #130).
//!
//! `Arc`; `HashMap`, `HashSet`, `hash_map`; the `FxHashMap` / `FxHashSet`
//! of `rustc-hash` (a `hashbrown` map keyed by `FxHasher` under `no_std`);
//! and `Mutex` / `OnceLock` (the shims of `no_std` under `no_std`)
//! – the eight names five crates each re-exported their own way. A crate's
//! prelude re-exports these by name (a glob does not chain through a glob)
//! and adds its specifics; `Box` / `format` / `String` / `vec` / `Vec` stay
//! each crate's one line, since the `vec` macro re-exported by name through
//! a glob is ambiguous against the prelude's.
//!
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

#[cfg(not(feature = "std"))]
pub use portable_atomic_util::Arc;

#[cfg(feature = "std")]
pub use std::sync::Arc;

#[cfg(not(feature = "std"))]
pub use hashbrown::{HashMap, HashSet, hash_map};

#[cfg(feature = "std")]
pub use std::collections::{HashMap, HashSet, hash_map};

#[cfg(feature = "std")]
pub use rustc_hash::{FxHashMap, FxHashSet};

/// `rustc_hash::FxHashMap` under `no_std`: `hashbrown` keyed by `FxHasher`.
#[cfg(not(feature = "std"))]
pub type FxHashMap<K, V> =
    hashbrown::HashMap<K, V, core::hash::BuildHasherDefault<rustc_hash::FxHasher>>;
/// `rustc_hash::FxHashSet` under `no_std`: `hashbrown` keyed by `FxHasher`.
#[cfg(not(feature = "std"))]
pub type FxHashSet<K> = hashbrown::HashSet<K, core::hash::BuildHasherDefault<rustc_hash::FxHasher>>;

#[cfg(not(feature = "std"))]
pub use crate::no_std::{Mutex, OnceLock};

#[cfg(feature = "std")]
pub use std::sync::{Mutex, OnceLock};
