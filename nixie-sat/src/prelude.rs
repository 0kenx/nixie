//! Prelude for no_std / std compatibility.

// A prelude is an API surface: it re-exports the same names in both
// configurations whether or not every module uses each one, so an unused
// re-export here is not dead code (issue #58).
#![allow(
    unused_imports,
    reason = "a prelude is an API surface: it re-exports the same names in both configurations whether or not every module uses each one"
)]

#[cfg(not(feature = "std"))]
pub(crate) use alloc::{
    boxed::Box,
    collections::{BTreeMap, BinaryHeap, VecDeque},
    format,
    string::{String, ToString},
    vec,
    vec::Vec,
};

#[cfg(not(feature = "std"))]
pub(crate) use portable_atomic_util::Arc;

#[cfg(not(feature = "std"))]
pub(crate) use hashbrown::{HashMap, HashSet, hash_map};

#[cfg(feature = "std")]
pub(crate) use std::collections::{BTreeMap, BinaryHeap, HashMap, HashSet, VecDeque, hash_map};
#[cfg(feature = "std")]
pub(crate) use std::{boxed::Box, format, string::String, vec};

#[cfg(feature = "std")]
pub(crate) use std::sync::Arc;

#[cfg(feature = "std")]
pub(crate) use rustc_hash::{FxHashMap, FxHashSet};

#[cfg(not(feature = "std"))]
pub(crate) type FxHashMap<K, V> =
    hashbrown::HashMap<K, V, core::hash::BuildHasherDefault<rustc_hash::FxHasher>>;
#[cfg(not(feature = "std"))]
pub(crate) type FxHashSet<K> =
    hashbrown::HashSet<K, core::hash::BuildHasherDefault<rustc_hash::FxHasher>>;

// Under `no_std` the `std`-only `f64` methods (`log10`, `ceil`, ...) come
// from `F64Ext` (`nixie-math`) and `std::sync::{Mutex, OnceLock}` from their
// stand-ins (`nixie_base::no_std`); every module gets them through this glob.
#[cfg(not(feature = "std"))]
pub(crate) use nixie_base::no_std::{Mutex, OnceLock};
#[cfg(not(feature = "std"))]
pub(crate) use nixie_math::F64Ext;
#[cfg(feature = "std")]
pub(crate) use std::sync::{Mutex, OnceLock};
