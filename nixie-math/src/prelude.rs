//! Prelude for no_std / std compatibility. Not yet on [`nixie_base::prelude`]
//! like the other crates (issue #130): this crate has no `nixie-base` edge,
//! and whether the math foundation depends on the base foundation is the
//! architecture page's question, not a dedup's.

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
    collections::{BTreeSet, BinaryHeap},
    format,
    string::{String, ToString},
    vec,
    vec::Vec,
};

#[cfg(not(feature = "std"))]
pub(crate) use hashbrown::{HashMap, HashSet};

#[cfg(feature = "std")]
pub(crate) use std::collections::{BTreeSet, BinaryHeap, HashMap, HashSet};
#[cfg(feature = "std")]
pub(crate) use std::{boxed::Box, format, string::String, vec};

#[cfg(feature = "std")]
pub(crate) use rustc_hash::{FxHashMap, FxHashSet};

#[cfg(not(feature = "std"))]
pub(crate) type FxHashMap<K, V> =
    hashbrown::HashMap<K, V, core::hash::BuildHasherDefault<rustc_hash::FxHasher>>;
#[cfg(not(feature = "std"))]
pub(crate) type FxHashSet<K> =
    hashbrown::HashSet<K, core::hash::BuildHasherDefault<rustc_hash::FxHasher>>;

// Under `no_std` the `std`-only `f64` methods come from `F64Ext` (see the
// crate root), which every module gets through this glob.
#[cfg(not(feature = "std"))]
pub(crate) use crate::F64Ext;
