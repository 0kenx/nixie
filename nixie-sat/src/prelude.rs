//! Prelude for no_std / std compatibility: [`nixie_base::prelude`] (the
//! workspace's shared names, issue #130) plus this crate's specifics – the
//! ordered collections and `F64Ext`.

// A prelude is an API surface: it re-exports the same names in both
// configurations whether or not every module uses each one, so an unused
// re-export here is not dead code (issue #58).
#![allow(
    unused_imports,
    reason = "a prelude is an API surface: it re-exports the same names in both configurations whether or not every module uses each one"
)]

// By name, not by glob: a glob import does not chain through a glob
// re-export, and every module of this crate gets these through
// `use crate::prelude::*`.
pub(crate) use nixie_base::prelude::{
    Arc, FxHashMap, FxHashSet, HashMap, HashSet, Mutex, OnceLock, hash_map,
};

#[cfg(not(feature = "std"))]
pub(crate) use alloc::{
    boxed::Box,
    format,
    string::{String, ToString},
    vec,
    vec::Vec,
};
#[cfg(feature = "std")]
pub(crate) use std::{boxed::Box, format, string::String, string::ToString, vec};

#[cfg(not(feature = "std"))]
pub(crate) use alloc::collections::{BTreeMap, BinaryHeap, VecDeque};

#[cfg(feature = "std")]
pub(crate) use std::collections::{BTreeMap, BinaryHeap, VecDeque};

// Under `no_std` the `std`-only `f64` methods (`log10`, `ceil`, ...) come
// from `F64Ext` (`nixie-math`); every module gets them through this glob.
#[cfg(not(feature = "std"))]
pub(crate) use nixie_math::F64Ext;
