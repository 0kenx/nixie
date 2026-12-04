//! Prelude for no_std / std compatibility: [`nixie_core::prelude`] (the
//! workspace's shared names, re-exported by `nixie-core`, issue #130) plus
//! this crate's specifics – `Cow` / `ToOwned`, `Rc`, the ordered collections,
//! and `F64Ext`.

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
pub(crate) use nixie_core::prelude::{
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
pub(crate) use std::{boxed::Box, format, string::String, vec};

#[cfg(not(feature = "std"))]
pub(crate) use alloc::{
    borrow::{Cow, ToOwned},
    collections::{BTreeMap, BTreeSet, BinaryHeap, VecDeque},
    rc::Rc,
};

#[cfg(feature = "std")]
pub(crate) use std::borrow::Cow;
#[cfg(feature = "std")]
pub(crate) use std::collections::{BTreeMap, BTreeSet, BinaryHeap, VecDeque};
#[cfg(feature = "std")]
pub(crate) use std::rc::Rc;

// Under `no_std` the `std`-only `f64` methods (`log10`, `ceil`, ...) come
// from `F64Ext` (`nixie-math`); every module gets them through this glob.
#[cfg(not(feature = "std"))]
pub(crate) use nixie_core::no_std::F64Ext;
