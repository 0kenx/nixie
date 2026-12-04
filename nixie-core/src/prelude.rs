//! Prelude for no_std / std compatibility: [`nixie_base::prelude`] (the
//! workspace's shared names, issue #130) plus this crate's specifics – the
//! ordered collections, `Rc`, `DefaultHasher`'s `no_std` shape, `F64Ext`.
//! Public, because `nixie-solver` and `nixie-theories` reach `nixie-base`
//! only through this crate.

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
pub use nixie_base::prelude::{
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
    borrow::ToOwned,
    collections::{BTreeMap, BTreeSet, BinaryHeap, VecDeque},
    rc::Rc,
};

#[cfg(feature = "std")]
pub use std::collections::hash_map::DefaultHasher;
#[cfg(feature = "std")]
pub(crate) use std::collections::{BTreeMap, BTreeSet, BinaryHeap, VecDeque};
#[cfg(feature = "std")]
pub(crate) use std::rc::Rc;

#[cfg(not(feature = "std"))]
pub(crate) use crate::no_std::F64Ext;

/// [`std::collections::hash_map::DefaultHasher`]'s shape under `no_std`:
/// the default builder's hasher (foldhash), behind the `new` the call sites
/// construct it with. hashbrown's own type is only built through a builder.
#[cfg(not(feature = "std"))]
pub(crate) struct DefaultHasher(hashbrown::DefaultHasher);

#[cfg(not(feature = "std"))]
impl DefaultHasher {
    pub(crate) fn new() -> Self {
        use core::hash::BuildHasher;
        Self(hashbrown::DefaultHashBuilder::default().build_hasher())
    }
}

#[cfg(not(feature = "std"))]
impl core::hash::Hasher for DefaultHasher {
    fn finish(&self) -> u64 {
        self.0.finish()
    }

    fn write(&mut self, bytes: &[u8]) {
        self.0.write(bytes);
    }
}
