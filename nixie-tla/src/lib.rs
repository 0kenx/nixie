//! TLA+ intermediate representation.
//!
//! Milestone 2 of `agent/memory/guides/tla-frontend-design.md`: the two-level IR. The
//! *surface* tree lives in [`nixie_tla_syntax::ast`] and mirrors what the user
//! wrote; this crate holds the **KerA kernel** ([`kera`]) and the [`lower`]
//! pass that reduces the surface to it.
//!
//! Only the kernel is ever encoded, so everything downstream matches
//! exhaustively on a small closed enum and a new construct breaks compilation
//! rather than slipping through a `_ =>` arm.
//!
//! # Example
//!
//! ```
//! use nixie_tla::Lowerer;
//! use nixie_tla_syntax::parse_file;
//!
//! let src = r"
//! ---- MODULE Counter ----
//! VARIABLE x
//! Limit == 10
//! Next == x < Limit /\ x' = x + 1
//! ====
//! ";
//! let parsed = parse_file(src).expect("parses");
//! let mut low = Lowerer::new();
//! low.add_module(&parsed.module);
//! // `Limit` is inlined, so the kernel term mentions 10 rather than a name.
//! let next = low.lower_named(&parsed.module, "Next").expect("lowers");
//! assert!(format!("{next:?}").contains("10"));
//! ```

#![deny(unsafe_code)]
#![warn(missing_docs)]

pub mod annotations;
pub mod error;
pub mod eval;
mod folds;
pub mod kera;
pub mod lower;
pub mod memo;
pub mod reads;
pub mod slice;
pub mod types;
pub mod value;

pub use error::{LowerError, LowerErrorKind};
pub use eval::{
    BuildHasher, EnabledScope, Env, EvalErrorKind, Evaluator, Folder, Map, RecursiveScope, Set,
};
pub use kera::{Kera, KeraRef, Name, NamesOrdered, Temporal, freeze_order, order_names};
pub use lower::{Lowerer, ReplaceError};
pub use types::{Inference, Ty, TyId, Type, TypeError, describe};
pub use value::{AsTlc, Fields, MODEL_VALUE_PREFIX, Members, Pairs, Value};
