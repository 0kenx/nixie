//! The identifier an algebraic extension is named by.

/// Manager-local identifier; zero is reserved for the rational field.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct ExtensionId(pub usize);
