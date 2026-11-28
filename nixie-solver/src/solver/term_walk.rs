//! Re-exports of the pure `TermKind` walks the theory passes share; they
//! live in `nixie-core` (`ast::traversal`) since issue #61, so a theory
//! module in `nixie-theories` can walk terms the same way the solver does.
pub(super) use nixie_core::ast::traversal::asserted_children;
pub(super) use nixie_core::ast::traversal::boundary_children;
pub(super) use nixie_core::ast::traversal::structural_children as collect_structural_children;
