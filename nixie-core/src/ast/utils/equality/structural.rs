//! [`structurally_equal`]: pure syntactic term comparison, no renaming –
//! the walk of `super::walk` under [`Strict`], whose only state is that a
//! bound name on the left is the same name on the right. The discipline of
//! the walk (exhaustive over [`crate::ast::TermKind`], no wildcard arm,
//! grouped arms re-checking the discriminant) is documented there; this
//! module is the mode.
//!
//! `patterns` (the trigger/instantiation hints on `Forall`/`Exists`) are
//! deliberately **not** compared -- see the module-level docs in `mod.rs` for
//! the reasoning shared with [`super::alpha::alpha_equivalent`].

use super::walk::{BinderMode, terms_equal};
use crate::ast::{TermId, TermManager};
use crate::interner::Spur;

/// Structural equality: a bound variable is the same *name* on both sides,
/// and two binders correspond when their bound names agree position by
/// position – no renaming at all.
struct Strict;

impl BinderMode for Strict {
    type Env = ();

    fn var(_env: &(), lhs_name: Spur, rhs_name: Spur) -> bool {
        lhs_name == rhs_name
    }

    fn bind(
        _env: &(),
        lhs_names: impl ExactSizeIterator<Item = Spur>,
        rhs_names: impl ExactSizeIterator<Item = Spur>,
    ) -> Option<()> {
        lhs_names.eq(rhs_names).then_some(())
    }
}

/// Check if two terms are structurally equal (identical syntax, no
/// alpha-renaming of bound variables permitted).
#[must_use]
pub fn structurally_equal(lhs: TermId, rhs: TermId, manager: &TermManager) -> bool {
    terms_equal::<Strict>(lhs, rhs, manager)
}
