//! The theories `TheoryManager` drives, each behind the one theory-solver trait.
//!
//! [`Theory`] is the single trait in the workspace that describes a theory
//! solver (issue #59; the other eight were deleted with their callers). The
//! manager reaches every theory it drives through it: a scope push or pop, a
//! reset and the generic final check dispatch on `dyn Theory` over this
//! registry, so a theory that integrates through the trait is *registered*
//! ([`TheoryRegistry::register`]) and takes part in the search without a line
//! of `theory_manager.rs` changing beyond that.
//!
//! The four theories the combination is written against – EUF, arithmetic,
//! bit-vectors, difference logic – are the built-in slots: equality sharing
//! and the case splits need their concrete types (the typed accessors
//! below), and their consistency checks run on the manager's specialized
//! paths, in the order the Nelson-Oppen rounds require; their lifecycle
//! still goes through the trait. The remaining theories (`nixie-theories`'
//! arrays, strings, floats, sets, datatypes, quantifiers) are driven by
//! `Solver` from outside the manager – encoded into the SAT core and checked
//! by the `check_*` passes – each through its own `impl Theory`.

use nixie_theories::arithmetic::ArithSolver;
use nixie_theories::bv::BvSolver;
use nixie_theories::diff_logic::{DiffLogicResult, DiffLogicSolver};
use nixie_theories::euf::EufSolver;
use nixie_theories::{Theory, TheoryCheckResult as TheoryResult, TheoryId};

use crate::prelude::*;
use nixie_core::ast::TermId;
use nixie_core::error::Result;

/// One theory in the registry: a built-in slot borrowing the solver the
/// combination is written against.
pub(crate) enum TheorySlot<'a> {
    /// The EUF solver (built-in slot 0).
    Euf(&'a mut EufSolver),
    /// The arithmetic solver (built-in slot 1).
    Arith(&'a mut ArithSolver),
    /// The bit-vector solver (built-in slot 2).
    Bv(&'a mut BvSolver),
    /// The difference-logic solver (built-in slot 3).
    DiffLogic(&'a mut DiffLogicSolver),
}

impl Theory for TheorySlot<'_> {
    fn id(&self) -> TheoryId {
        match self {
            Self::Euf(s) => s.id(),
            Self::Arith(s) => s.id(),
            Self::Bv(s) => s.id(),
            // Difference logic is a fragment of linear arithmetic.
            Self::DiffLogic(_) => TheoryId::LRA,
        }
    }

    fn name(&self) -> &str {
        match self {
            Self::Euf(s) => s.name(),
            Self::Arith(s) => s.name(),
            Self::Bv(s) => s.name(),
            Self::DiffLogic(_) => "DL",
        }
    }

    fn can_handle(&self, term: TermId) -> bool {
        match self {
            Self::Euf(s) => s.can_handle(term),
            Self::Arith(s) => s.can_handle(term),
            Self::Bv(s) => s.can_handle(term),
            Self::DiffLogic(_) => true,
        }
    }

    fn assert_true(&mut self, term: TermId) -> Result<TheoryResult> {
        match self {
            Self::Euf(s) => s.assert_true(term),
            Self::Arith(s) => s.assert_true(term),
            Self::Bv(s) => s.assert_true(term),
            // Not asserted through the trait: the manager feeds DL atoms to
            // the concrete solver (`feed_dl_atom`), which keeps the edge
            // weights a conflict cycle has to name.
            Self::DiffLogic(_) => Ok(TheoryResult::Sat),
        }
    }

    fn assert_false(&mut self, term: TermId) -> Result<TheoryResult> {
        match self {
            Self::Euf(s) => s.assert_false(term),
            Self::Arith(s) => s.assert_false(term),
            Self::Bv(s) => s.assert_false(term),
            Self::DiffLogic(_) => Ok(TheoryResult::Sat),
        }
    }

    fn check(&mut self) -> Result<TheoryResult> {
        match self {
            Self::Euf(s) => s.check(),
            Self::Arith(s) => s.check(),
            Self::Bv(s) => s.check(),
            // `DiffLogicSolver` is the one built-in without an `impl Theory`
            // of its own (the ten implementors are the theories proper), so
            // its result is mapped here: a cycle is an `Unsat` over the
            // cycle's terms, an implied constraint a `Propagate`.
            Self::DiffLogic(s) => Ok(match s.check() {
                DiffLogicResult::Ok => TheoryResult::Sat,
                DiffLogicResult::Conflict(cycle) => TheoryResult::Unsat(cycle),
                DiffLogicResult::Propagation { implied, reason } => {
                    TheoryResult::Propagate(vec![(implied, reason)])
                }
            }),
        }
    }

    fn push(&mut self) {
        match self {
            Self::Euf(s) => s.push(),
            Self::Arith(s) => s.push(),
            Self::Bv(s) => s.push(),
            Self::DiffLogic(s) => s.push(),
        }
    }

    fn pop(&mut self) {
        match self {
            Self::Euf(s) => s.pop(),
            Self::Arith(s) => s.pop(),
            Self::Bv(s) => s.pop(),
            Self::DiffLogic(s) => s.pop(1),
        }
    }

    fn reset(&mut self) {
        match self {
            Self::Euf(s) => s.reset(),
            Self::Arith(s) => s.reset(),
            Self::Bv(s) => s.reset(),
            Self::DiffLogic(s) => s.reset(),
        }
    }

    fn get_model(&self) -> Vec<(TermId, TermId)> {
        match self {
            Self::Euf(s) => s.get_model(),
            Self::Arith(s) => s.get_model(),
            Self::Bv(s) => s.get_model(),
            Self::DiffLogic(_) => Vec::new(),
        }
    }
}

/// Every theory `TheoryManager` drives, behind [`Theory`]: the four built-in
/// slots, plus the theories `Solver` owns and registers through the trait
/// (borrowed for the manager's lifetime, since the manager is rebuilt for
/// every check).
pub(crate) struct TheoryRegistry<'a> {
    slots: Vec<TheorySlot<'a>>,
    registered: &'a mut Vec<Box<dyn Theory>>,
}

impl<'a> TheoryRegistry<'a> {
    /// The four built-in slots, in the order the manager's scope push and
    /// pop have always applied them: EUF, arithmetic, bit-vectors,
    /// difference logic.
    pub(crate) fn new(
        euf: &'a mut EufSolver,
        arith: &'a mut ArithSolver,
        bv: &'a mut BvSolver,
        diff: &'a mut DiffLogicSolver,
        registered: &'a mut Vec<Box<dyn Theory>>,
    ) -> Self {
        Self {
            slots: vec![
                TheorySlot::Euf(euf),
                TheorySlot::Arith(arith),
                TheorySlot::Bv(bv),
                TheorySlot::DiffLogic(diff),
            ],
            registered,
        }
    }

    /// Every theory, in registration order, behind the trait: the built-in
    /// slots, then the registered ones.
    pub(crate) fn iter_mut(&mut self) -> impl Iterator<Item = &mut dyn Theory> + '_ {
        self.slots
            .iter_mut()
            .map(|slot| slot as &mut dyn Theory)
            .chain(
                self.registered
                    .iter_mut()
                    .map(|t| t.as_mut() as &mut dyn Theory),
            )
    }

    /// The theories registered through the trait alone, behind the trait.
    pub(crate) fn registered_mut(&mut self) -> impl Iterator<Item = &mut dyn Theory> + '_ {
        self.registered
            .iter_mut()
            .map(|t| t.as_mut() as &mut dyn Theory)
    }

    /// Whether any theory was registered through the trait alone.
    pub(crate) fn has_registered(&self) -> bool {
        !self.registered.is_empty()
    }

    /// How many theories were registered through the trait alone.
    pub(crate) fn registered_count(&self) -> usize {
        self.registered.len()
    }

    fn built_in(&self, index: usize) -> &TheorySlot<'a> {
        &self.slots[index]
    }

    /// The EUF solver.
    pub(crate) fn euf(&mut self) -> &mut EufSolver {
        match self.built_in_mut(0) {
            TheorySlot::Euf(s) => s,
            _ => unreachable!("slot 0 is the EUF solver"),
        }
    }

    /// The arithmetic solver.
    pub(crate) fn arith(&mut self) -> &mut ArithSolver {
        match self.built_in_mut(1) {
            TheorySlot::Arith(s) => s,
            _ => unreachable!("slot 1 is the arithmetic solver"),
        }
    }

    /// The bit-vector solver.
    pub(crate) fn bv(&mut self) -> &mut BvSolver {
        match self.built_in_mut(2) {
            TheorySlot::Bv(s) => s,
            _ => unreachable!("slot 2 is the bit-vector solver"),
        }
    }

    /// The difference-logic solver.
    pub(crate) fn diff(&mut self) -> &mut DiffLogicSolver {
        match self.built_in_mut(3) {
            TheorySlot::DiffLogic(s) => s,
            _ => unreachable!("slot 3 is the difference-logic solver"),
        }
    }

    fn built_in_mut(&mut self, index: usize) -> &mut TheorySlot<'a> {
        &mut self.slots[index]
    }

    /// The EUF solver, for reading.
    #[cfg(any(debug_assertions, test))]
    pub(crate) fn euf_ref(&self) -> &EufSolver {
        match self.built_in(0) {
            TheorySlot::Euf(s) => s,
            _ => unreachable!("slot 0 is the EUF solver"),
        }
    }

    /// The arithmetic solver, for reading.
    pub(crate) fn arith_ref(&self) -> &ArithSolver {
        match self.built_in(1) {
            TheorySlot::Arith(s) => s,
            _ => unreachable!("slot 1 is the arithmetic solver"),
        }
    }

    /// The difference-logic solver, for reading.
    pub(crate) fn diff_ref(&self) -> &DiffLogicSolver {
        match self.built_in(3) {
            TheorySlot::DiffLogic(s) => s,
            _ => unreachable!("slot 3 is the difference-logic solver"),
        }
    }
}
