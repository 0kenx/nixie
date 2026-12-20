//! `Lowerer`: the marks the explicit-state engine names a step by.
//!
//! TLC writes the name of the action that took a step on the edge of a dumped
//! state graph (`-dump dot,actionlabels`), and a graph a checker is held to
//! (`crates/*/tests/*.digest` of a model's machines) is read through those
//! names. The name is decided before any state exists, by a walk of `Next`
//! as written that splits it into actions (`Tool.getActionsAppl` in
//! tla2tools), and lowering inlines every definition, which erases the very
//! thing the walk reads: which definition the walk is inside. So a lowerer
//! built [`Lowerer::with_action_names`](super::Lowerer::with_action_names)
//! leaves a mark on the lowered body of every definition it inlines, and on
//! every disjunction as written, keyed by the node's identity; the explicit
//! engine reads them back when it lowers `Next`, through whatever the folding
//! passes made of the nodes.
//!
//! The rule, as TLC applies it, from the top of `Next` down:
//!
//! * an application of a definition whose arguments are all of the constant
//!   level is **entered**: the walk goes on inside its body, under the
//!   definition's name. A bound variable is of the constant level whatever
//!   set it ranges over (SANY never raises a parameter's level), so
//!   `\E t \in Tasks : Send(t)` names its steps `Send`;
//! * an application with an argument that reads the state is **not** entered:
//!   one action, named after the definition, and nothing inside it is split;
//! * a disjunction as written with `\/` is split into one action per
//!   disjunct, each under the name in force; `P => Q` – lowered to `~P \/
//!   Q` – is a built-in operator to TLC, and stays one action;
//! * any other built-in operator is one action under the name in force. A
//!   conjunction above all: `Step(t) == A \/ B` names its steps `A` and `B`,
//!   but `CloseR == P /\ Gone("closed")` names its step `CloseR`.
//!
//! Which of the first two an application is needs SANY's levels of its
//! arguments, which this crate's level checker gives
//! ([`nixie_tla_syntax::ExprLevels`]); the mark keeps the arguments as
//! written and the consumer decides.

use super::{Kera, KeraRef, Lowerer, Module};
use crate::kera::Name;
use nixie_tla_syntax::ast::Expr;
use std::collections::HashMap;
use std::rc::Rc;

/// What a lowered node is to TLC's walk of `Next`, as the lowering saw it.
#[derive(Debug, Clone, PartialEq, Eq, Default)]
pub struct ActionMark<'a> {
    /// The definition whose lowered body this node is, when it is one.
    pub inlined: Option<Inlined<'a>>,
    /// A disjunction as written with `\/`, which TLC splits.
    pub disjunction: bool,
}

/// The lowered body of a definition, and how TLC's walk takes it.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Inlined<'a> {
    /// An application: entered – the walk goes on inside under `name` – when
    /// every argument has the constant level; otherwise one action named
    /// `name`, nothing inside it split. The arguments are as written, read in
    /// `module`, where the application is.
    Applied {
        /// The definition applied.
        name: Name,
        /// Its arguments, as written.
        args: Vec<&'a Expr>,
        /// The module the application is written in.
        module: &'a Module,
        /// The names bound around the application: its quantifiers' and the
        /// enclosing definition's parameters. SANY gives a bound variable
        /// the constant level whatever it ranges over, and it shadows a
        /// variable of its name; a `LET` binding kept for an evaluating
        /// consumer reads as one too, which is exact unless its value reads
        /// the state.
        bound: Vec<String>,
    },
    /// A member of an instance that substitutes for the instantiated module's
    /// declarations: SANY wraps such a body in a substitution node, and TLC
    /// makes a substituted body one action whatever it holds, named
    /// `Instance!member` as SANY names the definition.
    Whole(Name),
}

/// The marks of one lowering, by the identity of the lowered node.
pub type ActionMarks<'a> = HashMap<*const Kera, ActionMark<'a>>;

impl<'a> Lowerer<'a> {
    /// Also mark, for the explicit-state engine, the lowered body of every
    /// definition inlined and every disjunction as written: what it needs to
    /// name a step as TLC does ([`Self::action_marks`]).
    #[must_use]
    pub fn with_action_names(mut self) -> Self {
        self.action_marks = Some(HashMap::new());
        self
    }

    /// The marks of the lowering so far ([`Self::with_action_names`]), by the
    /// identity of the lowered node: `None` for a lowerer not built to mark.
    #[must_use]
    pub fn action_marks(&self) -> Option<&ActionMarks<'a>> {
        self.action_marks.as_ref()
    }

    /// Mark `t`: the application and the disjunction of one node are kept
    /// both, and a definition already marked is not written over – a nullary
    /// definition's body is lowered once and shared by every use, and the
    /// name it first took is the definition's own (`B == A` is entered under
    /// `A`'s name, as TLC enters it).
    pub(crate) fn mark_disjunction(&mut self, t: &KeraRef) {
        if let Some(marks) = self.action_marks.as_mut() {
            marks.entry(Rc::as_ptr(t)).or_default().disjunction = true;
        }
    }

    /// Mark `t` as the lowered body of `inlined` ([`Self::mark_disjunction`]
    /// for how two marks on one node stand).
    pub(crate) fn mark_inlined(&mut self, t: &KeraRef, inlined: Inlined<'a>) {
        if let Some(marks) = self.action_marks.as_mut() {
            marks
                .entry(Rc::as_ptr(t))
                .or_default()
                .inlined
                .get_or_insert(inlined);
        }
    }
}
