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

use super::HashMap;
use super::{Kera, KeraRef, Lowerer, Module};
use crate::kera::Name;
use nixie_tla_syntax::ast::Expr;
use std::sync::Arc;

/// What a lowered node is to TLC's walk of `Next`, as the lowering saw it.
#[derive(Debug, Clone, PartialEq, Eq, Default)]
pub struct ActionMark<'a> {
    /// The definition whose lowered body this node is, when it is one.
    pub inlined: Option<Inlined<'a>>,
    /// A disjunction as written with `\/`, which TLC splits.
    pub disjunction: bool,
    /// Where the node is written, when it is an operand of such a
    /// disjunction: what tells two disjuncts of one definition apart.
    pub written: Option<Written>,
    /// Where the expression this node was lowered from is written, for one
    /// the walk may stop at: an operand of a disjunction, the body of an
    /// `\E` or a `LET`, the application of a definition. What TLC gives as
    /// the action's place.
    pub site: Option<Written>,
}

/// Where an expression is written: its module, and its first line and
/// column there, and its last.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct Written {
    /// The module.
    pub module: Name,
    /// The line, from 1.
    pub line: u32,
    /// The column, from 1.
    pub column: u32,
    /// The line of its last character.
    pub end_line: u32,
    /// The column of its last character.
    pub end_column: u32,
}

impl Written {
    /// Where `span` is in `module`.
    #[must_use]
    pub fn of(module: &Module, span: nixie_tla_syntax::Span) -> Self {
        Self {
            module: Name::from(module.name.name.as_str()),
            line: span.start.line,
            column: span.start.col,
            end_line: span.end.line,
            // The span ends one past its last character.
            end_column: span.end.col.saturating_sub(1).max(1),
        }
    }

    /// Where `e` is in `module`, inside its parentheses, as TLC places an
    /// expression.
    #[must_use]
    pub fn inside(module: &Module, mut e: &Expr) -> Self {
        while let nixie_tla_syntax::ExprKind::Paren(inner) = &e.kind {
            e = inner;
        }
        Self::of(module, e.span)
    }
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
        ///
        /// Sorted, and one list for every application under the same names:
        /// a model's definitions are applied by the hundred thousand. Empty
        /// for an application without arguments, which nothing asks it of.
        bound: Arc<[String]>,
        /// The definition's body, as written, and where; `None` for one that
        /// is not at hand.
        body: Option<(&'a Expr, Written)>,
        /// Where what the body's walk comes to first is written: the body
        /// itself, or what a `LET` or another definition leads it to.
        at: Option<Written>,
    },
    /// A member of an instance that substitutes for the instantiated module's
    /// declarations: SANY wraps such a body in a substitution node, and TLC
    /// makes a substituted body one action whatever it holds, named
    /// `Instance!member` as SANY names the definition.
    Whole(Name),
}

/// The marks of one lowered term, by the identity of the node: of nodes the
/// term holds, so an address is that node's for as long as the term lives.
pub type ActionMarks<'a> = HashMap<*const Kera, ActionMark<'a>>;

/// The marks of a lowering under way, each with its node. Lowering drops
/// nodes it marked – an inlined body it takes apart – and a node made later
/// at a dropped one's address would be read under its mark: a step that
/// changes nothing was named `vars`, after the tuple whose body had been
/// there, in one run and `Next` in another.
pub(crate) type Recorded<'a> = HashMap<*const Kera, (KeraRef, ActionMark<'a>)>;

impl<'a> Lowerer<'a> {
    /// Also mark, for the explicit-state engine, the lowered body of every
    /// definition inlined and every disjunction as written: what it needs to
    /// name a step as TLC does ([`Self::take_action_marks`]).
    #[must_use]
    pub fn with_action_names(mut self) -> Self {
        self.action_marks = Some(Recorded::default());
        self
    }

    /// The marks of what was lowered so far that is in `term`, and no more
    /// marking: a consumer that names the steps of one term lowers it, takes
    /// its marks, and pays for none of what it lowers next – the properties
    /// of a large model make a million of them.
    pub fn take_action_marks(&mut self, term: &KeraRef) -> ActionMarks<'a> {
        let mut recorded = self.action_marks.take().unwrap_or_default();
        let mut out = ActionMarks::default();
        let mut seen: crate::eval::Set<*const Kera> = crate::eval::Set::default();
        let mut stack = vec![term];
        while let Some(t) = stack.pop() {
            if seen.insert(Arc::as_ptr(t)) {
                if let Some((_, mark)) = recorded.remove(&Arc::as_ptr(t)) {
                    out.insert(Arc::as_ptr(t), mark);
                }
                stack.extend(t.children());
            }
        }
        out
    }

    /// Mark `t`: the application and the disjunction of one node are kept
    /// both, and a definition already marked is not written over – a nullary
    /// definition's body is lowered once and shared by every use, and the
    /// name it first took is the definition's own (`B == A` is entered under
    /// `A`'s name, as TLC enters it).
    pub(crate) fn mark_disjunction(&mut self, t: &KeraRef) {
        if self.action_marks.is_some() && !self.may_be_a_step(t) {
            return;
        }
        if let Some(marks) = self.action_marks.as_mut() {
            marks
                .entry(Arc::as_ptr(t))
                .or_insert_with(|| (Arc::clone(t), ActionMark::default()))
                .1
                .disjunction = true;
        }
    }

    /// Mark `t`, an operand of a disjunction as written, with where it is.
    pub(crate) fn mark_operand(&mut self, t: &KeraRef, written: Written) {
        if self.action_marks.is_some() && !self.may_be_a_step(t) {
            return;
        }
        if let Some(marks) = self.action_marks.as_mut() {
            let mark = &mut marks
                .entry(Arc::as_ptr(t))
                .or_insert_with(|| (Arc::clone(t), ActionMark::default()))
                .1;
            mark.site.get_or_insert_with(|| written.clone());
            mark.written.get_or_insert(written);
        }
    }

    /// Mark `t` with where the expression it was lowered from is written.
    pub(crate) fn mark_site(&mut self, t: &KeraRef, site: Written) {
        if self.action_marks.is_some() && !self.may_be_a_step(t) {
            return;
        }
        if let Some(marks) = self.action_marks.as_mut() {
            marks
                .entry(Arc::as_ptr(t))
                .or_insert_with(|| (Arc::clone(t), ActionMark::default()))
                .1
                .site
                .get_or_insert(site);
        }
    }

    /// Mark `t` as the lowered body of `inlined` ([`Self::mark_disjunction`]
    /// for how two marks on one node stand).
    pub(crate) fn mark_inlined(&mut self, t: &KeraRef, inlined: Inlined<'a>) {
        if self.action_marks.is_some() && !self.may_be_a_step(t) {
            return;
        }
        if let Some(marks) = self.action_marks.as_mut() {
            let mark = &mut marks
                .entry(Arc::as_ptr(t))
                .or_insert_with(|| (Arc::clone(t), ActionMark::default()))
                .1;
            match (&mark.inlined, inlined) {
                // The first definition whose body this is: what the walk
                // comes to inside it is placed there, and what is marked
                // from here on is the application.
                (None, mut inlined) => {
                    let inner = mark.site.take();
                    if let Inlined::Applied { body, at, .. } = &mut inlined {
                        *at = inner.or_else(|| body.as_ref().map(|(_, w)| w.clone()));
                    }
                    mark.inlined = Some(inlined);
                }
                // A substituted body is one action whatever it holds,
                // another instance's member above all.
                (Some(_), whole @ Inlined::Whole(_)) => {
                    mark.site = None;
                    mark.inlined = Some(whole);
                }
                // `Foo == Bar(x)`: the application is `Foo`'s body.
                (Some(_), Inlined::Applied { body, .. }) => {
                    if let Some((_, place)) = body {
                        mark.site.get_or_insert(place);
                    }
                }
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::{Arc, Inlined, Kera, KeraRef, Lowerer, Name};

    /// A mark is its node's alone: no node made after a marked one was
    /// dropped is read under its mark, wherever it is put.
    #[test]
    fn a_dropped_node_s_mark_is_no_other_node_s() {
        let node = |i: usize| -> KeraRef { Kera::Str(Name::from(format!("s{i}"))).rc() };
        let mut low = Lowerer::new().with_action_names();
        for i in 0..64 {
            low.mark_inlined(&node(i), Inlined::Whole(Name::from("vars")));
            low.mark_disjunction(&node(i));
        }
        let kept = node(64);
        low.mark_inlined(&kept, Inlined::Whole(Name::from("Kept")));
        let later: Vec<KeraRef> = (65..256).map(node).collect();
        let mut all = later;
        all.push(Arc::clone(&kept));
        let marks = low.take_action_marks(&Kera::Or(all).rc());
        assert_eq!(marks.len(), 1);
        assert_eq!(
            marks[&Arc::as_ptr(&kept)].inlined,
            Some(Inlined::Whole(Name::from("Kept")))
        );
        // It marks nothing further.
        low.mark_disjunction(&kept);
        assert!(low.take_action_marks(&kept).is_empty());
    }
}
