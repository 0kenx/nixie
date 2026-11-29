//! The string part of a published model.
//!
//! The ground string decision procedure and the scans that feed it are the
//! string theory's (`nixie_theories::string::ground_check`); what stays here
//! is the publication: turning a verified assignment into entries of the
//! solver's [`Model`], and completing the string variables the search left
//! open with the EUF classes the search decided.

use crate::prelude::*;
use nixie_core::ast::{TermId, TermKind, TermManager};
use nixie_theories::string::solve_ground_string_model;

use super::Solver;
use super::types::Model;

impl Solver {
    /// Attempt to decide the ground string fragment by constructing and
    /// *verifying* a concrete model with the string theory's ground solver
    /// ([`nixie_theories::string::solve_ground_string_model`]).
    ///
    /// Returns `true` only when a concrete assignment to every string variable
    /// makes the whole assertion set evaluate to `true` – a sound `Sat`
    /// certificate. When no such witness is found within the search bounds it
    /// returns `false`, and the caller keeps the honest `Unknown` verdict.
    ///
    /// On success the verified witness is *published* as the solver's model, so
    /// a following `(get-value ...)` / `(get-model)` reports real string values
    /// instead of `(error "No model available")`.  This path never runs the SAT
    /// core, so nothing else would populate the model.
    pub(super) fn ground_string_model_sat(&mut self, manager: &mut TermManager) -> bool {
        let Some(assignment) = solve_ground_string_model(manager, &self.asserted.assertions) else {
            return false;
        };
        let mut model = Model::new();
        for (term, value) in assignment {
            let value_term = manager.mk_string_lit(&value);
            model.set(term, value_term);
        }
        self.outcome.model = Some(model);
        true
    }

    /// Fill in the string part of a model built by the CDCL(T) core.
    ///
    /// The core carries no string theory, so string-sorted variables never get a
    /// value from the SAT / arithmetic / bit-vector extraction passes and
    /// `(get-value (s))` would echo `s` back unevaluated.  The ground string
    /// decision procedure supplies one, and only ever returns an assignment it
    /// has verified against *every* assertion, so the published values are
    /// consistent with the formula.  Existing entries are never overwritten.
    ///
    /// The ground procedure's evaluator only knows string variables, so it
    /// declines to certify anything whose assertions also mention a free
    /// Boolean / arithmetic variable.  In that case fall back to the values that
    /// the unconditional equalities *force* – still sound, just narrower.
    /// What neither path covers is a string variable the rest of the problem
    /// constrained only through *another* theory – the TLA+ front end's
    /// `tcolor \in {"white", "black"}` is `(set.member tcolor …)` decided false,
    /// which forces `tcolor` ≠ both literals without ever equating it to one.
    /// A variable left unassigned by both passes gets a **globally fresh**
    /// string literal, distinct from every string literal in the problem.
    /// Freshness is the whole argument: such a variable can only be constrained
    /// by equalities (already covered above), by disequalities, or by finite-set
    /// membership over literals, and a value equal to no literal in the problem
    /// satisfies all three simultaneously.  A `Sat` verdict's model may assign
    /// any consistent value to a variable the search left open, and this is
    /// that value – recorded as a *default*, like the integer completion's `0`,
    /// so consumers can tell a solved value from a chosen one.
    pub(super) fn extract_string_model(&self, model: &mut Model, manager: &mut TermManager) {
        if !self.goal().has_string_sorted_var(manager) {
            return;
        }
        if let Some(assignment) = solve_ground_string_model(manager, &self.asserted.assertions) {
            for (term, value) in assignment {
                if model.get(term).is_none() {
                    let value_term = manager.mk_string_lit(&value);
                    model.set(term, value_term);
                }
            }
            return;
        }
        let forced: Vec<(TermId, String)> = self
            .goal()
            .forced_string_values(manager)
            .into_iter()
            .filter(|(term, _)| {
                matches!(manager.get(*term).map(|t| &t.kind), Some(TermKind::Var(_)))
            })
            .collect();
        for (term, value) in forced {
            if model.get(term).is_none() {
                let value_term = manager.mk_string_lit(&value);
                model.set(term, value_term);
            }
        }
        self.complete_string_model(model, manager);
    }

    /// Assign a value to every still-unassigned string-sorted variable in the
    /// assertion set: the EUF class's value where the class has one, and
    /// otherwise a **globally fresh** string literal.  See
    /// [`Self::extract_string_model`] for the soundness argument.
    ///
    /// Classes matter because a decided equality merges the two terms in EUF
    /// *before* the model is built – including the conditional equalities a
    /// lifted `ite` contributes (`v = t` once `c` is decided).  A completion
    /// that ignored them would publish two different values for one EUF
    /// class, contradicting an equality the search itself decided: the
    /// `EWD840.tla` shape, where `tcolor'` merges with `tcolor` through the
    /// `IF` branch the SAT core picked.
    fn complete_string_model(&self, model: &mut Model, manager: &mut TermManager) {
        // Every string literal in the problem, so "fresh" can be checked
        // against it, and every unassigned string variable, in `TermId` order
        // so the completion is reproducible.
        let mut literals: FxHashSet<String> = FxHashSet::default();
        let mut open_vars: Vec<TermId> = Vec::new();
        let mut visited: FxHashSet<TermId> = FxHashSet::default();
        let mut stack: Vec<TermId> = self.asserted.assertions.clone();
        while let Some(term) = stack.pop() {
            if !visited.insert(term) {
                continue;
            }
            let Some(term_data) = manager.get(term) else {
                continue;
            };
            match &term_data.kind {
                TermKind::StringLit(s) => {
                    literals.insert(s.clone());
                }
                TermKind::Var(_)
                    if self.goal().is_string_sorted(term, manager) && model.get(term).is_none() =>
                {
                    open_vars.push(term);
                }
                _ => {}
            }
            nixie_core::ast::traversal::structural_children(&term_data.kind, &mut stack);
        }
        if open_vars.is_empty() {
            return;
        }
        open_vars.sort_unstable_by_key(|t| t.0);
        open_vars.dedup();
        // Group the string-sorted terms that matter by EUF class: a class
        // with a literal (or an already-published value) hands that value to
        // every open member; a class with none takes one fresh literal for
        // all of its members.
        let mut class_of: FxHashMap<TermId, u32> = FxHashMap::default();
        let mut class_value: FxHashMap<u32, String> = FxHashMap::default();
        let mut root_of = |term: TermId| -> Option<u32> {
            match class_of.get(&term) {
                Some(c) => Some(*c),
                None => {
                    let node = self.euf.term_to_node(term)?;
                    let root = self.euf.find_immutable(node);
                    class_of.insert(term, root);
                    Some(root)
                }
            }
        };
        // Published values first, so a class inherits one over a bare literal.
        for (&term, &value) in model.assignments().iter() {
            if !self.goal().is_string_sorted(term, manager) {
                continue;
            }
            if let Some(TermKind::StringLit(s)) = manager.get(value).map(|t| &t.kind) {
                if let Some(root) = root_of(term) {
                    class_value.entry(root).or_insert_with(|| s.clone());
                }
            }
        }
        // Literals in the assertions, next.
        for term in visited.iter().copied() {
            if let Some(TermKind::StringLit(s)) = manager.get(term).map(|t| &t.kind).cloned() {
                if let Some(root) = root_of(term) {
                    class_value.entry(root).or_insert_with(|| s);
                }
            }
        }
        let mut counter = 0usize;
        for var in open_vars {
            let value = match root_of(var).and_then(|r| class_value.get(&r).cloned()) {
                Some(v) => v,
                None => {
                    let mut candidate = format!("@unconstrained_str_{counter}");
                    while literals.contains(&candidate) {
                        counter += 1;
                        candidate = format!("@unconstrained_str_{counter}");
                    }
                    // Reserved for the whole class: two members of one EUF
                    // class must not be completed to different values, and
                    // two *different* classes get distinct values so any
                    // undecided comparison between them stays free rather
                    // than being accidentally settled.
                    literals.insert(candidate.clone());
                    counter += 1;
                    if let Some(root) = root_of(var) {
                        class_value.insert(root, candidate.clone());
                    }
                    candidate
                }
            };
            let value_term = manager.mk_string_lit(&value);
            model.set_default(var, value_term);
        }
    }
}
