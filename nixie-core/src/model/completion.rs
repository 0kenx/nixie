//! Model Completion
//!
//! Completes partial models with default values for undefined terms.

use super::{Model, ValueFactory, ValueFactoryConfig};
#[cfg(test)]
use crate::ast::traversal::get_children;
use crate::ast::{TermId, TermKind, TermManager};
use crate::prelude::HashSet;
#[cfg(any(test, not(feature = "std")))]
use crate::prelude::*;
use crate::sort::SortKind;

/// Configuration for model completion
#[derive(Debug, Clone)]
pub struct ModelCompletionConfig {
    /// Use minimal values (0, false, etc.) rather than the alternate
    /// "maximal" ones (1, true, ...). Drives the internal [`ValueFactory`]'s
    /// [`ValueFactoryConfig::zero_numerics`].
    pub use_minimal: bool,
    /// Whether to assign a default value to an unassigned uninterpreted
    /// function application (a [`crate::ast::TermKind::Apply`] term – this
    /// also covers the regex sublanguage, which lowers to `Apply` under the
    /// hood; see `TermManager::mk_regex_op`). When `false`, such terms are
    /// left unassigned and recorded in `ModelCompletion::incomplete_terms`
    /// instead.
    pub complete_functions: bool,
    /// Whether to assign a default value to an unassigned Array-sorted term.
    /// When `false`, such terms are left unassigned and recorded in
    /// `ModelCompletion::incomplete_terms` instead.
    pub complete_arrays: bool,
}

impl Default for ModelCompletionConfig {
    fn default() -> Self {
        Self {
            use_minimal: true,
            complete_functions: true,
            complete_arrays: true,
        }
    }
}

/// Model completion utility
#[derive(Debug)]
pub struct ModelCompletion {
    config: ModelCompletionConfig,
    factory: ValueFactory,
    completed: HashSet<TermId>,
    /// Terms `complete`/`complete_variables` attempted but could not assign a
    /// value to, either because their sort has no sound default
    /// ([`ValueFactory::default_value`] returned `None` – an unresolved sort
    /// parameter or a datatype sort) or because `complete_functions` /
    /// `complete_arrays` deliberately excluded them. Reset by [`Self::reset`].
    incomplete: HashSet<TermId>,
}

impl ModelCompletion {
    /// Create a new model completion utility
    pub fn new() -> Self {
        Self::with_config(ModelCompletionConfig::default())
    }

    /// Create with custom configuration
    pub fn with_config(config: ModelCompletionConfig) -> Self {
        // `use_minimal` used to be stored and never read; it now drives the
        // internal factory's `zero_numerics`, exactly the knob it names.
        let factory_config = ValueFactoryConfig {
            zero_numerics: config.use_minimal,
            ..ValueFactoryConfig::default()
        };
        Self {
            config,
            factory: ValueFactory::with_config(factory_config),
            completed: HashSet::new(),
            incomplete: HashSet::new(),
        }
    }

    /// Get the configuration
    pub fn config(&self) -> &ModelCompletionConfig {
        &self.config
    }

    /// Terms that could not be (or, per `complete_functions` /
    /// `complete_arrays`, deliberately were not) assigned a default value by
    /// the most recent `complete` / `complete_variables` run.
    #[cfg(test)]
    pub(crate) fn incomplete_terms(&self) -> impl Iterator<Item = TermId> + '_ {
        self.incomplete.iter().copied()
    }

    /// Complete a model by assigning default values to undefined terms
    pub fn complete(&mut self, model: &mut Model, terms: &[TermId], manager: &TermManager) {
        self.completed.clear();

        for &term in terms {
            if !model.has(term) && !self.completed.contains(&term) {
                self.complete_term(model, term, manager);
            }
        }
    }

    /// Complete a single term with a default value
    fn complete_term(&mut self, model: &mut Model, term: TermId, manager: &TermManager) {
        if self.completed.contains(&term) || model.has(term) {
            return;
        }

        self.completed.insert(term);

        // Use the term's *actual* sort (`Term::sort`, assigned correctly
        // at construction time by `TermManager`/`SortManager`) rather than
        // re-deriving a guess from the term's `TermKind`. The previous
        // `infer_sort` helper matched only a handful of `TermKind`
        // variants against hardcoded sort-id constants (`SortId(5)` for
        // any bitvector op, `SortId(100)` as a catch-all "uninterpreted"
        // fallback) that do not correspond to how sorts are actually
        // interned (bitvector/array/uninterpreted sorts get whatever id
        // they happened to be interned under, not a fixed magic number).
        // It also had no arm for `TermKind::Var(_)` at all, so every
        // variable completed via `complete_variables` silently fell
        // through to the wrong `SortId(100)` default – assigning it an
        // essentially arbitrary uninterpreted value regardless of its real
        // declared sort (Bool, Int, BitVec, ...).
        let Some(t) = manager.get(term) else {
            self.incomplete.insert(term);
            return;
        };

        // `complete_functions` / `complete_arrays` used to be stored and
        // never read: any config value produced identical behaviour. Both
        // now decide *whether* to default this term at all, before asking
        // `ValueFactory` *what* the default should be.
        if matches!(t.kind, TermKind::Apply { .. }) && !self.config.complete_functions {
            self.incomplete.insert(term);
            return;
        }
        let is_array_sort = matches!(
            manager.sorts.get(t.sort).map(|s| &s.kind),
            Some(SortKind::Array { .. })
        );
        if is_array_sort && !self.config.complete_arrays {
            self.incomplete.insert(term);
            return;
        }

        match self.factory.default_value(t.sort, &manager.sorts) {
            Some(value) => {
                model.assign(term, value);
            }
            // Genuinely cannot be defaulted (e.g. a datatype or unresolved
            // sort-parameter sort) – leave it unassigned rather than
            // fabricate a plausible-looking wrong value.
            None => {
                self.incomplete.insert(term);
            }
        }
    }

    /// Complete all variables in a formula
    #[cfg(test)]
    pub(crate) fn complete_variables(
        &mut self,
        model: &mut Model,
        root: TermId,
        manager: &TermManager,
    ) {
        let mut visited = HashSet::new();
        let mut worklist = vec![root];

        while let Some(term) = worklist.pop() {
            if visited.contains(&term) {
                continue;
            }
            visited.insert(term);

            if let Some(t) = manager.get(term) {
                match &t.kind {
                    TermKind::Var(_) => {
                        if !model.has(term) {
                            self.complete_term(model, term, manager);
                        }
                    }
                    _ => {
                        // Add children to worklist based on term kind
                        self.add_children(&t.kind, &mut worklist);
                    }
                }
            }
        }
    }

    /// Add children of a term kind to the worklist.
    ///
    /// Delegates to the crate's single [`get_children`] definition, which
    /// matches every [`TermKind`] variant exhaustively. This function used to
    /// carry its own partial match with a `_ => {}` catch-all covering roughly
    /// twenty of the ~110 variants: every other kind – `Select`/`Store`,
    /// `Apply`, `Concat` and the rest of the string ops, all of the
    /// floating-point ops, quantifier bodies, datatype constructors and
    /// selectors – reported *no children at all*, so `complete_variables`
    /// silently never reached the variables underneath them and left them
    /// unassigned in the completed model. Adding a `TermKind` variant is now a
    /// compile error in one place instead of a silent gap here.
    #[cfg(test)]
    fn add_children(&self, kind: &TermKind, worklist: &mut Vec<TermId>) {
        worklist.extend(get_children(kind));
    }

    /// Reset completion state
    pub fn reset(&mut self) {
        self.completed.clear();
        self.incomplete.clear();
    }

    /// Number of terms completed
    #[cfg(test)]
    pub(crate) fn num_completed(&self) -> usize {
        self.completed.len()
    }
}

impl Default for ModelCompletion {
    fn default() -> Self {
        Self::new()
    }
}

#[cfg(test)]
mod tests;
