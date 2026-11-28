use nixie_core::ast::{TermId, TermKind, TermManager};
use nixie_core::error::Result;
use nixie_core::tactic::{Goal, TacticResult};
use rustc_hash::FxHashMap;

/// Minimal BMC unrolling engine over `(init, trans, property)` formulas.
pub struct BmcEngine<'a> {
    manager: &'a mut TermManager,
}

impl<'a> BmcEngine<'a> {
    /// Create a new unrolling engine.
    pub fn new(manager: &'a mut TermManager) -> Self {
        Self { manager }
    }

    /// Unroll a transition system encoded as `(init, trans, property)` assertions.
    pub fn unroll(&mut self, assertions: &[TermId], depth: usize) -> Option<Vec<TermId>> {
        if assertions.len() < 3 {
            return None;
        }

        let init = assertions[0];
        let trans = assertions[1];
        let property = assertions[2];
        let mut flattened = Vec::with_capacity(depth.saturating_mul(2).saturating_add(2));

        flattened.push(self.rename_term(init, 0));
        for step in 0..depth {
            flattened.push(self.rename_term(trans, step));
        }
        for step in 0..=depth {
            flattened.push(self.rename_term(property, step));
        }

        Some(flattened)
    }

    /// Rename every variable occurring in `term` to its step-indexed form.
    ///
    /// The renaming is expressed as a substitution from each free variable to
    /// its `{base}@{target_step}` counterpart and then applied with
    /// [`TermManager::substitute`], which handles *every* [`TermKind`] variant
    /// exhaustively (there is deliberately no catch-all arm in the core
    /// substitution).  A previous hand-written per-kind walk had a `_ => term`
    /// fallthrough that left `Div`/`Mod`/`Neg`/`Distinct`/`Xor`/`Select`/`Store`
    /// (and their variable subterms) unrenamed, silently mixing time frames and
    /// producing wrong SAT/UNSAT results – this delegation makes it impossible
    /// for any variable to escape renaming.
    fn rename_term(&mut self, term: TermId, step: usize) -> TermId {
        // Pattern-aware: `TermManager::substitute` rewrites quantifier
        // trigger terms as well as bodies, so a variable occurring only in a
        // trigger must be in the substitution's *domain* too -- otherwise it
        // keeps its un-step-indexed name and silently mixes time frames,
        // exactly the class of bug this delegation exists to rule out.
        let vars = self.manager.free_vars_including_patterns(term);
        let mut subst: FxHashMap<TermId, TermId> = FxHashMap::default();
        for var in vars {
            let Some(node) = self.manager.get(var).cloned() else {
                continue;
            };
            let TermKind::Var(name) = node.kind else {
                continue;
            };
            let source = self.manager.resolve_str(name).to_string();
            let (base, target_step) = next_state_name(&source, step);
            let renamed = self
                .manager
                .mk_var(&format!("{base}@{target_step}"), node.sort);
            subst.insert(var, renamed);
        }
        self.manager.substitute(term, &subst)
    }
}

/// Tactic wrapper around the unrolling engine.
pub struct BmcUnrollTactic<'a> {
    manager: &'a mut TermManager,
    /// Number of transition steps to unroll.
    pub depth: usize,
}

impl<'a> BmcUnrollTactic<'a> {
    /// Create a new BMC unrolling tactic using the default depth of 5.
    pub fn new(manager: &'a mut TermManager) -> Self {
        Self { manager, depth: 5 }
    }

    /// Create a tactic with an explicit depth.
    pub fn with_depth(manager: &'a mut TermManager, depth: usize) -> Self {
        Self { manager, depth }
    }

    /// Create a tactic from an optional solver option string.
    pub fn from_option(manager: &'a mut TermManager, bmc_depth: Option<&str>) -> Self {
        let depth = bmc_depth
            .and_then(|raw| raw.parse::<usize>().ok())
            .unwrap_or(5);
        Self { manager, depth }
    }

    /// Apply BMC unrolling to a goal.
    pub fn apply_mut(&mut self, goal: &Goal) -> Result<TacticResult> {
        let mut engine = BmcEngine::new(self.manager);
        let Some(assertions) = engine.unroll(&goal.assertions, self.depth) else {
            return Ok(TacticResult::NotApplicable);
        };
        if assertions.is_empty() {
            return Ok(TacticResult::NotApplicable);
        }

        Ok(TacticResult::SubGoals(vec![Goal {
            assertions,
            precision: goal.precision,
        }]))
    }
}

fn next_state_name(source: &str, step: usize) -> (String, usize) {
    if let Some(base) = source.strip_suffix("_next") {
        (base.to_string(), step + 1)
    } else if let Some(base) = source.strip_suffix('\'') {
        (base.to_string(), step + 1)
    } else {
        (source.to_string(), step)
    }
}

#[cfg(test)]
mod tests;
