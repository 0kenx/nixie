//! A counterexample: the states a behaviour passes through.

/// One state of a counterexample: every `VARIABLE`, by name.
///
/// A `HashMap` because it is what `nixie-tla`'s evaluator binds names from;
/// [`Trace`]'s `Display` sorts, so what a reader sees is still deterministic.
pub type State = nixie_tla::Env;

/// A counterexample: the states a behaviour passes through.
///
/// `states[0]` satisfies `Init`, `states[k]` and `states[k+1]` are related by
/// `Next`, and the invariant fails in the last one.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Trace {
    /// The states, in order. Never empty.
    pub states: Vec<State>,
}

impl Trace {
    /// The number of `Next` steps the trace takes.
    #[must_use]
    pub fn steps(&self) -> usize {
        self.states.len().saturating_sub(1)
    }
}

impl std::fmt::Display for Trace {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        for (i, s) in self.states.iter().enumerate() {
            writeln!(f, "State {i}:")?;
            let mut names: Vec<&nixie_tla::Name> = s.keys().collect();
            names.sort();
            for name in names {
                if let Some(v) = s.get(name) {
                    writeln!(f, "  /\\ {name} = {v}")?;
                }
            }
        }
        Ok(())
    }
}
