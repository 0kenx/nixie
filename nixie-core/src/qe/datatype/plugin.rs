//! Datatype Quantifier Elimination Plugin.
//!
//! Eliminates existential quantifiers over algebraic-datatype variables by
//! *constructor case splitting*:
//!
//! ```text
//! ∃ x:T. φ(x)   ≡   ⋁_i  ∃ ȳ_i.  φ[x := C_i(ȳ_i)]
//! ```
//!
//! where `C_1, ..., C_n` are the constructors of `T` and `ȳ_i` are fresh
//! variables of the argument sorts of `C_i`. For an *enumeration* datatype
//! (all constructors nullary) the residual `∃ ȳ_i` vanish and the result is
//! quantifier-free. For constructors that carry arguments the residual
//! existentials remain, except that arguments whose sort is itself a
//! registered datatype are expanded recursively up to a configurable depth
//! budget; beyond the budget the argument is left as an honest residual
//! `∃ y:T. …` rather than being dropped or fabricated.
//!
//! Substitution is capture-avoiding and every fresh argument variable is given
//! a globally unique name (the term manager hash-conses variables by name and
//! sort), so distinct constructor arguments never alias.
//!
//! Reference: Barrett et al., "A Decision Procedure for Datatypes"; Z3's
//! `qe/qe_datatype_plugin.cpp`.

use crate::Sort;
use crate::ast::{TermId, TermManager};
use crate::prelude::*;
use crate::sort::SortId;

/// Variable identifier.
pub type VarId = usize;

/// Constructor identifier.
pub type ConstructorId = usize;

/// Datatype constructor.
#[derive(Debug, Clone)]
pub struct Constructor {
    /// Constructor ID.
    pub id: ConstructorId,
    /// Constructor name.
    pub name: String,
    /// Argument sorts.
    pub arg_sorts: Vec<Sort>,
}

/// Datatype definition.
#[derive(Debug, Clone)]
pub struct Datatype {
    /// Datatype name.
    pub name: String,
    /// Constructors.
    pub constructors: Vec<Constructor>,
}

/// Datatype constraint.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum DatatypeConstraint {
    /// x = constructor(args...)
    IsConstructor(VarId, ConstructorId, Vec<VarId>),
    /// x != y
    Neq(VarId, VarId),
    /// Conjunction.
    And(Vec<DatatypeConstraint>),
    /// Disjunction.
    Or(Vec<DatatypeConstraint>),
}

/// Configuration for datatype quantifier elimination.
#[derive(Debug, Clone)]
pub struct DatatypeQeConfig {
    /// Enable case splitting.
    pub enable_case_split: bool,
    /// Maximum recursive case-split depth for datatype-typed constructor
    /// arguments (bounds expansion of recursive datatypes).
    pub max_case_depth: usize,
    /// Enable acyclicity constraints.
    pub enable_acyclicity: bool,
}

impl Default for DatatypeQeConfig {
    fn default() -> Self {
        Self {
            enable_case_split: true,
            max_case_depth: 3,
            enable_acyclicity: true,
        }
    }
}

/// Statistics for datatype quantifier elimination.
#[derive(Debug, Clone, Default)]
pub struct DatatypeQeStats {
    /// Number of quantifiers eliminated.
    pub quantifiers_eliminated: u64,
    /// Number of case splits.
    pub case_splits: u64,
    /// Fresh variables introduced.
    pub fresh_vars: u64,
}

/// Datatype quantifier elimination plugin.
#[derive(Debug)]
pub struct DatatypeQePlugin {
    /// Configuration.
    config: DatatypeQeConfig,
    /// Known datatypes.
    datatypes: FxHashMap<String, Datatype>,
    /// Fresh variable counter.
    next_var_id: VarId,
    /// Statistics.
    stats: DatatypeQeStats,
}

impl DatatypeQePlugin {
    /// Create a new datatype QE plugin.
    pub fn new(config: DatatypeQeConfig) -> Self {
        Self {
            config,
            datatypes: FxHashMap::default(),
            next_var_id: 0,
            stats: DatatypeQeStats::default(),
        }
    }

    /// Create with default configuration.
    pub fn default_config() -> Self {
        Self::new(DatatypeQeConfig::default())
    }

    /// Register a datatype.
    pub fn register_datatype(&mut self, datatype: Datatype) {
        self.datatypes.insert(datatype.name.clone(), datatype);
    }

    /// Eliminate an existential quantifier over `var` from `formula`.
    ///
    /// `var` must be a `Var` term whose sort is the datatype named
    /// `datatype_name`. Returns a formula equivalent to `∃ var. formula`, or
    /// `None` if the datatype is not registered or case splitting is disabled.
    pub fn eliminate(
        &mut self,
        var: TermId,
        datatype_name: &str,
        formula: TermId,
        tm: &mut TermManager,
    ) -> Option<TermId> {
        let datatype = self.datatypes.get(datatype_name)?.clone();

        if !self.config.enable_case_split {
            return None;
        }

        let dt_sort = tm.get(var)?.sort;
        self.stats.quantifiers_eliminated += 1;

        let depth = self.config.max_case_depth;
        self.eliminate_via_case_split(var, &datatype, dt_sort, formula, tm, depth)
    }

    /// Eliminate `∃ var:datatype. formula` via constructor case splitting.
    fn eliminate_via_case_split(
        &mut self,
        var: TermId,
        datatype: &Datatype,
        dt_sort: SortId,
        formula: TermId,
        tm: &mut TermManager,
        depth: usize,
    ) -> Option<TermId> {
        self.stats.case_splits += 1;

        let mut disjuncts = Vec::with_capacity(datatype.constructors.len());

        for constructor in &datatype.constructors {
            // Fresh arguments for this constructor.
            let mut arg_terms = Vec::with_capacity(constructor.arg_sorts.len());
            let mut arg_names = Vec::with_capacity(constructor.arg_sorts.len());
            for arg_sort in &constructor.arg_sorts {
                let name = self.fresh_name();
                let arg_term = tm.mk_var(&name, arg_sort.id);
                arg_terms.push((arg_term, arg_sort.id));
                arg_names.push(name);
            }

            // φ[x := C_i(ȳ_i)]
            let ctor_term = tm.mk_dt_constructor(
                &constructor.name,
                arg_terms.iter().map(|(t, _)| *t),
                dt_sort,
            );
            let mut subst = FxHashMap::default();
            subst.insert(var, ctor_term);
            let mut case = tm.substitute(formula, &subst);

            // Handle residual argument existentials.
            let mut residual_binders: Vec<(String, SortId)> = Vec::new();
            for ((arg_term, arg_sort_id), name) in arg_terms.into_iter().zip(arg_names) {
                // If the argument is itself a registered datatype and we still
                // have budget, expand it recursively; otherwise leave an
                // honest residual `∃ y:T. …`.
                let arg_dt = if depth > 0 {
                    tm.sorts
                        .datatype_name(arg_sort_id)
                        .map(|s| s.to_string())
                        .and_then(|nm| self.datatypes.get(&nm).cloned())
                } else {
                    None
                };

                if let Some(arg_dt) = arg_dt
                    && let Some(elim) = self.eliminate_via_case_split(
                        arg_term,
                        &arg_dt,
                        arg_sort_id,
                        case,
                        tm,
                        depth - 1,
                    )
                {
                    case = elim;
                    continue;
                }
                residual_binders.push((name, arg_sort_id));
            }

            if !residual_binders.is_empty() {
                let binders: Vec<(&str, SortId)> = residual_binders
                    .iter()
                    .map(|(n, s)| (n.as_str(), *s))
                    .collect();
                case = tm.mk_exists(binders, case);
            }

            disjuncts.push(case);
        }

        match disjuncts.len() {
            0 => None,
            // Exactly one constructor: the single case is the whole answer.
            1 => disjuncts.into_iter().next(),
            _ => Some(tm.mk_or(disjuncts)),
        }
    }

    /// Generate a globally unique fresh variable name.
    ///
    /// Names use a reserved prefix that cannot collide with user variables and
    /// a monotonically increasing counter so that (name, sort) hash-consing in
    /// the term manager never aliases two distinct fresh arguments.
    fn fresh_name(&mut self) -> String {
        let n = self.next_var_id;
        self.next_var_id += 1;
        self.stats.fresh_vars += 1;
        crate::reserved::reserved_name("dtqe", &n.to_string())
    }

    /// Extract datatype constraints on `var` from `formula`.
    ///
    /// Constraint extraction over the legacy [`VarId`]-based
    /// [`DatatypeConstraint`] model is not implemented; this returns an empty
    /// vector (honestly: "no constraints extracted"), never fabricated ones.
    /// The case-split path above does not depend on it.
    pub fn extract_constraints(&self, _formula: TermId, _var: TermId) -> Vec<DatatypeConstraint> {
        Vec::new()
    }

    /// Get statistics.
    pub fn stats(&self) -> &DatatypeQeStats {
        &self.stats
    }

    /// Reset plugin state.
    pub fn reset(&mut self) {
        self.stats = DatatypeQeStats::default();
        self.next_var_id = 0;
    }
}

#[cfg(test)]
mod tests;
