//! Constructor Theory for Algebraic Datatypes.
#![allow(missing_docs, reason = "Under development")]
//!
//! Implements reasoning about constructor terms including:
//! - Constructor disjointness
//! - Constructor injectivity
//! - Exhaustiveness checking
//! - Structural induction

#[cfg(test)]
#[cfg(any(test, feature = "std"))]
use crate::prelude::*;
#[cfg(test)]
use nixie_core::ast::{TermId, TermKind, TermManager};

/// Constructor theory solver.
#[cfg(test)]
pub(crate) struct ConstructorTheory {
    /// Datatype definitions
    datatypes: FxHashMap<DatatypeId, DatatypeDefinition>,
    /// Term to constructor mapping
    term_constructors: FxHashMap<TermId, ConstructorId>,
    /// Disjointness constraints
    disjointness: Vec<DisjointnessConstraint>,
    /// Injectivity constraints
    injectivity: Vec<InjectivityConstraint>,
    /// Statistics
    stats: ConstructorStats,
}

/// Datatype identifier.
pub type DatatypeId = usize;

/// Constructor identifier within a datatype.
pub type ConstructorId = (DatatypeId, usize);

/// Definition of an algebraic datatype.
#[derive(Debug, Clone)]
#[cfg(test)]
pub(crate) struct DatatypeDefinition {
    /// List of constructors
    pub constructors: Vec<ConstructorDefinition>,
    /// Whether this is a recursive datatype
    pub is_recursive: bool,
}

/// Definition of a constructor.
#[derive(Debug, Clone)]
#[cfg(test)]
pub(crate) struct ConstructorDefinition {
    /// Selectors for accessing fields
    pub selectors: Vec<SelectorDefinition>,
}

/// Definition of a selector (field accessor).
#[derive(Debug, Clone)]
#[cfg(test)]
pub(crate) struct SelectorDefinition {}

/// Disjointness constraint: C₁(args1) ≠ C₂(args2) for C₁ ≠ C₂.
#[derive(Debug, Clone)]
#[cfg(test)]
pub(crate) struct DisjointnessConstraint {}

/// Injectivity constraint: C(x₁,...,xₙ) = C(y₁,...,yₙ) ⇒ x₁=y₁ ∧ ... ∧ xₙ=yₙ.
#[derive(Debug, Clone)]
#[cfg(test)]
pub(crate) struct InjectivityConstraint {}

/// Constructor theory statistics.
#[derive(Debug, Clone, Default)]
#[cfg(test)]
pub(crate) struct ConstructorStats {
    /// Datatypes defined
    pub datatypes_defined: usize,
    /// Constructor terms analyzed
    pub terms_analyzed: usize,
    /// Disjointness conflicts found
    pub disjointness_conflicts: usize,
    /// Injectivity propagations
    pub injectivity_props: usize,
}
#[cfg(test)]
impl ConstructorTheory {
    /// Create a new constructor theory solver.
    #[cfg(test)]
    pub fn new() -> Self {
        Self {
            datatypes: FxHashMap::default(),
            term_constructors: FxHashMap::default(),
            disjointness: Vec::new(),
            injectivity: Vec::new(),
            stats: ConstructorStats::default(),
        }
    }

    /// Define a new datatype.
    #[cfg(test)]
    pub(crate) fn define_datatype(
        &mut self,
        _name: String,
        constructors: Vec<ConstructorDefinition>,
        is_recursive: bool,
    ) -> DatatypeId {
        let datatype_id = self.datatypes.len();

        self.datatypes.insert(
            datatype_id,
            DatatypeDefinition {
                constructors,
                is_recursive,
            },
        );

        self.stats.datatypes_defined += 1;

        datatype_id
    }

    /// Register a term as a constructor application.
    #[cfg(test)]
    pub(crate) fn register_constructor_term(&mut self, term: TermId, constructor: ConstructorId) {
        self.term_constructors.insert(term, constructor);
        self.stats.terms_analyzed += 1;
    }

    /// Assert equality between two constructor terms.
    #[cfg(test)]
    pub(crate) fn assert_equality(
        &mut self,
        lhs: TermId,
        rhs: TermId,
        tm: &TermManager,
    ) -> Result<Vec<(TermId, TermId)>, String> {
        // Check if both are constructor terms
        let lhs_ctor = self.term_constructors.get(&lhs);
        let rhs_ctor = self.term_constructors.get(&rhs);

        match (lhs_ctor, rhs_ctor) {
            (Some(&ctor1), Some(&ctor2)) => {
                // Both are constructors
                if ctor1.0 != ctor2.0 {
                    // Different datatypes
                    return Err("Cannot equate constructors from different datatypes".to_string());
                }

                if ctor1.1 != ctor2.1 {
                    // Different constructors - disjointness conflict
                    self.stats.disjointness_conflicts += 1;

                    self.disjointness.push(DisjointnessConstraint {});

                    return Err(format!(
                        "Disjointness conflict: constructors {:?} and {:?} are distinct",
                        ctor1, ctor2
                    ));
                }

                // Same constructor - apply injectivity
                self.stats.injectivity_props += 1;

                self.injectivity.push(InjectivityConstraint {});

                // Generate equalities for arguments
                let equalities = self.apply_injectivity(lhs, rhs, ctor1, tm)?;

                Ok(equalities)
            }
            _ => {
                // At least one is not a constructor term
                Ok(vec![])
            }
        }
    }

    /// Apply injectivity: C(x₁,...,xₙ) = C(y₁,...,yₙ) ⇒ xᵢ = yᵢ.
    #[cfg(test)]
    fn apply_injectivity(
        &self,
        lhs: TermId,
        rhs: TermId,
        _constructor: ConstructorId,
        tm: &TermManager,
    ) -> Result<Vec<(TermId, TermId)>, String> {
        let mut equalities = Vec::new();

        // Get arguments from both terms
        let lhs_args = self.get_constructor_args(lhs, tm)?;
        let rhs_args = self.get_constructor_args(rhs, tm)?;

        if lhs_args.len() != rhs_args.len() {
            return Err("Constructor argument count mismatch".to_string());
        }

        // Generate equality for each pair of arguments
        for (lhs_arg, rhs_arg) in lhs_args.iter().zip(rhs_args.iter()) {
            equalities.push((*lhs_arg, *rhs_arg));
        }

        Ok(equalities)
    }

    /// Get constructor arguments from a term.
    ///
    /// A constructor application is represented either as a native
    /// [`TermKind::DtConstructor`] or – for terms built before datatype
    /// support existed – as an uninterpreted [`TermKind::Apply`]; both carry
    /// their arguments directly.  A nullary constructor interned as a bare
    /// symbol ([`TermKind::Var`]) genuinely has no arguments.  Every other
    /// kind is *not* a constructor application, and answering `vec![]` for it
    /// would silently erase the injectivity equalities derived from it, so it
    /// is an explicit error instead.
    #[cfg(test)]
    fn get_constructor_args(&self, term: TermId, tm: &TermManager) -> Result<Vec<TermId>, String> {
        let t = tm.get(term).ok_or("term not found")?;

        match &t.kind {
            TermKind::DtConstructor { args, .. } | TermKind::Apply { args, .. } => {
                Ok(args.to_vec())
            }
            // A nullary constructor registered as a plain constant symbol.
            TermKind::Var(_) => Ok(vec![]),
            other => Err(format!(
                "term registered as a constructor application has non-constructor kind {other:?}"
            )),
        }
    }

    /// Get all constructors for a datatype.
    #[cfg(test)]
    pub(crate) fn get_constructors(
        &self,
        datatype: DatatypeId,
    ) -> Option<&[ConstructorDefinition]> {
        self.datatypes
            .get(&datatype)
            .map(|dt| dt.constructors.as_slice())
    }

    /// Check if two constructors are from the same datatype.
    #[cfg(test)]
    pub(crate) fn same_datatype(&self, c1: ConstructorId, c2: ConstructorId) -> bool {
        c1.0 == c2.0
    }
}
#[cfg(test)]
impl Default for ConstructorTheory {
    fn default() -> Self {
        Self::new()
    }
}
// Common datatype definitions

#[cfg(test)]
impl ConstructorTheory {
    /// Define boolean datatype: Bool = True | False.
    #[cfg(test)]
    pub(crate) fn define_bool(&mut self) -> DatatypeId {
        self.define_datatype(
            "Bool".to_string(),
            vec![
                ConstructorDefinition { selectors: vec![] },
                ConstructorDefinition { selectors: vec![] },
            ],
            false,
        )
    }

    /// Define natural numbers: Nat = Zero | Succ(Nat).
    #[cfg(test)]
    pub(crate) fn define_nat(&mut self) -> DatatypeId {
        self.define_datatype(
            "Nat".to_string(),
            vec![
                ConstructorDefinition { selectors: vec![] },
                ConstructorDefinition {
                    selectors: vec![SelectorDefinition {}],
                },
            ],
            true,
        )
    }

    /// Define list datatype: List = Nil | Cons(α, List).
    #[cfg(test)]
    pub(crate) fn define_list(&mut self, element_type: String) -> DatatypeId {
        self.define_datatype(
            format!("List<{}>", element_type),
            vec![
                ConstructorDefinition { selectors: vec![] },
                ConstructorDefinition {
                    selectors: vec![SelectorDefinition {}, SelectorDefinition {}],
                },
            ],
            true,
        )
    }
}

#[cfg(test)]
mod tests;
