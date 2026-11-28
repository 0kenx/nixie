//! `TheoryProof` -> Alethe conversion.
//!
//! [`theory_to_alethe`] converts this crate's internal
//! [`crate::theory::TheoryProof`] (the certificate a theory solver builds
//! while it works, via [`crate::builder::TheoryProofBuilder`] or directly)
//! into an [`crate::alethe::AletheProof`], suitable for export or for
//! checking with [`crate::checker::ProofChecker::check_alethe_proof`].
//!
//! This is a **different, narrower** conversion than
//! [`crate::conversion::FormatConverter`]: that type converts between
//! *external proof-file formats* (DRAT, Alethe, LFSC) that already exist as
//! their own serialized representations, while this module bridges from
//! this crate's own internal in-progress certificate type. Despite the
//! similar names (`ConversionStats` here vs. `ConversionError`/
//! `ConversionResult` there), there is no overlap in what the two convert.
//!
//! # Rule mapping fidelity
//!
//! Most `EUF`/arithmetic/array [`crate::theory::TheoryRule`] variants have
//! an exact Alethe counterpart (see this module's `map_theory_rule_to_alethe`
//! function). Everything else -- quantifier rules, bit-vector rules, `Custom` -- maps
//! to Alethe's `ThLemma`, which is Alethe's own designated escape hatch for
//! "established by theory reasoning this proof format does not further
//! elaborate." That is not a loss of information introduced by this
//! conversion: none of those rules are semantically checked in the source
//! `TheoryProof` either (see
//! [`crate::checker::CheckerConfig::verify_conclusions`]'s doc comment), so
//! the converted proof preserves exactly the checking fidelity the source
//! proof already had.
//!
//! # Examples
//!
//! ```
//! use nixie_proof::{CheckResult, ProofChecker, TheoryProof, TheoryRule, theory_to_alethe};
//!
//! let mut theory = TheoryProof::new();
//! let xy = theory.add_axiom(TheoryRule::Custom("assert".into()), "(= x y)");
//! let yz = theory.add_axiom(TheoryRule::Custom("assert".into()), "(= y z)");
//! theory.trans(xy, yz, "x", "z");
//!
//! let alethe = theory_to_alethe(&theory).expect("well-formed proof converts");
//! assert_eq!(alethe.len(), 3);
//!
//! let mut checker = ProofChecker::new();
//! assert!(matches!(checker.check_alethe_proof(&alethe), CheckResult::Valid));
//! ```

use crate::alethe::{AletheProof, AletheRule};
use crate::conversion::{ConversionError, ConversionResult};
use crate::theory::{TheoryProof, TheoryRule, TheoryStepId};
use std::collections::HashMap;

/// Convert a theory proof to Alethe format.
///
/// This maps theory-specific rules to their Alethe equivalents.
///
/// # Errors
///
/// `TheoryProof::add_step`/`add_step_with_args` accept any
/// `Vec<TheoryStepId>` as a step's premises with no validation that those
/// IDs actually name earlier steps of *this* proof (they could be stale IDs
/// from a different `TheoryProof`, or simply fabricated). A premise ID that
/// does not resolve to an already-converted step is therefore possible, not
/// just theoretical. Silently omitting it from the Alethe step's premise
/// list -- the previous behavior -- would produce an Alethe proof whose
/// steps quietly depend on fewer premises than the source proof claims,
/// which a downstream checker could then accept as valid when the original
/// theory proof was not. This returns
/// [`ConversionError::InvalidSource`] instead.
pub fn theory_to_alethe(theory_proof: &TheoryProof) -> ConversionResult<AletheProof> {
    let mut alethe = AletheProof::new();
    let mut step_map: HashMap<TheoryStepId, u32> = HashMap::new();

    for step in theory_proof.steps() {
        // Map premise IDs to Alethe step indices; see the "# Errors" section
        // above for why an unresolved premise is a hard conversion error
        // rather than something to silently drop.
        let mut alethe_premises: Vec<u32> = Vec::with_capacity(step.premises.len());
        for &premise_id in &step.premises {
            match step_map.get(&premise_id) {
                Some(&alethe_idx) => alethe_premises.push(alethe_idx),
                None => {
                    return Err(ConversionError::InvalidSource {
                        reason: format!(
                            "theory proof step {} references premise {}, which is not an \
                             earlier step of this proof",
                            step.id.0, premise_id.0
                        ),
                    });
                }
            }
        }

        let alethe_rule = map_theory_rule_to_alethe(&step.rule);

        // Check if this is an assumption (axiom with no premises)
        let alethe_idx = if step.premises.is_empty() && is_assumption(&step.rule) {
            alethe.assume(&step.conclusion.0)
        } else {
            // Create a clause from the conclusion
            let clause = vec![step.conclusion.0.clone()];
            let args: Vec<String> = step.args.iter().map(|a| a.0.clone()).collect();

            alethe.step(clause, alethe_rule, alethe_premises, args)
        };

        step_map.insert(step.id, alethe_idx);
    }

    Ok(alethe)
}

/// Map a theory rule to its Alethe equivalent.
///
/// The wildcard arm is a deliberate, honest choice, not a shortcut: `ThLemma`
/// is Alethe's own designated escape hatch for "established by
/// theory-specific reasoning this proof format does not further elaborate"
/// (see [`crate::checker::ProofChecker`]'s documented scoping of
/// `verify_conclusions`, which never fabricates a semantic verdict for a
/// rule it cannot check). Routing every rule this crate does not have a
/// more specific Alethe counterpart for -- quantifier rules, bit-vector
/// rules, `Custom` -- to `ThLemma` therefore preserves exactly as much
/// checking fidelity as the source rule already had: none beyond structural
/// well-formedness.
fn map_theory_rule_to_alethe(rule: &TheoryRule) -> AletheRule {
    match rule {
        // EUF rules
        TheoryRule::Refl => AletheRule::Refl,
        TheoryRule::Symm => AletheRule::Symm,
        TheoryRule::Trans => AletheRule::Trans,
        TheoryRule::Cong => AletheRule::Cong,

        // Arithmetic rules
        TheoryRule::LaGeneric => AletheRule::LaGeneric,
        TheoryRule::LaTighten => AletheRule::LaTightening,
        TheoryRule::LaTotality => AletheRule::LaTotality,
        TheoryRule::LaDiseq => AletheRule::LaDisequality,

        // Array rules
        TheoryRule::ArrReadWrite1 => AletheRule::ArrayRowSame,
        TheoryRule::ArrReadWrite2 => AletheRule::ArrayRowDiff,
        TheoryRule::ArrExt => AletheRule::ArrayExt,

        // General rules
        TheoryRule::TheoryConflict => AletheRule::ThLemma,
        TheoryRule::TheoryProp => AletheRule::ThLemma,

        // Default to theory lemma -- see the doc comment above.
        _ => AletheRule::ThLemma,
    }
}

/// Check if a rule represents an assumption/axiom.
fn is_assumption(rule: &TheoryRule) -> bool {
    matches!(
        rule,
        TheoryRule::Custom(_)
            | TheoryRule::Refl
            | TheoryRule::ArrReadWrite1
            | TheoryRule::ArrConst
            | TheoryRule::LaTotality
    )
}

/// Statistics about proof conversion.
#[derive(Debug, Clone)]
pub struct ConversionStats {
    /// Number of steps in the source proof.
    pub source_steps: usize,
    /// Number of steps in the target proof.
    pub target_steps: usize,
    /// Number of assumptions/axioms.
    pub assumptions: usize,
    /// Number of inference steps.
    pub inferences: usize,
}

impl ConversionStats {
    /// Compute conversion statistics.
    #[must_use]
    pub fn compute(source: &TheoryProof, target: &AletheProof) -> Self {
        let assumptions = source
            .steps()
            .iter()
            .filter(|s| s.premises.is_empty())
            .count();

        Self {
            source_steps: source.len(),
            target_steps: target.len(),
            assumptions,
            inferences: source.len() - assumptions,
        }
    }
}

/// Convert theory proof to Alethe with statistics.
///
/// # Errors
///
/// Propagates [`theory_to_alethe`]'s error (see its "# Errors" section).
pub fn theory_to_alethe_with_stats(
    theory_proof: &TheoryProof,
) -> ConversionResult<(AletheProof, ConversionStats)> {
    let alethe = theory_to_alethe(theory_proof)?;
    let stats = ConversionStats::compute(theory_proof, &alethe);
    Ok((alethe, stats))
}

#[cfg(test)]
mod tests;
