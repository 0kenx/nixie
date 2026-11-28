// NLSAT status (0.3.0): pub(crate), DEFERRED – retained-unwired. Sound but
// marginal: its isolated unit propagation over a supplied clause set duplicates
// the goal of vivification (which IS wired, and runs against the solver's real
// BCP), with lower real strength. Prefer vivification.
//! Asymmetric Literal Addition (ALA) for clause strengthening.
//!
//! ALA is a preprocessing technique that strengthens clauses by performing
//! unit propagation on the negation of a clause and checking if any literals
//! can be added to strengthen it.
//!

//! Reference: "Asymmetric Branching" by Heule et al. (SAT 2011)
#[cfg(test)]
mod tests {}
