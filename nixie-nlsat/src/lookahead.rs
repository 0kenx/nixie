// NLSAT status (0.3.0): pub(crate), DEFERRED – retained-unwired. Lookahead is
// costly and rarely pays off in CDCL(T)/NLSAT, and its standalone propagation
// model diverges from the solver's real watched-literal BCP (it cannot see
// theory propagation). VSIDS + phase saving, already present, is the standard
// choice.
//! Lookahead decision heuristics for SAT solving.
//!
//! Lookahead is a technique that evaluates the quality of potential decision
//! variables by performing test assignments and measuring the amount of
//! propagation they cause. Variables that cause more propagation are often
//! better choices for decisions.
//!
//! Reference: "March SAT solver" and related lookahead SAT solvers

#[cfg(test)]
mod tests {}
