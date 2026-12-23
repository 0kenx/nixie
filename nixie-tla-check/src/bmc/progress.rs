//! Unbounded liveness by a **ranking function** (issue #29, step 6): the
//! progress rule for `[](p => <> q)` under a fairness assumption, each of
//! its conditions a safety property that `nixie-spacer` proves by PDR.
//!
//! The explicit state graph (`prove`, issue #48) answers the unbounded
//! question for a model whose state space is finite. For one whose is not –
//! an unbounded counter, a set that grows – the question still has an
//! answer, and this is the classical way to reach it (Manna and Pnueli's
//! progress rule; *Specifying Systems*, the `WF` rule for `~>`):
//!
//! To prove `[](p => <> q)` under `WF_v(A)` or `SF_v(A)`, find a ranking
//! function `δ` into the naturals such that, on every reachable step:
//!
//! | | condition | why |
//! |---|---|---|
//! | V1 | `p ∧ ¬q => δ ≥ 0` | the descent is bounded below |
//! | V2 | `p ∧ ¬q ∧ ⟨A⟩_v => δ' < δ` | a helpful step descends |
//! | V3 | `p ∧ ¬q ∧ ¬⟨A⟩_v => (p' ∨ q') ∧ δ' ≤ δ` | any other step keeps the pending condition, or reaches `q`, and never ascends |
//! | V4 | `p ∧ ¬q ∧ ⟨A⟩_v => p' ∨ q'` | a helpful step keeps the pending condition, or reaches `q` |
//! | V5 | `p ∧ ¬q => ENABLED ⟨A⟩_v` | the helpful action is enabled wherever the property is pending |
//!
//! The argument: a behaviour that reaches `p` and never `q` stays in
//! `p ∧ ¬q` from then on (V3, V4), `A` is enabled throughout (V5) and so,
//! by the fairness, taken infinitely often; `δ` never increases (V3), so it
//! decreases without bound (V2), below zero (V1) – a contradiction. The
//! pending condition is `p ∧ ¬q` itself: the rule in its simplest form,
//! which asks `p` to be stable under the steps that do not reach `q`.
//!
//! # How the conditions are proved
//!
//! Each is a safety property of `Init /\ [][Next]_v`, and each is handed to
//! `nixie-spacer` as a Constrained Horn Clause system whose one predicate
//! is the invariant: `Init(x) => Inv(x)`, `Inv(x) ∧ Next(x, w, x') =>
//! Inv(x')`, and the query `Inv(x) ∧ Bad(x, w, x') => false` whose bad
//! state is the condition's negation (a step condition's bad state
//! conjoins `Next`, its successor and witnesses existential in the body).
//! `Safe` is the condition; `Unsafe` a reachable step that refutes it, for
//! this `δ`; `Unknown` the budget, or the solver. PDR finds the inductive
//! invariant each condition needs (`x ≤ N` behind V1 of `δ = N - x`); no
//! invariant is written by hand or trusted from anywhere.
//!
//! V5 is a statement about **every** successor, a universal the bad state
//! carries as one quantifier: `∀ x', w: ¬⟨A⟩_v(x, w, x')`. PDR's frames stay
//! quantifier-free (the bad state is evaluated by the SMT solver, its cube
//! read off the current state); a model the solver cannot decide is
//! `Unknown`, as everywhere else.
//!
//! # The ranking function
//!
//! A linear combination of the model's integer state variables, its integer
//! `CONSTANT`s and the cardinalities of its set-valued variables and
//! `CONSTANT`s, with coefficients in `-2..=2` and at most three of them
//! nonzero, tried simplest first (one term, then two, then three), at most
//! [`MAX_CANDIDATES`] of them. A candidate refuted on any condition is
//! dropped; the first that clears all five is the proof. None clearing them
//! is `Unknown` – a function outside the family, or a property the rule
//! above does not reach (an unstable `p`), not a verdict either way.
//!
//! # The frames
//!
//! A quantifier the encoding instantiated over a frame is exact only while
//! the variable holds no member outside its universe. The explicit proof
//! asks that of every enumerated state; here `v ⊄ U_v` is a bad **state**
//! of each system, so one proof covers every reachable state – or the
//! proof is `Unknown`, as `--paranoid` would have refused.
//!
//! # What it refuses, by name
//!
//! * A property that is not `[](p => <> q)` (`p ~> q`), `[]<>q` or `<>q`.
//! * A specification with no fairness assumption in force, or one whose
//!   guard (`c ∈ P` of an instantiated clause) the assumptions do not imply
//!   for every value of the constants: a fairness the specification does not
//!   give cannot be used, and a proof that used one would prove nothing.
//! * An assumption dropped, a configuration line unapplied, a free variable
//!   of the encoding this proof cannot place (a term at step `k ≥ 2`), more
//!   than [`MAX_FEATURES`] integer features.
//!
//! The helpful action is every assumed instance's step at once, then each
//! instance on its own: with all of them, a behaviour stuck in `p ∧ ¬q`
//! has *some* instance enabled once its state stops changing (V5 over the
//! disjunction), and that instance's own `WF` forces it; with one, a model
//! where the instances do not all descend the same `δ` still has a proof.

use std::collections::BTreeMap;
use std::sync::Arc;

use nixie_core::{SortId, TermId, TermManager};
use nixie_spacer::chc::{ChcSystem, PredicateApp};
use nixie_spacer::pdr::{Spacer, SpacerConfig, SpacerResult};
use nixie_tla::kera::{Kera, KeraRef, Name, Temporal};

use super::{Bmc, Outcome, SetupError};
use crate::fairness::Instance;
use nixie_tla_explicit::lasso::Stop;

/// The most ranking functions a proof tries.
pub const MAX_CANDIDATES: usize = 96;
/// The most integer features (variables, constants, cardinalities) a
/// ranking function is built from.
pub const MAX_FEATURES: usize = 8;
/// The largest absolute value of a coefficient.
const MAX_COEFFICIENT: i64 = 2;
/// The most nonzero coefficients a candidate carries.
const MAX_TERMS: usize = 3;

type Res<T> = Result<T, Stop>;

/// A linear ranking function: the features with their coefficients.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Ranking {
    terms: Vec<(i64, Feature)>,
}

/// One quantity a ranking function is built from.
#[derive(Debug, Clone, PartialEq, Eq)]
struct Feature {
    /// How it is named to the reader (`x`, `N`, `|done|`).
    rendered: String,
    /// The SMT term in the current state.
    cur: TermId,
    /// The SMT term in the next state (the same term for a `CONSTANT`).
    next: TermId,
}

impl Ranking {
    /// The function as the reader sees it: `N - x`, `|Node| - |done|`.
    #[must_use]
    pub fn render(&self) -> String {
        let mut out = String::new();
        for (c, f) in &self.terms {
            if out.is_empty() {
                if *c < 0 {
                    out.push('-');
                }
            } else {
                out.push_str(if *c < 0 { " - " } else { " + " });
            }
            let c = c.unsigned_abs();
            if c != 1 {
                out.push_str(&c.to_string());
                out.push('*');
            }
            out.push_str(&f.rendered);
        }
        if out.is_empty() {
            out.push('0');
        }
        out
    }

    /// The function's value at a step, as an SMT term.
    fn at(&self, next: bool, tm: &mut TermManager) -> TermId {
        let mut parts = Vec::with_capacity(self.terms.len());
        for (c, f) in &self.terms {
            let t = if next { f.next } else { f.cur };
            let part = if *c == 1 {
                t
            } else if *c == -1 {
                let zero = tm.mk_int(0);
                tm.mk_sub(zero, t)
            } else {
                let k = tm.mk_int(*c);
                tm.mk_mul([k, t])
            };
            parts.push(part);
        }
        match parts.len() {
            0 => tm.mk_int(0),
            1 => parts[0],
            _ => tm.mk_add(parts),
        }
    }
}

/// The property in the rule's shape.
struct Pending {
    p: KeraRef,
    q: KeraRef,
}

/// Everything the conditions are built from, encoded once: the rules of
/// the two systems every condition uses, and where every free variable of
/// the encoding lives.
///
/// Two shapes of system, because `nixie-spacer`'s engine takes a bad
/// **state** (a query rule's constraint becomes a state fact, so it may
/// carry no variable of its own):
///
/// * *plain* – the state is `(x, c)`, the state variables with the
///   witnesses of `Init`'s existentials; `Init(x, c) => Inv(x, c)`,
///   `Inv(x, c) ∧ Next(x, w, x') => Inv(x', c)`. A state condition (`V1`,
///   `V5`) is asked of it.
/// * *augmented* – the state is a step, `(x, x', w, c)`; the initial
///   states are the first steps, `Init(x, c) ∧ Next(x, w, x') => Inv(…)`,
///   and a transition applies `Next` again, `Inv(x, x', w, c) ∧ Next(x',
///   w', x'') => Inv(x', x'', w', c)`. A step condition (`V2`–`V4`) is a
///   state condition of it: no reachable step refutes the condition exactly
///   when no reachable augmented state does.
struct Clauses {
    /// The plain system's rules, their side constraints folded in.
    init: TermId,
    transition: TermId,
    /// The augmented system's rules.
    init_step: TermId,
    transition_step: TermId,
    /// The predicate's arguments in each shape, by SMT name with the term:
    /// the plain state, and the augmented one.
    args: [Vec<(String, TermId)>; 2],
    /// For each augmented argument, the name it has one transition later
    /// (`x@0` becomes `x@1`, a witness `c@0` becomes `c@1`, a rigid name
    /// stays).
    shifted: Vec<String>,
    /// The plain shape's arguments one transition later.
    shifted_plain: Vec<String>,
    /// Every free variable of the encoding, by SMT name: the sorts.
    names: BTreeMap<String, TermId>,
    /// The side constraints the encoder accumulated.
    sides: Vec<TermId>,
}

/// Which system a condition is asked of.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Shape {
    /// The state is `(x, c)`.
    Plain,
    /// The state is a step, `(x, x', w, c)`.
    Augmented,
}

/// What one condition's system said.
#[derive(Debug)]
enum Verdict {
    /// No reachable state or step refutes the condition.
    Safe,
    /// A reachable state or step refutes it.
    Refuted,
    /// Neither, within the budget.
    Undecided(String),
}

/// The system's budget: frames, proof obligations and SMT queries – counts,
/// so the same model gives the same answer on any machine.
fn budget() -> SpacerConfig {
    SpacerConfig {
        max_level: 32,
        max_pobs: 4_000,
        max_smt_queries: 40_000,
        use_inductive_gen: true,
        use_cegar: false,
        verbosity: 0,
    }
}

impl Bmc {
    /// Prove the temporal property over **every** behaviour of the
    /// specification by a ranking function (issue #29, step 6) – for a model
    /// whose state space need not be finite.
    ///
    /// A temporal pass only, like [`Bmc::prove`]: the property must be
    /// `p ~> q` (or `[]<>q`, `<>q`) and a `WF`/`SF` clause must be in force.
    /// Each condition of the progress rule is proved by `nixie-spacer`; the
    /// ranking function is searched over a linear family.
    ///
    /// * [`Outcome::ProvedByRanking`] – the property holds of every
    ///   behaviour under the stated fairness, by the ranking function named.
    /// * [`Outcome::Unknown`] – anything the proof could not establish, with
    ///   the reason: an unsupported property, no fairness in force, a
    ///   condition no candidate satisfied (the refuting condition named), a
    ///   budget, a free variable the proof cannot place.
    ///
    /// # Errors
    ///
    /// [`SetupError::Encode`] when a formula has no encoding.
    pub fn prove_progress(&mut self, tm: &mut TermManager) -> Result<Outcome, SetupError> {
        match self.prove_progress_inner(tm) {
            Ok(o) => Ok(o),
            Err(Stop::Unknown(why)) => Ok(Outcome::Unknown(why)),
            Err(Stop::Setup(e)) => Err(e),
        }
    }

    fn prove_progress_inner(&mut self, tm: &mut TermManager) -> Res<Outcome> {
        let Some(lasso) = self.lasso.clone() else {
            return Err(
                "a ranking-function proof is for a temporal property (--temporal, or PROPERTY \
                        in the configuration)"
                    .into(),
            );
        };
        // The preconditions a proof may not do without.
        if self.dropped_setup > 0 {
            return Err(format!(
                "{} assumption(s) could not be lowered, typed or encoded; a proof cannot rest \
                 on a weakened specification",
                self.dropped_setup
            )
            .into());
        }
        if !self.unapplied_config.is_empty() {
            return Err(format!(
                "the configuration has lines this checker did not apply ({}); a proof cannot \
                 rest on a specification that differs from the configured one",
                self.unapplied_config.join("; ")
            )
            .into());
        }
        let Some(pending) = read_pending(&lasso.prop) else {
            return Err(format!(
                "a ranking-function proof is for `[](p => <> q)` (`p ~> q`), `[]<>q` or `<>q`; \
                 this property is {}",
                describe(&lasso.prop)
            )
            .into());
        };
        if self.fairness.is_empty() {
            return Err(
                "the proof needs a fairness assumption: a WF or SF clause of the SPECIFICATION \
                 (or PROPERTY in the configuration); without one, a behaviour may stutter \
                 forever in a state that violates the property"
                    .into(),
            );
        }

        let mut assumed: Vec<TermId> = Vec::new();
        for a in &self.assumptions {
            match self.encoder.encode_at(a, 0, tm) {
                Ok(t) => assumed.push(t),
                Err(e) => {
                    return Err(format!(
                        "an assumption does not encode ({e}); a proof cannot rest on a \
                         weakened specification"
                    )
                    .into());
                }
            }
        }
        self.assumed = assumed.clone();
        self.dropped_assumptions = 0;

        // ======== the helpful actions: the instances whose guard holds ========
        let instances = assumed_instances(self, &assumed, tm)?;
        if instances.is_empty() {
            return Err(
                "no fairness clause is in force for every value of the constants (each \
                        instance's guard is decided by the assumptions; none is)"
                    .into(),
            );
        }
        let sets: Vec<Vec<Instance>> = std::iter::once(instances.clone())
            .chain(instances.iter().map(|i| vec![i.clone()]))
            .collect();

        // ======== the encoding, once ========
        // The initial states under every assumption and state constraint:
        // the conditions are claims about the specification as assumed.
        let init_k = Kera::And(
            std::iter::once(Arc::clone(&lasso.plain_init))
                .chain(self.assumptions.iter().cloned())
                .chain(self.state_constraints.iter().cloned())
                .collect(),
        )
        .rc();
        let next_k = Kera::And(
            std::iter::once(Arc::clone(&lasso.transition))
                .chain(self.action_constraints.iter().cloned())
                .collect(),
        )
        .rc();
        let mut formulas: Vec<TermId> = Vec::new();
        let init = self
            .encoder
            .encode_at(&init_k, 0, tm)
            .map_err(|e| Stop::Unknown(format!("`Init` does not encode ({e})")))?;
        formulas.push(init);
        let transition = self
            .encoder
            .encode_at(&next_k, 0, tm)
            .map_err(|e| Stop::Unknown(format!("`Next` does not encode ({e})")))?;
        formulas.push(transition);
        let p0 = self.encode(&pending.p, 0, tm)?;
        let q0 = self.encode(&pending.q, 0, tm)?;
        let p1 = self.encode(&pending.p, 1, tm)?;
        let q1 = self.encode(&pending.q, 1, tm)?;
        formulas.extend([p0, q0, p1, q1]);
        let mut actions = Vec::with_capacity(sets.len());
        for set in &sets {
            let action = Kera::Or(set.iter().map(|i| Arc::clone(&i.step)).collect()).rc();
            let a = self.encode(&action, 0, tm)?;
            actions.push(a);
            formulas.push(a);
        }
        let features = features(self, &formulas, tm);
        if features.len() > MAX_FEATURES {
            return Err(format!(
                "{} integer features (variables, constants, cardinalities) where the proof \
                 searches up to {MAX_FEATURES}",
                features.len()
            )
            .into());
        }
        // The step conditions are asked of a system whose state is a
        // **step**: `(x, x', w)`, the two states a transition connects and
        // its witnesses. Its transition applies `Next` twice in a row, so
        // `Next` is encoded from step 1 as well.
        let transition_again = self.encode(&next_k, 1, tm)?;
        formulas.push(transition_again);
        let clauses = Clauses::build(self, init, transition, transition_again, &formulas, tm)?;

        // ======== the frames: containment, as a condition ========
        // A quantifier the encoding instantiated over a frame is exact only
        // if the variable never holds a member outside its universe. The
        // explicit proof asks that of every enumerated state; here it is a
        // state condition of each system, asked of every reachable state at
        // once: `v ⊄ U_v` reachable is the condition refuted.
        {
            let (sets, funs) = self.encoder.framed_names();
            // The lasso's bookkeeping (`__saved_v` and its kin) is not state
            // of the specification and has no term in the plain rules.
            let framed: Vec<(String, bool)> = sets
                .into_iter()
                .map(|n| (n, false))
                .chain(funs.into_iter().map(|n| (n, true)))
                .filter(|(n, _)| !n.starts_with("__"))
                .collect();
            for (name, fun) in framed {
                for (shape, step) in [(Shape::Plain, 0), (Shape::Augmented, 1)] {
                    let holder = if fun {
                        self.encoder.domain_at(&name, step)
                    } else {
                        self.encoder.var_at(&name, step)
                    };
                    let universe =
                        holder.and_then(|_| self.encoder.universe_set_at(&name, step, fun, tm));
                    let (Some(holder), Some(universe)) = (holder, universe) else {
                        return Err(format!(
                            "the frame for `{name}` at step {step} cannot be stated, and the proof \
                             rests on every quantifier's instantiation being exact"
                        )
                        .into());
                    };
                    let subset = tm.mk_set_subset(holder, universe);
                    let escape = tm.mk_not(subset);
                    match clauses.check(&escape, shape, tm)? {
                        Verdict::Safe => {}
                        Verdict::Refuted => {
                            return Err(format!(
                                "a reachable state has `{name}` outside its frame's universe, so a \
                                 quantifier over it is instantiated incompletely"
                            )
                            .into());
                        }
                        Verdict::Undecided(why) => {
                            return Err(format!(
                                "whether `{name}` stays within its frame's universe is undecided \
                                 ({why})"
                            )
                            .into());
                        }
                    }
                }
            }
        }

        // ======== for each helpful set: enabledness, then the candidates ========
        let zero = tm.mk_int(0);
        let not_q0 = tm.mk_not(q0);
        let pending_bad = tm.mk_and([p0, not_q0]);
        let not_p1 = tm.mk_not(p1);
        let not_q1 = tm.mk_not(q1);
        let not_pending1 = tm.mk_and([not_p1, not_q1]);
        let mut why_not: Vec<String> = Vec::new();
        for (set, a01) in sets.iter().zip(&actions) {
            let rendered = set
                .iter()
                .map(|i| i.rendered.as_str())
                .collect::<Vec<_>>()
                .join(" / ");
            // V5: the helpful action is enabled wherever the property is
            // pending – over every successor and every witness of the
            // action's own existentials. An action whose every disjunct
            // defines its successor by equations has that existential
            // eliminated by the one-point rule (`∃x': x' = f(x) ∧ R(x, x')`
            // is `R(x, f(x))`), which the SMT solver decides outright; any
            // other keeps its quantifier, for the solver to decide or not.
            let not_a = tm.mk_not(*a01);
            let enabled_bad = match enabled_of(*a01, tm) {
                Some(enabled) => tm.mk_not(enabled),
                None => {
                    let bound = clauses.bound_of(&not_a, tm)?;
                    if bound.is_empty() {
                        not_a
                    } else {
                        let vars = bound
                            .iter()
                            .map(|(n, s)| (n.as_str(), *s))
                            .collect::<Vec<_>>();
                        tm.mk_forall(vars, not_a)
                    }
                }
            };
            let bad = tm.mk_and([pending_bad, enabled_bad]);
            match clauses.check(&bad, Shape::Plain, tm)? {
                Verdict::Safe => {}
                Verdict::Refuted => {
                    why_not.push(format!(
                        "under {rendered}: a reachable state has the property pending and the \
                         action not enabled, so the fairness cannot rule out a behaviour that \
                         stays there"
                    ));
                    continue;
                }
                Verdict::Undecided(why) => {
                    why_not.push(format!(
                        "under {rendered}: whether the action is enabled in every pending state \
                         is undecided ({why})"
                    ));
                    continue;
                }
            }
            // V4: a helpful step keeps the property pending or reaches q.
            let v4 = tm.mk_and([pending_bad, *a01, not_pending1]);
            match clauses.check(&v4, Shape::Augmented, tm)? {
                Verdict::Safe => {}
                Verdict::Refuted => {
                    why_not.push(format!(
                        "under {rendered}: a helpful step leaves the property neither pending \
                         nor satisfied (`p` is not stable under the action); the rule in its \
                         simplest form does not reach this property"
                    ));
                    continue;
                }
                Verdict::Undecided(why) => {
                    return Err(format!(
                        "under {rendered}: whether a helpful step keeps the property pending is \
                         undecided ({why})"
                    )
                    .into());
                }
            }
            // V3's first half: any other step keeps it pending or reaches q.
            let not_a01 = tm.mk_not(*a01);
            let v3a = tm.mk_and([pending_bad, not_a01, not_pending1]);
            match clauses.check(&v3a, Shape::Augmented, tm)? {
                Verdict::Safe => {}
                Verdict::Refuted => {
                    why_not.push(format!(
                        "under {rendered}: a step that is not the action leaves the property \
                         neither pending nor satisfied (`p` is not stable under the other \
                         steps); the rule in its simplest form does not reach this property"
                    ));
                    continue;
                }
                Verdict::Undecided(why) => {
                    return Err(format!(
                        "under {rendered}: whether the other steps keep the property pending is \
                         undecided ({why})"
                    )
                    .into());
                }
            }
            // ======== the candidates ========
            let mut tried = 0usize;
            let mut refuted: Option<String> = None;
            for terms in candidates(&features) {
                tried += 1;
                if tried > MAX_CANDIDATES {
                    break;
                }
                let ranking = Ranking { terms };
                let r = ranking.render();
                let d0 = ranking.at(false, tm);
                let d1 = ranking.at(true, tm);
                // V1: bounded below.
                let below = tm.mk_lt(d0, zero);
                let v1 = tm.mk_and([pending_bad, below]);
                match clauses.check(&v1, Shape::Plain, tm)? {
                    Verdict::Safe => {}
                    Verdict::Refuted => {
                        refuted = Some(format!("`{r}` is negative in a pending state"));
                        continue;
                    }
                    Verdict::Undecided(why) => {
                        return Err(format!(
                            "under {rendered}: whether `{r}` is bounded below is undecided \
                             ({why})"
                        )
                        .into());
                    }
                }
                // V2: a helpful step descends.
                let no_descent = tm.mk_ge(d1, d0);
                let v2 = tm.mk_and([pending_bad, *a01, no_descent]);
                match clauses.check(&v2, Shape::Augmented, tm)? {
                    Verdict::Safe => {}
                    Verdict::Refuted => {
                        refuted = Some(format!("a helpful step does not lower `{r}`"));
                        continue;
                    }
                    Verdict::Undecided(why) => {
                        return Err(format!(
                            "under {rendered}: whether the action lowers `{r}` is undecided \
                             ({why})"
                        )
                        .into());
                    }
                }
                // V3's second half: any other step does not ascend.
                let ascent = tm.mk_gt(d1, d0);
                let v3b = tm.mk_and([pending_bad, not_a01, ascent]);
                match clauses.check(&v3b, Shape::Augmented, tm)? {
                    Verdict::Safe => {}
                    Verdict::Refuted => {
                        refuted = Some(format!("a step that is not the action raises `{r}`"));
                        continue;
                    }
                    Verdict::Undecided(why) => {
                        return Err(format!(
                            "under {rendered}: whether the other steps keep `{r}` from rising \
                             is undecided ({why})"
                        )
                        .into());
                    }
                }
                return Ok(Outcome::ProvedByRanking {
                    function: r,
                    fairness: rendered,
                });
            }
            why_not.push(match refuted {
                Some(last) => format!(
                    "under {rendered}: none of the {tried} ranking function(s) tried satisfies \
                     the rule (the last, {last})"
                ),
                None => format!(
                    "under {rendered}: there is no ranking function to try (the model has no \
                     integer variable, integer constant or set to count)"
                ),
            });
        }
        Err(Stop::Unknown(why_not.join("; ")))
    }

    /// One kernel term at one step.
    fn encode(&mut self, term: &KeraRef, step: u32, tm: &mut TermManager) -> Res<TermId> {
        self.encoder
            .encode_at(term, step, tm)
            .map_err(|e| Stop::Unknown(format!("a formula does not encode ({e})")))
    }
}

/// Read the property in the rule's shape: `[](p => <> q)`, `[]<>q` (with
/// `p` true) or `<>q` (the same, as a reachability claim).
fn read_pending(prop: &Temporal) -> Option<Pending> {
    let node = |t: &Temporal| match t {
        Temporal::Node(k) => Some(Arc::clone(k)),
        _ => None,
    };
    match prop {
        Temporal::Always(inner) => match inner.as_ref() {
            Temporal::Implies(p, e) => match (node(p), e.as_ref()) {
                (Some(p), Temporal::Eventually(q)) => Some(Pending { p, q: node(q)? }),
                _ => None,
            },
            Temporal::Eventually(q) => Some(Pending {
                p: Kera::Bool(true).rc(),
                q: node(q)?,
            }),
            _ => None,
        },
        Temporal::Eventually(q) => Some(Pending {
            p: Kera::Bool(true).rc(),
            q: node(q)?,
        }),
        _ => None,
    }
}

/// The property's shape, briefly, for a refusal.
fn describe(t: &Temporal) -> String {
    match t {
        Temporal::Node(_) => "a state predicate",
        Temporal::Always(_) => "[]P",
        Temporal::Eventually(_) => "<>P",
        Temporal::Not(_) => "~P",
        Temporal::And(..) => "P /\\ Q",
        Temporal::Or(..) => "P \\/ Q",
        Temporal::Implies(..) => "P => Q",
        Temporal::Equiv(..) => "P <=> Q",
        Temporal::Ite(..) => "IF P THEN Q ELSE R",
    }
    .to_string()
}

/// The fairness instances whose guard the assumptions make true for every
/// value of the constants: the ones the specification gives.
fn assumed_instances(
    bmc: &mut Bmc,
    assumed: &[TermId],
    tm: &mut TermManager,
) -> Res<Vec<Instance>> {
    let mut out = Vec::new();
    let instances = bmc.fairness.clone();
    for inst in &instances {
        if inst.guards.is_empty() {
            out.push(inst.clone());
            continue;
        }
        let mut guard = None;
        for g in &inst.guards {
            let t = bmc.encoder.encode_at(g, 0, tm).map_err(|e| {
                Stop::Unknown(format!(
                    "the guard of fairness clause `{}` does not encode ({e})",
                    inst.rendered
                ))
            })?;
            let next = match guard {
                None => t,
                Some(prev) => tm.mk_and([prev, t]),
            };
            guard = Some(next);
        }
        let Some(guard) = guard else { continue };
        let mut solver = bmc.solver_settings.solver();
        for a in assumed {
            solver.assert(*a, tm);
        }
        for c in bmc.encoder.side_constraints().to_vec() {
            solver.assert(c, tm);
        }
        let not = tm.mk_not(guard);
        solver.assert(not, tm);
        match solver.check(tm) {
            nixie_solver::SolverResult::Unsat => out.push(inst.clone()),
            nixie_solver::SolverResult::Sat => {
                return Err(format!(
                    "the fairness clause `{}` is not assumed for every value of the constants: \
                     its guard can be false under the assumptions, and a proof may not use a \
                     fairness the specification does not give",
                    inst.rendered
                )
                .into());
            }
            nixie_solver::SolverResult::Unknown => {
                return Err(format!(
                    "whether the fairness clause `{}` is assumed (its guard) is undecided",
                    inst.rendered
                )
                .into());
            }
        }
    }
    Ok(out)
}

/// The quantities a ranking function is built from: the integer state
/// variables, the integer `CONSTANT`s the encoding gave a term, and the
/// cardinalities of the set-valued ones, each with its term at both steps.
fn features(bmc: &mut Bmc, formulas: &[TermId], tm: &mut TermManager) -> Vec<Feature> {
    let _ = formulas;
    let mut names: Vec<(String, bool)> = bmc
        .encoder
        .state_names()
        .filter(|n| !n.starts_with("__"))
        .map(|n| (n.to_string(), true))
        .collect();
    let states: std::collections::BTreeSet<String> = names.iter().map(|(n, _)| n.clone()).collect();
    for n in bmc.encoder.declared_names() {
        if !states.contains(n) && !nixie_tla::lower::is_skolem_witness(n) && !n.starts_with('@') {
            names.push((n.to_string(), false));
        }
    }
    names.sort();
    names.dedup();
    let mut out = Vec::new();
    for (name, is_state) in names {
        let Some(sort) = bmc.encoder.declared_sort(&name) else {
            continue;
        };
        let Some(kind) = tm.sorts.get(sort).map(|s| s.kind.clone()) else {
            continue;
        };
        let (cur, next) = if is_state {
            let (Some(cur), Some(next)) =
                (bmc.encoder.var_at(&name, 0), bmc.encoder.var_at(&name, 1))
            else {
                continue;
            };
            (cur, next)
        } else {
            let Some(t) = bmc.encoder.var_at(&name, 0) else {
                continue;
            };
            (t, t)
        };
        match kind {
            nixie_core::SortKind::Int => out.push(Feature {
                rendered: name,
                cur,
                next,
            }),
            nixie_core::SortKind::Set(_) => {
                let c = tm.mk_set_card(cur);
                let n = tm.mk_set_card(next);
                out.push(Feature {
                    rendered: format!("|{name}|"),
                    cur: c,
                    next: n,
                });
            }
            _ => {}
        }
    }
    out
}

/// The candidates, simplest first: one nonzero coefficient, then two, then
/// three, each over the features in order.
fn candidates(features: &[Feature]) -> Vec<Vec<(i64, Feature)>> {
    let mut out = Vec::new();
    // `-1, 1, -2, 2, …`: the unit coefficients first, and within a magnitude
    // the negative one, so `N - x` is reached before `-N + x`.
    let coeffs: Vec<i64> = (1..=MAX_COEFFICIENT).flat_map(|m| [-m, m]).collect();
    for f in features {
        for &c in &coeffs {
            out.push(vec![(c, f.clone())]);
        }
    }
    for (i, f) in features.iter().enumerate() {
        for g in &features[i + 1..] {
            for &ci in &coeffs {
                for &cj in &coeffs {
                    out.push(vec![(ci, f.clone()), (cj, g.clone())]);
                }
            }
        }
    }
    if MAX_TERMS >= 3 {
        for (i, f) in features.iter().enumerate() {
            for (j, g) in features.iter().enumerate().skip(i + 1) {
                for h in &features[j + 1..] {
                    for &ci in &coeffs {
                        for &cj in &coeffs {
                            for &ck in &coeffs {
                                out.push(vec![(ci, f.clone()), (cj, g.clone()), (ck, h.clone())]);
                            }
                        }
                    }
                }
            }
        }
    }
    out
}

/// The free variables of terms, by SMT name: the variable terms themselves.
fn free_vars(terms: &[TermId], tm: &TermManager) -> BTreeMap<String, TermId> {
    let mut out = BTreeMap::new();
    for t in terms {
        for v in nixie_core::ast::collect_free_vars(*t, tm) {
            if let Some(nixie_core::TermKind::Var(n)) = tm.get(v).map(|d| &d.kind) {
                out.insert(tm.resolve_str(*n).to_string(), v);
            }
        }
    }
    out
}

/// Whether a term reads the next state: a variable at step 1.
fn reads_next(t: TermId, tm: &TermManager) -> bool {
    free_vars(std::slice::from_ref(&t), tm)
        .keys()
        .any(|n| split_step(n).is_some_and(|(_, k)| k == 1))
}

/// `∃x', w: A(x, w, x')`, with the next state eliminated where each
/// disjunct of `A` defines it by equations – `None` where one does not.
fn enabled_of(action: TermId, tm: &mut TermManager) -> Option<TermId> {
    nixie_core::stack_guard!(None);
    let kind = tm.get(action).map(|d| d.kind.clone())?;
    match kind {
        nixie_core::TermKind::Or(parts) => {
            let enabled: Vec<TermId> = parts
                .iter()
                .map(|p| enabled_of(*p, tm))
                .collect::<Option<_>>()?;
            Some(tm.mk_or(enabled))
        }
        nixie_core::TermKind::And(parts) => {
            let mut rest: Vec<TermId> = parts.to_vec();
            // The one-point rule, once per equation defining a next-state
            // variable in terms of the current one; a cycle leaves the
            // action to the quantifier.
            let mut budget = rest.len() + 1;
            loop {
                if budget == 0 {
                    return None;
                }
                budget -= 1;
                if !rest.iter().any(|p| reads_next(*p, tm)) {
                    break;
                }
                // `x' = e` or `e = x'`, with `e` free of the next state:
                // the equation defines `x'`.
                let pick = rest.iter().enumerate().find_map(|(i, p)| {
                    let nixie_core::TermKind::Eq(l, r) = tm.get(*p).map(|d| d.kind.clone())? else {
                        return None;
                    };
                    let is_next_var = |t: TermId| {
                        matches!(
                            tm.get(t).map(|d| &d.kind),
                            Some(nixie_core::TermKind::Var(_))
                        ) && reads_next(t, tm)
                    };
                    if is_next_var(l) && !reads_next(r, tm) {
                        Some((i, l, r))
                    } else if is_next_var(r) && !reads_next(l, tm) {
                        Some((i, r, l))
                    } else {
                        None
                    }
                });
                let Some((i, l, r)) = pick else {
                    // No equation at this level: a disjunction among the
                    // conjuncts may hold one in each of its branches
                    // (`A \/ B` conjoined with the subscript's change) –
                    // distribute over it, bounded, and read each branch.
                    let split = rest.iter().enumerate().find_map(|(i, p)| {
                        if let nixie_core::TermKind::Or(xs) = tm.get(*p).map(|d| d.kind.clone())? {
                            return Some((i, xs.clone()));
                        }
                        None
                    });
                    let (i, xs) = split?;
                    if xs.is_empty() || rest.len().saturating_mul(xs.len()) > 64 {
                        return None;
                    }
                    let mut branches = Vec::with_capacity(xs.len());
                    for x in xs {
                        let mut branch = rest.clone();
                        branch[i] = x;
                        branches.push(tm.mk_and(branch));
                    }
                    return enabled_of(tm.mk_or(branches), tm);
                };
                rest.swap_remove(i);
                // Substituting the equation into every other conjunct.
                let map = rustc_hash::FxHashMap::from_iter([(l, r)]);
                let mut out = Vec::with_capacity(rest.len());
                for q in rest {
                    if reads_next(q, tm) {
                        out.push(tm.substitute(q, &map));
                    } else {
                        out.push(q);
                    }
                }
                rest = out;
            }
            Some(tm.mk_and(rest))
        }
        _ if reads_next(action, tm) => None,
        _ => Some(action),
    }
}

/// `(base, k)` of a name the encoder suffixes with a step.
fn split_step(name: &str) -> Option<(&str, u32)> {
    let at = name.rfind('@')?;
    let (base, k) = name.split_at(at);
    let k = k[1..].parse::<u32>().ok()?;
    Some((base, k))
}

fn sort_of(tm: &TermManager, t: TermId) -> Res<SortId> {
    tm.get(t)
        .map(|d| d.sort)
        .ok_or_else(|| Stop::Unknown("a term with no sort".into()))
}

impl Clauses {
    /// Collect the encoding's variables and place each one.
    fn build(
        bmc: &mut Bmc,
        init: TermId,
        transition: TermId,
        transition_again: TermId,
        formulas: &[TermId],
        tm: &mut TermManager,
    ) -> Res<Clauses> {
        let sides = bmc.encoder.side_constraints().to_vec();
        let roots: Vec<TermId> = formulas
            .iter()
            .copied()
            .chain(sides.iter().copied())
            .collect();
        let names = free_vars(&roots, tm);
        // The state variables, each with a term at both steps whether or
        // not `Init` and `Next` mention them: an unmentioned variable is
        // unconstrained at that step (TLA+'s reading), and the predicate
        // still carries it.
        let mut state: Vec<String> = bmc
            .encoder
            .state_names()
            .filter(|n| !n.starts_with("__"))
            .map(str::to_string)
            .collect();
        state.sort();
        state.dedup();
        // Every state variable's terms at the three steps, whether or not a
        // formula mentions them: the plain predicate's image is step 1, the
        // augmented one's step 2, and an unmentioned variable is simply
        // unconstrained there (TLA+'s reading).
        for n in &state {
            let var = Kera::Var(Name::from(n.clone())).rc();
            bmc.encoder
                .encode_at(&var, 0, tm)
                .map_err(|e| Stop::Unknown(format!("`{n}` does not encode at step 0 ({e})")))?;
            let primed = Kera::Prime(var.clone()).rc();
            bmc.encoder
                .encode_at(&primed, 0, tm)
                .map_err(|e| Stop::Unknown(format!("`{n}` does not encode at step 1 ({e})")))?;
            bmc.encoder
                .encode_at(&primed, 1, tm)
                .map_err(|e| Stop::Unknown(format!("`{n}` does not encode at step 2 ({e})")))?;
        }
        let state_at = |n: &str, k: u32| -> Res<TermId> {
            bmc.encoder.var_at(n, k).ok_or_else(|| {
                format!("`{n}` has no term at step {k}; the rules cannot carry it").into()
            })
        };
        let mut plain = Vec::new();
        let mut shifted_plain = Vec::new();
        let mut augmented = Vec::new();
        let mut shifted = Vec::new();
        for n in &state {
            let c0 = state_at(n, 0)?;
            let c1 = state_at(n, 1)?;
            state_at(n, 2)?;
            plain.push((format!("{n}@0"), c0));
            shifted_plain.push(format!("{n}@1"));
            augmented.push((format!("{n}@0"), c0));
            shifted.push(format!("{n}@1"));
            augmented.push((format!("{n}@1"), c1));
            shifted.push(format!("{n}@2"));
            if let (Some(d0), Some(d1), Some(_)) = (
                bmc.encoder.domain_at(n, 0),
                bmc.encoder.domain_at(n, 1),
                bmc.encoder.domain_at(n, 2),
            ) {
                plain.push((format!("{n}$dom@0"), d0));
                shifted_plain.push(format!("{n}$dom@1"));
                augmented.push((format!("{n}$dom@0"), d0));
                shifted.push(format!("{n}$dom@1"));
                augmented.push((format!("{n}$dom@1"), d1));
                shifted.push(format!("{n}$dom@2"));
            }
        }
        // Place every other free name: rigid, an init witness, or a local of
        // the transition; a term at a step past the two (three, for the
        // augmented system) is refused.
        let init_free = free_vars(std::slice::from_ref(&init), tm);
        let trans_free = free_vars(&[transition, transition_again], tm);
        let mut rigid = Vec::new();
        let mut init_witnesses = Vec::new();
        let mut locals = Vec::new();
        for (name, t) in &names {
            let Some((base, k)) = split_step(name) else {
                if nixie_tla::lower::is_skolem_witness(name) {
                    return Err(format!(
                        "`{name}` is a skolem witness with no step; the proof cannot place it"
                    )
                    .into());
                }
                rigid.push((name.clone(), *t));
                continue;
            };
            let state_name = base.strip_suffix("$dom").unwrap_or(base).to_string();
            if k > 2 {
                return Err(format!(
                    "`{name}` is a term at step {k}; the proof encodes three steps"
                )
                .into());
            }
            if state.contains(&state_name) || plain.iter().any(|(n, _)| n == name) {
                continue;
            }
            if init_free.contains_key(name) {
                if k != 0 {
                    return Err(format!("`{name}` is a witness of `Init` read at step {k}").into());
                }
                init_witnesses.push((name.clone(), *t));
                continue;
            }
            if trans_free.contains_key(name) {
                locals.push((name.clone(), *t));
                continue;
            }
            // In no rule's formula: a variable of the conditions alone
            // (a feature's, a leaf's) – the current state's if at step 0,
            // the next state's if at step 1, and otherwise refused.
            match k {
                0 => {
                    if !bmc.encoder.is_state(&state_name)
                        && !nixie_tla::lower::is_skolem_witness(base)
                    {
                        rigid.push((name.clone(), *t));
                    }
                }
                1 => {}
                _ => {
                    return Err(format!(
                        "`{name}` is a variable of a condition with no rule to give it a value"
                    )
                    .into());
                }
            }
        }
        rigid.sort();
        init_witnesses.sort();
        locals.sort();
        // The plain shape: the state, `Init`'s witnesses, the rigid names –
        // every one of them at step 0.
        for (n, t) in init_witnesses.iter().chain(rigid.iter()) {
            plain.push((n.clone(), *t));
            shifted_plain.push(n.clone());
        }
        // The augmented shape: the state at steps 0 and 1, the transition's
        // locals (a step-0 local is the step's witness; a step-1 one its
        // successor's), `Init`'s witnesses, the rigid names.
        for (n, t) in locals
            .iter()
            .chain(init_witnesses.iter())
            .chain(rigid.iter())
        {
            augmented.push((n.clone(), *t));
            shifted.push(match split_step(n) {
                Some((base, k)) => format!("{base}@{}", k + 1),
                None => n.clone(),
            });
        }
        Ok(Clauses {
            init,
            transition,
            init_step: tm.mk_and([init, transition]),
            transition_step: tm.mk_and([transition, transition_again]),
            args: [plain, augmented],
            shifted,
            shifted_plain,
            names,
            sides,
        })
    }

    /// The variables a quantifier over the helpful action binds: every free
    /// variable of `t` that is not an argument of the plain predicate.
    fn bound_of(&self, t: &TermId, tm: &TermManager) -> Res<Vec<(String, SortId)>> {
        let mut out = Vec::new();
        for (name, v) in free_vars(std::slice::from_ref(t), tm) {
            if self.args[0].iter().any(|(n, _)| *n == name) {
                continue;
            }
            out.push((name, sort_of(tm, v)?));
        }
        Ok(out)
    }

    /// The side constraints whose every free variable is among `names` (the
    /// rule's own) or an argument of the predicate, at a step the rule
    /// speaks of: a constraint that would bring a variable of its own into
    /// a rule is not that rule's to assert – asserted there, it could rule
    /// out a real state.
    fn placed_sides(
        &self,
        names: &BTreeMap<String, TermId>,
        args: &[(String, TermId)],
        steps: &[u32],
        tm: &TermManager,
    ) -> Res<Vec<TermId>> {
        let mut out = Vec::new();
        for s in &self.sides {
            let free = free_vars(std::slice::from_ref(s), tm);
            let fits = free.iter().all(|(n, _)| {
                names.contains_key(n)
                    || args.iter().any(|(a, _)| a == n)
                    || split_step(n).is_some_and(|(_, k)| steps.contains(&k))
            });
            if fits {
                out.push(*s);
            }
        }
        Ok(out)
    }

    /// A rule's variables with their sorts.
    fn rule_vars(
        &self,
        names: &BTreeMap<String, TermId>,
        tm: &TermManager,
    ) -> Res<Vec<(String, SortId)>> {
        names
            .iter()
            .map(|(n, v)| Ok((n.clone(), sort_of(tm, *v)?)))
            .collect()
    }

    /// A rule with the side constraints that are its own folded in, and
    /// its free variables.
    fn rule(
        &self,
        formula: TermId,
        args: &[(String, TermId)],
        steps: &[u32],
        tm: &mut TermManager,
    ) -> Res<(TermId, BTreeMap<String, TermId>)> {
        let free = free_vars(std::slice::from_ref(&formula), tm);
        let sides = self.placed_sides(&free, args, steps, tm)?;
        let mut out = formula;
        for s in &sides {
            out = tm.mk_and([out, *s]);
        }
        let free = free_vars(std::slice::from_ref(&out), tm);
        Ok((out, free))
    }

    /// The term an argument has one transition later, by name.
    fn shifted_term(&self, name: &str, to: &BTreeMap<String, TermId>, what: &str) -> Res<TermId> {
        to.get(name).copied().ok_or_else(|| {
            format!("`{name}` has no term one transition later, which {what} needs").into()
        })
    }

    /// Ask PDR whether a bad state is reachable in the shape's system: the
    /// two rules as built, and the query `Inv ∧ Bad`.
    fn check(&self, bad: &TermId, shape: Shape, tm: &mut TermManager) -> Res<Verdict> {
        let args = &self.args[shape as usize];
        let (init, transition, shifted, steps_init, steps_trans) = match shape {
            Shape::Plain => (
                self.init,
                self.transition,
                self.shifted_plain.as_slice(),
                vec![0],
                vec![0, 1],
            ),
            Shape::Augmented => (
                self.init_step,
                self.transition_step,
                self.shifted.as_slice(),
                vec![0, 1],
                vec![0, 1, 2],
            ),
        };
        let mut system = ChcSystem::new();
        let mut sorts = Vec::with_capacity(args.len());
        for (_, t) in args {
            sorts.push(sort_of(tm, *t)?);
        }
        let predicate = system.declare_predicate("Inv", sorts);
        let cur: Vec<TermId> = args.iter().map(|(_, t)| *t).collect();
        // The init rule.
        let (init, init_free) = self.rule(init, args, &steps_init, tm)?;
        system.add_init_rule(
            self.rule_vars(&init_free, tm)?,
            init,
            predicate,
            cur.clone(),
        );
        // The transition rule: the head is the same arguments one
        // transition later.
        let (transition, trans_free) = self.rule(transition, args, &steps_trans, tm)?;
        // `shifted` is aligned with `args`.
        let mut head = Vec::with_capacity(args.len());
        for (target, (_, _)) in shifted.iter().zip(args.iter()) {
            let term = self.shifted_term(target, &self.names, "the transition rule")?;
            head.push(term);
        }
        system.add_transition_rule(
            self.rule_vars(&trans_free, tm)?,
            [PredicateApp::new(predicate, cur.clone())],
            transition,
            predicate,
            head,
        );
        // The query, with the side constraints of the steps the bad state
        // itself speaks of (a state condition's of step 0 alone).
        let bad_steps: Vec<u32> = free_vars(std::slice::from_ref(bad), tm)
            .keys()
            .filter_map(|n| split_step(n).map(|(_, k)| k))
            .collect();
        let (constraint, bad_free) = self.rule(*bad, args, &bad_steps, tm)?;
        system.add_query(
            self.rule_vars(&bad_free, tm)?,
            [PredicateApp::new(predicate, cur)],
            constraint,
        );
        // `NIXIE_TLA_DEBUG_RANKING=1`: every system as it is handed to the
        // engine, and what came back – the instrument for a condition that
        // will not decide.
        let debug = std::env::var_os("NIXIE_TLA_DEBUG_RANKING").is_some();
        if debug {
            let printer = nixie_core::smtlib::Printer::new(tm);
            eprintln!(
                "[ranking] {shape:?} query: {}",
                printer.print_term(constraint)
            );
            eprintln!("[ranking]   init: {}", printer.print_term(init));
            eprintln!("[ranking]   transition: {}", printer.print_term(transition));
            eprintln!(
                "[ranking]   rule vars: {:?}",
                system
                    .rules()
                    .map(|r| r.vars.iter().map(|(n, _)| n.as_str()).collect::<Vec<_>>())
                    .collect::<Vec<_>>()
            );
        }
        let mut spacer = Spacer::with_config(tm, &system, budget());
        let verdict = match spacer.solve() {
            Ok(SpacerResult::Safe) => Verdict::Safe,
            Ok(SpacerResult::Unsafe) => Verdict::Refuted,
            Ok(SpacerResult::Unknown) => Verdict::Undecided(
                "the PDR budget (frames, obligations or SMT queries) is exhausted, a rule is \
                 outside the engine's fragment, or a quantified bad state is undecided"
                    .to_string(),
            ),
            Err(e) => Verdict::Undecided(format!("the PDR engine stopped: {e}")),
        };
        if debug {
            let stats = spacer.stats();
            eprintln!(
                "[ranking]   -> {verdict:?} ({} SMT queries, {} frames, {} obligations)",
                stats.num_smt_queries, stats.num_frames, stats.num_pobs
            );
        }
        Ok(verdict)
    }
}
