//! Unbounded liveness for a finite-state model (issue #48): an explicit
//! state graph and a search for a fair cycle that violates the property.
//!
//! The bounded lasso search (`temporal`, #29) answers "no violating lasso of
//! k steps or fewer", for a `k` the caller gives. This answers the other
//! question – *does any behaviour violate the property?* – for the models
//! where it has a finite answer, by **exhausting the state space**:
//!
//! 1. **The graph.** Every reachable state is enumerated through the solver:
//!    assert `Init` (and the configuration's `CONSTRAINT`), read a state,
//!    rule that state out, repeat until `Unsat`; then the successors of each
//!    state the same way, with the state pinned into the transition relation
//!    (the lasso's: `Next`, stuttering step included when the lasso has
//!    one) and the successor ruled out per round. The `Unsat` at the end of
//!    each round is the proof that the list is complete – the same trust
//!    every `Unsat` in this crate rests on, and the only one the result
//!    needs: an over-approximating encoding could only add states and edges
//!    (which a proof tolerates, and a counterexample's replay catches).
//! 2. **Fairness, concretely.** Per state and per instance: assumed (the
//!    guards, by the evaluator), enabled (`ENABLED <A>_v`, the solver, with
//!    the state pinned into the step as #47 pins it into the action), and,
//!    per edge, taken (the evaluator on the step). Where the step is a
//!    subaction of `Next`, enabledness is exactly "some successor takes it",
//!    so the two readings are cross-checked against each other; a
//!    disagreement is `Unknown`, never a verdict.
//! 3. **The search.** A lasso that violates the property has a tableau
//!    valuation on its cycle that is *canonical*: every `[]` node is the
//!    conjunction and every `<>` node the disjunction of its operand over
//!    the cycle – so constant around it. For each guess `b` of the temporal
//!    nodes' cycle values, a cycle under that guess is a closed walk in a
//!    product graph whose positions are `(state, b)` and whose edges
//!    satisfy the tableau's recurrences; it must **visit** a witness for
//!    each `[]` guessed false and each `<>` guessed true (that is what
//!    makes the fixpoint the canonical one), and satisfy every fairness
//!    instance on the cycle. A strongly connected component of the product
//!    that contains all the witnesses and is reachable from an initial
//!    position where the property's root is false hosts such a walk –
//!    strong connectivity gives the paths between the witnesses – and the
//!    walk is read off the graph and **verified** before it is reported:
//!    replayed by the evaluator, the property evaluated on the lasso by an
//!    independent suffix-semantics evaluator, the fairness examined as #47
//!    examines a bounded candidate. When no guess, under no restriction by
//!    the fairness, leaves such a component, **no fair lasso violates the
//!    property**: it holds of every behaviour of the specification. That is
//!    [`Outcome::Proved`], an unbounded result.
//!
//! # What it needs, and what it refuses
//!
//! * A **finite** state space within `max_states`. An unbounded variable
//!   (`Int` a specification never pins) enumerates forever; the budget turns
//!   that into `Unknown`, naming the count – never into a proof.
//! * Every state **decodable and pinnable** in full. A value with no term
//!   form cannot be ruled out or pinned; a variable the encoding left
//!   unconstrained enumerates its whole sort. Each is `Unknown`, by name.
//! * Every assumption **encoded** and every configuration line **applied**:
//!   a dropped assumption is an over-approximation a counterexample's
//!   replay would catch, but a proof may not rest on one.
//! * Every frame **contained** in each enumerated state: the containment
//!   obligation of `--paranoid` (#20, step 6), asked of every concrete
//!   state, since a quantifier instantiated over a universe that missed a
//!   member would make the transition relation itself an approximation.
//! * A property with at most [`MAX_TEMPORAL_NODES`] temporal nodes: the
//!   product is exponential in them.
//!
//! A budget exhausted or a query undecided is `Unknown`. The bounded
//! `--temporal` answer keeps its meaning; this is a different question.

use std::collections::HashMap;

use nixie_core::{TermId, TermManager};
use nixie_solver::{Model, Solver, SolverResult};
use nixie_tla::Value;
use nixie_tla::kera::{Kera, KeraRef, Name};

use super::{Bmc, Outcome, SetupError, Verification};
use crate::fairness::{self, Instance};
use crate::trace::{State, Trace};
use nixie_tla_explicit::compact::Bits;
use nixie_tla_explicit::lasso::*;

/// Everything the enumeration needs that is not the graph.
struct Query<'a> {
    assumed: &'a [TermId],
    limit: Option<u64>,
    settings: crate::settings::SolverSettings,
    /// The names a positive existential may be skolemized over.
    skolem: &'a [String],
    state_constraints: &'a [KeraRef],
    action_constraints: &'a [KeraRef],
}

impl Query<'_> {
    fn syms(&self) -> nixie_tla::lower::Syms {
        nixie_tla::lower::Syms::from_names(self.skolem.iter().cloned())
    }
}

struct Context<'a> {
    encoder: &'a mut crate::encode::Encoder,
    tm: &'a mut TermManager,
    vars: &'a [String],
    query: &'a Query<'a>,
}

impl Bmc {
    /// Prove or refute the temporal property over **every** behaviour of the
    /// specification, by exhausting its state space (issue #48).
    ///
    /// A temporal pass only (`--temporal`, `PROPERTY`): the checker was
    /// prepared for a lasso search, and this reads the same specification –
    /// `Init`, the transition relation with its stuttering step as prepared,
    /// the property, the fairness – through an explicit state graph instead
    /// of a bounded unrolling.
    ///
    /// * [`Outcome::Proved`] – no behaviour of the specification violates
    ///   the property. Unbounded: it rests on the state space being finite
    ///   and completely enumerated within `max_states`, on every `Unsat`
    ///   the enumeration proved, and on the transition relation being exact
    ///   on concrete states, which each frame's containment is asked of.
    /// * [`Outcome::Violation`] – a fair lasso that violates the property,
    ///   replayed step by step by the evaluator and examined for fairness
    ///   like a bounded counterexample ([`Bmc::counterexample`],
    ///   [`Bmc::loop_start`]).
    /// * [`Outcome::Unknown`] – anything the proof could not establish, with
    ///   the reason: the state space past the budget, a value that cannot be
    ///   pinned, a fairness fact the two implementations disagree on, an
    ///   undecided query.
    ///
    /// # Errors
    ///
    /// [`SetupError::Encode`] when a formula has no encoding.
    pub fn prove(
        &mut self,
        max_states: usize,
        tm: &mut TermManager,
    ) -> Result<Outcome, SetupError> {
        match self.prove_inner(max_states, tm) {
            Ok(o) => Ok(o),
            Err(Stop::Unknown(why)) => Ok(Outcome::Unknown(why)),
            Err(Stop::Setup(e)) => Err(e),
        }
    }

    fn prove_inner(&mut self, max_states: usize, tm: &mut TermManager) -> Res<Outcome> {
        let Some(lasso) = self.lasso.clone() else {
            return Err(
                "an unbounded proof is for a temporal property (--temporal, or PROPERTY \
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

        let spec_vars: Vec<String> = self
            .encoder
            .state_names()
            .filter(|n| !self.is_bookkeeping(n))
            .map(str::to_string)
            .collect();
        let consts: Vec<String> = self
            .encoder
            .declared_names()
            .filter(|n| !self.encoder.state_names().any(|s| s == *n))
            .map(str::to_string)
            .collect();
        let query = Query {
            assumed: &assumed,
            limit: self.conflict_limit,
            settings: self.solver_settings,
            skolem: &self.skolem_syms,
            state_constraints: &self.state_constraints,
            action_constraints: &self.action_constraints,
        };

        // ======== the graph ========
        let mut graph = Graph::default();
        let (first, constant_values) = {
            let mut ctx = Context {
                encoder: &mut self.encoder,
                tm,
                vars: &spec_vars,
                query: &query,
            };
            let first = enumerate_initial(&mut ctx, &lasso.plain_init, &mut graph, max_states)?;
            let Some(first) = first else {
                // No initial state: the specification has no behaviours, and
                // the property holds of every one of them. Said, with the
                // count that makes it plain.
                return Ok(Outcome::Proved { states: 0 });
            };
            let mut constant_values: Constants = Constants::default();
            for c in &consts {
                // A declared name with no term of its own (`Nat`, lowered to
                // its set) is no constant to read; one the evaluation needs
                // and cannot have is caught there, by name.
                if let Some(v) = ctx.decode_one(c, 0, &first)? {
                    constant_values.insert(nixie_tla::Name::from(c), v);
                }
            }
            enumerate_successors(&mut ctx, &lasso.transition, &mut graph, max_states)?;
            // ======== frames: containment on every concrete state ========
            probe_frames(&mut ctx, &graph)?;
            // ======== fairness, concretely ========
            let facts = fairness_facts(
                &mut ctx,
                &graph,
                &self.fairness,
                &constant_values,
                &lasso.transition,
            )?;
            (facts, constant_values)
        };
        let (facts, constant_values) = (first, constant_values);

        // ======== the search ========
        let mut search_stats = None;
        let walked = search(
            &graph,
            &facts,
            &lasso.prop,
            &constant_values,
            &mut self.product_stats,
            &mut search_stats,
            None,
        )?;
        self.search_stats = search_stats;
        if self.fair_cross_check {
            cross_check(&graph, &facts, &lasso.prop, &constant_values, &walked)?;
        }
        let Some(walk) = walked else {
            return Ok(Outcome::Proved {
                states: graph.states.len(),
            });
        };

        // ======== the candidate, verified ========
        let trace = explicit_trace(&graph, &walk, &constant_values);
        let name = self
            .invs
            .first()
            .map_or("the property", |(n, _)| n.as_str())
            .to_string();
        // As the bounded checker keeps a candidate it could not confirm
        // ([`Bmc::verification`]): visible to a caller, never reported.
        self.counterexample = Some(trace.clone());
        self.verification = Some(Verification::NotReplayed(
            "the explicit search's candidate, not yet verified".to_string(),
        ));
        if let Err(why) = self.verify_explicit(&trace, &lasso, tm) {
            self.verification = Some(Verification::NotReplayed(why.to_string()));
            return Err(Stop::Unknown(format!(
                "the search found a candidate lasso that does not verify: {why}"
            )));
        }
        self.verification = Some(Verification::Replayed);
        self.violated_invariants = vec![name];
        Ok(Outcome::Violation {
            step: u32::try_from(walk.positions.len().saturating_sub(1)).unwrap_or(u32::MAX),
        })
    }

    /// Verify an explicit lasso independently of the search that found it:
    /// `Init` in the first state, the transition relation on every step
    /// including the closing one, the constraints, the property **false**
    /// at the first position under the suffix semantics of a lasso, and the
    /// fairness satisfied on the cycle (#47's examination).
    fn verify_explicit(
        &mut self,
        trace: &Trace,
        lasso: &crate::temporal::Lasso,
        tm: &mut TermManager,
    ) -> Res<()> {
        let n = trace.states.len();
        let mut ev = nixie_tla::Evaluator::new();
        let holds = |what: &str, r: nixie_tla::eval::Result<nixie_tla::Value>| match r {
            Ok(Value::Bool(true)) => Ok(()),
            Ok(Value::Bool(false)) => Err(Stop::Unknown(format!("{what} is FALSE"))),
            Ok(v) => Err(Stop::Unknown(format!(
                "{what} evaluated to {v}, which is not a Boolean"
            ))),
            Err(e) => Err(Stop::Unknown(format!("{what} could not be evaluated: {e}"))),
        };
        holds("`Init`", ev.eval_state(&lasso.plain_init, &trace.states[0]))?;
        let cycle_at = super::loop_start(trace).ok_or("the lasso does not identify its loop")?;
        for k in 0..n {
            // The successor of the last state is the cycle's first.
            let next = &trace.states[if k + 1 == n { cycle_at } else { k + 1 }];
            let (a, b) = (&trace.states[k], next);
            holds(
                &format!("`Next` from state {k}"),
                ev.eval_action(&lasso.transition, a, b),
            )?;
            for (i, c) in self.action_constraints.iter().enumerate() {
                holds(
                    &format!("`ACTION_CONSTRAINT` #{i} from state {k}"),
                    ev.eval_action(c, a, b),
                )?;
            }
            for (i, c) in self.state_constraints.iter().enumerate() {
                holds(
                    &format!("`CONSTRAINT` #{i} in state {k}"),
                    ev.eval_state(c, a),
                )?;
            }
        }
        // The property, under the lasso's suffix semantics: false at the
        // first position, or the search's tableau disagrees with this
        // evaluator about the word it walked.
        if lasso_value(&lasso.prop, &trace.states, cycle_at, 0)? {
            return Err("the property holds of the lasso the search found".into());
        }
        match self.fairness_of(trace, u32::try_from(n).unwrap_or(u32::MAX), tm)? {
            fairness::Verdict::Satisfied => Ok(()),
            fairness::Verdict::Violated { why, .. } => {
                Err(format!("the lasso the search found is unfair: {why}").into())
            }
        }
    }
}

impl Context<'_> {
    fn solver(&mut self) -> Res<Solver> {
        let mut solver = self.query.settings.solver();
        if let Some(limit) = self.query.limit {
            solver.set_conflict_limit(limit);
        }
        for a in self.query.assumed {
            solver.assert(*a, self.tm);
        }
        for c in self.encoder.side_constraints().to_vec() {
            solver.assert(c, self.tm);
        }
        Ok(solver)
    }

    fn encode_at(&mut self, term: &KeraRef, step: u32) -> Result<TermId, String> {
        self.encoder
            .encode_at(term, step, self.tm)
            .map_err(|e| e.to_string())
    }

    /// [`Self::encode_at`] with the failure taken as the proof's `Unknown`.
    fn enc(&mut self, term: &KeraRef, step: u32) -> Res<TermId> {
        self.encode_at(term, step).map_err(Stop::Unknown)
    }

    /// The kernel literals of a decoded state at `step`, for pinning.
    fn literals(&mut self, state: &Node, step: u32) -> Res<HashMap<Name, KeraRef>> {
        let mut lits = HashMap::new();
        let mut fresh = 0u32;
        for (name, value) in state {
            let var = self
                .encoder
                .var_at(name, step)
                .ok_or_else(|| format!("`{name}` has no term at step {step}"))?;
            let sort = self
                .tm
                .get(var)
                .map(|d| d.sort)
                .ok_or_else(|| format!("`{name}` has no sort"))?;
            let lit = fairness::value_literal(value, sort, self.tm, self.encoder, &mut fresh)
                .ok_or_else(|| {
                    format!(
                        "the value of `{name}` ({value:?}) has no literal form, so the state \
                         cannot be pinned into the transition relation"
                    )
                })?;
            lits.insert(Name::from(name.clone()), lit);
        }
        Ok(lits)
    }

    /// `term` with its unprimed state variables replaced by `state`'s
    /// values. Already skolemized, as the checker prepared it: the
    /// transition relation is the lasso's own term, whose witnesses are
    /// declared, and a fresh pass would mint others.
    fn pin(&mut self, term: &KeraRef, state: &Node) -> Res<KeraRef> {
        let lits = self.literals(state, 0)?;
        Ok(nixie_tla::lower::pin_unprimed(term, &lits))
    }

    /// The skolem witnesses' values in `model` at `step`, for the trace the
    /// evaluator replays (a name with no term there is simply absent).
    fn witnesses(&mut self, step: u32, model: &Model) -> Res<Node> {
        let names: Vec<String> = self
            .encoder
            .declared_names()
            .filter(|n| nixie_tla::lower::is_skolem_witness(n))
            .map(str::to_string)
            .collect();
        let mut out = Node::new();
        for name in names {
            if let Some(v) = self.decode_one(&name, step, model)? {
                out.insert(name, v);
            }
        }
        Ok(out)
    }

    /// Decode one name's value out of `model`; `None` when the name has no
    /// term at `step`.
    fn decode_one(&mut self, name: &str, step: u32, model: &Model) -> Res<Option<Value>> {
        let Some(t) = self.encoder.var_at(name, step) else {
            return Ok(None);
        };
        let d = self.encoder.domain_at(name, step);
        crate::trace::decode(t, d, model, self.tm)
            .map(Some)
            .map_err(|e| Stop::Unknown(format!("`{name}` at step {step}: {e}")))
    }

    /// Decode a whole state at `step`: every specification variable, or the
    /// reason it cannot be.
    fn decode_state(&mut self, step: u32, model: &Model) -> Res<Node> {
        let mut node = Node::new();
        for name in self.vars {
            let v = self.decode_one(name, step, model)?.ok_or_else(|| {
                format!(
                    "`{name}` is not constrained at step {step}; the state it denotes is not \
                     one value"
                )
            })?;
            node.insert(name.clone(), v);
        }
        Ok(node)
    }

    /// `\/_v v@step # value`: rules one decoded state out of a query. The
    /// value is a kernel literal encoded at `step` – a set or a function has
    /// one, where it has no term of its own (`trace::encode_value`).
    fn block(&mut self, node: &Node, step: u32) -> Res<TermId> {
        let mut clause: Vec<TermId> = Vec::new();
        for (name, value) in node {
            let var = self
                .encoder
                .var_at(name, step)
                .ok_or_else(|| format!("`{name}` has no term"))?;
            let sort = self
                .tm
                .get(var)
                .map(|d| d.sort)
                .ok_or_else(|| format!("`{name}` has no sort"))?;
            let mut fresh = 0u32;
            let lit = fairness::value_literal(value, sort, self.tm, self.encoder, &mut fresh)
                .ok_or_else(|| {
                    format!(
                        "`{name}` has a value with no literal form ({value:?}), so that state \
                         cannot be ruled out to enumerate the next"
                    )
                })?;
            let lit = self.enc(&lit, step)?;
            let eq = self.tm.mk_eq(var, lit);
            clause.push(self.tm.mk_not(eq));
        }
        if clause.is_empty() {
            return Err(
                "the specification has no state variable, so states cannot be told apart".into(),
            );
        }
        Ok(self.tm.mk_or(clause))
    }

    /// One model out of `solver`, or `None` on `Unsat`; `Unknown` is refused.
    fn next_model(&mut self, solver: &mut Solver, what: &str) -> Res<Option<Model>> {
        match solver.check(self.tm) {
            SolverResult::Sat => solver
                .model()
                .cloned()
                .map(Some)
                .ok_or_else(|| "the solver produced no model".into()),
            SolverResult::Unsat => Ok(None),
            SolverResult::Unknown => Err(Stop::Unknown(format!(
                "the solver could not decide whether {what}"
            ))),
        }
    }
}

fn over_budget(graph: &Graph, max_states: usize) -> Res<()> {
    if graph.states.len() > max_states {
        return Err(format!(
            "the state space exceeds the budget of {max_states} state(s); the property is \
             proved only by exhausting it (raise --max-states for a larger finite model)"
        )
        .into());
    }
    Ok(())
}

/// Every initial state: `Init` (and the `CONSTRAINT`s) at step 0, each model
/// read back and ruled out, until `Unsat`. The first model, for the
/// constants; `None` when the specification has no initial state.
fn enumerate_initial(
    ctx: &mut Context,
    init: &KeraRef,
    graph: &mut Graph,
    max_states: usize,
) -> Res<Option<Model>> {
    let mut solver = ctx.solver()?;
    let t = ctx.encode_at(init, 0).map_err(|why| {
        Stop::Setup(SetupError::Encode {
            name: "Init".to_string(),
            why,
        })
    })?;
    solver.assert(t, ctx.tm);
    for c in ctx.query.state_constraints {
        let t = ctx.encode_at(c, 0).map_err(|why| {
            Stop::Setup(SetupError::Encode {
                name: "CONSTRAINT".to_string(),
                why,
            })
        })?;
        solver.assert(t, ctx.tm);
    }
    let mut first: Option<Model> = None;
    loop {
        over_budget(graph, max_states)?;
        let Some(model) = ctx.next_model(&mut solver, "Init has a further state")? else {
            break;
        };
        if first.is_none() {
            first = Some(model.clone());
        }
        let node = ctx.decode_state(0, &model)?;
        let witness = ctx.witnesses(0, &model)?;
        let is_new = !graph.index.contains_key(&node);
        let id = graph.intern(node.clone());
        if is_new {
            graph.initial.push(id);
            graph.init_witness.insert(id, witness);
        }
        solver.assert(ctx.block(&node, 0)?, ctx.tm);
    }
    Ok(first)
}

/// The successors of every state, as the states are discovered: the
/// transition relation pinned into each (step 0 to step 1), each successor
/// read back and ruled out, until `Unsat`.
fn enumerate_successors(
    ctx: &mut Context,
    transition: &KeraRef,
    graph: &mut Graph,
    max_states: usize,
) -> Res<()> {
    let mut i = 0usize;
    while i < graph.states.len() {
        let from = graph.states.node(i);
        let pinned = ctx.pin(transition, &from)?;
        let mut solver = ctx.solver()?;
        let t = ctx.encode_at(&pinned, 0).map_err(|why| {
            Stop::Setup(SetupError::Encode {
                name: "Next".to_string(),
                why: format!("pinned into a concrete state: {why}"),
            })
        })?;
        solver.assert(t, ctx.tm);
        for c in ctx.query.action_constraints {
            let t = ctx.encode_at(c, 0).map_err(|why| {
                Stop::Setup(SetupError::Encode {
                    name: "ACTION_CONSTRAINT".to_string(),
                    why,
                })
            })?;
            solver.assert(t, ctx.tm);
        }
        for c in ctx.query.state_constraints {
            let t = ctx.encode_at(c, 1).map_err(|why| {
                Stop::Setup(SetupError::Encode {
                    name: "CONSTRAINT".to_string(),
                    why,
                })
            })?;
            solver.assert(t, ctx.tm);
        }
        loop {
            over_budget(graph, max_states)?;
            let Some(model) =
                ctx.next_model(&mut solver, &format!("state {i} has a further successor"))?
            else {
                break;
            };
            let to = ctx.decode_state(1, &model)?;
            // The witnesses of the step just read: unprimed names of the
            // transition relation, evaluated at the pinned state's step.
            let witness = ctx.witnesses(0, &model)?;
            let target = graph.intern(to.clone());
            let e = graph.edge(i, target)?;
            graph.edge_witness.insert(e, witness);
            solver.assert(ctx.block(&to, 1)?, ctx.tm);
        }
        i += 1;
    }
    Ok(())
}

/// The frame containment obligation (#20, step 6) on every enumerated
/// state: with the state pinned, `~(v \subseteq U)` must be `Unsat`.
fn probe_frames(ctx: &mut Context, graph: &Graph) -> Res<()> {
    let (sets, funs) = ctx.encoder.framed_names();
    // The lasso's own bookkeeping (`__saved_v`, a frozen copy of `v`) has a
    // frame of its own; its containment is `v`'s, and it is not part of a
    // concrete state.
    let bookkeeping = |n: &str| {
        n.starts_with(crate::temporal::SAVED)
            || n.starts_with(crate::temporal::TEMPORAL)
            || n.starts_with(crate::temporal::IN_LOOP)
            || n.starts_with(fairness::AUX_PREFIX)
    };
    let names: Vec<(String, bool)> = sets
        .into_iter()
        .filter(|n| !bookkeeping(n))
        .map(|n| (n, false))
        .chain(
            funs.into_iter()
                .filter(|n| !bookkeeping(n))
                .map(|n| (n, true)),
        )
        .collect();
    for i in 0..graph.states.len() {
        let state = &graph.states.node(i);
        let lits = ctx.literals(state, 0)?;
        for (name, fun) in &names {
            let mut solver = ctx.solver()?;
            let holder = if *fun {
                ctx.encoder.domain_at(name, 0)
            } else {
                ctx.encoder.var_at(name, 0)
            }
            .ok_or_else(|| format!("the frame of `{name}` cannot be stated at a concrete state"))?;
            let u = ctx
                .encoder
                .universe_set_at(name, 0, *fun, ctx.tm)
                .ok_or_else(|| {
                    format!("the frame of `{name}` cannot be stated at a concrete state")
                })?;
            let mut same: Vec<TermId> = Vec::new();
            for (n, lit) in &lits {
                let var = ctx
                    .encoder
                    .var_at(n.as_str(), 0)
                    .ok_or_else(|| format!("`{n}` has no term"))?;
                let value = ctx.enc(lit, 0)?;
                same.push(ctx.tm.mk_eq(var, value));
            }
            solver.assert(ctx.tm.mk_and(same), ctx.tm);
            solver.push();
            let subset = ctx.tm.mk_set_subset(holder, u);
            let escape = ctx.tm.mk_not(subset);
            solver.assert(escape, ctx.tm);
            let answer = solver.check(ctx.tm);
            solver.pop();
            if answer != SolverResult::Unsat {
                return Err(format!(
                    "a reachable state (number {i}) has a member of `{name}` outside the \
                     frame's universe ({}); the transition relation is an approximation \
                     there, and a proof cannot rest on it",
                    match answer {
                        SolverResult::Sat => "containment falsified",
                        _ => "containment undecided",
                    }
                )
                .into());
            }
        }
    }
    Ok(())
}

/// The fairness facts: per instance, assumed and enabled per state, taken
/// per edge, with enabledness cross-checked between the solver's `ENABLED`
/// and the explicit successors.
fn fairness_facts(
    ctx: &mut Context,
    graph: &Graph,
    instances: &[Instance],
    consts: &Constants,
    transition: &KeraRef,
) -> Res<Vec<Facts>> {
    let envs: Vec<State> = (0..graph.states.len())
        .map(|i| graph.states.env(consts, i))
        .collect();
    let query = fairness::EnabledQuery {
        syms: ctx.query.syms(),
        assumed: ctx.query.assumed,
        limit: ctx.query.limit,
        settings: ctx.query.settings,
        // Encoded one step past: no variable of any unrolling lives there.
        depth: 1,
    };
    let mut out: Vec<Facts> = Vec::with_capacity(instances.len());
    for inst in instances {
        let one = [inst.clone()];
        let mut assumed = Bits::default();
        let mut enabled = Bits::default();
        for (s, env) in envs.iter().enumerate() {
            let a = fairness::assumed(&one, env)?[0];
            assumed.push(a);
            if !a {
                enabled.push(false);
                continue;
            }
            // `ENABLED <A>_v`: the step – the action, and the subscript
            // changing – pinned into the state, a next state free.
            let solver_enabled = fairness::enabled(ctx.encoder, &inst.step, env, &query, ctx.tm)?;
            // The same question over the explicit successors, by the evaluator.
            let mut eval_enabled = false;
            for e in graph.out(s) {
                let t = graph.ends(e).1;
                if fairness::taken_on(&one, env, &envs[t])?[0] {
                    eval_enabled = true;
                    break;
                }
            }
            let enabled_here = match (solver_enabled, eval_enabled) {
                (true, true) => true,
                (false, false) => false,
                (false, true) => {
                    return Err(format!(
                        "`{}`: the evaluator finds a successor of state {s} that takes the \
                         step and the solver does not find the step enabled there; the two \
                         disagree and the proof cannot rest on either",
                        inst.rendered
                    )
                    .into());
                }
                (true, false) => {
                    // Enabled through a next state that is not a successor?
                    // `ENABLED` is a statement about the action alone, so
                    // that is legitimate – unless the step is a subaction of
                    // the transition relation, in which case every witness
                    // is a successor and the two disagree.
                    let mut solver = ctx.solver()?;
                    let node = graph.states.node(s);
                    let step = ctx.pin(&inst.step, &node)?;
                    let not_next = Kera::Not(ctx.pin(transition, &node)?).rc();
                    solver.assert(ctx.enc(&step, 0)?, ctx.tm);
                    solver.assert(ctx.enc(&not_next, 0)?, ctx.tm);
                    match solver.check(ctx.tm) {
                        SolverResult::Sat => true,
                        SolverResult::Unsat => {
                            return Err(format!(
                                "`{}`: the solver finds the step enabled at state {s} through \
                                 no successor of that state, and no successor takes it; the \
                                 two disagree and the proof cannot rest on either",
                                inst.rendered
                            )
                            .into());
                        }
                        SolverResult::Unknown => {
                            return Err(format!(
                                "`{}`: whether the step is enabled at state {s} through a \
                                 non-successor could not be decided",
                                inst.rendered
                            )
                            .into());
                        }
                    }
                }
            };
            enabled.push(enabled_here);
        }
        let mut taken = Bits::zeros(graph.edges.len());
        for e in 0..graph.edges.len() {
            let (s, t) = graph.ends(e);
            if assumed[s] && fairness::taken_on(&one, &envs[s], &envs[t])?[0] {
                taken.set(e);
            }
        }
        out.push(Facts {
            kind: inst.kind,
            assumed,
            enabled,
            taken,
        });
    }
    Ok(out)
}
