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

use std::cell::Cell;
use std::collections::{BTreeMap, HashMap, HashSet, VecDeque};
use std::rc::Rc;
use std::sync::Arc;

use nixie_core::{TermId, TermManager};
use nixie_solver::{Model, Solver, SolverResult};
use nixie_tla::Value;
use nixie_tla::kera::{Kera, KeraRef, Name, Temporal};

use super::{Bmc, Outcome, SetupError, Verification};
use crate::compact::{Bits, Rows};
use crate::fairness::{self, Instance, Kind};
use crate::trace::{State, Trace};

/// The most temporal nodes a proof's product graph is built for: the
/// product has `2^m` positions per state and as many edges per edge, and
/// the search is linear in its edges.
pub const MAX_TEMPORAL_NODES: usize = 10;

/// A reachable state: the specification's own variables, by name, in a
/// deterministic order (the key the graph is indexed by).
pub(crate) type Node = BTreeMap<String, Value>;

/// The constants' values, read once from the first model.
pub(crate) type Constants = nixie_tla::Env;

/// Why the proof stopped short of a verdict, or a set-up error to report as
/// the check's own failure.
pub(crate) enum Stop {
    /// The caller's `Unknown`, with the reason.
    Unknown(String),
    /// A formula has no encoding.
    Setup(SetupError),
}

impl std::fmt::Display for Stop {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::Unknown(why) => f.write_str(why),
            Self::Setup(e) => write!(f, "{e}"),
        }
    }
}

impl From<String> for Stop {
    fn from(s: String) -> Self {
        Self::Unknown(s)
    }
}

impl From<&str> for Stop {
    fn from(s: &str) -> Self {
        Self::Unknown(s.to_string())
    }
}

impl From<SetupError> for Stop {
    fn from(e: SetupError) -> Self {
        Self::Setup(e)
    }
}

pub(crate) type Res<T> = Result<T, Stop>;

/// A graph's states, in discovery order. The solver enumeration's are
/// nodes. The explicit engine's are **collapsed**, as SPIN's COLLAPSE
/// compression keeps them: each variable's distinct values held once, a
/// state the row of its values' indices – a few bytes a state where a node
/// is a copy of every value – and a node or an environment is built from
/// a row when it is asked for.
#[derive(Debug)]
pub(crate) enum States {
    Nodes(Vec<Node>),
    Collapsed(Collapsed),
}

/// States as rows of indices into per-variable tables of values.
#[derive(Debug, Default)]
pub(crate) struct Collapsed {
    /// The variables, in row order.
    pub(crate) vars: Vec<nixie_tla::Name>,
    /// Per variable: its distinct values.
    pub(crate) tables: Vec<Vec<Value>>,
    /// Per state: the index of each variable's value in its table.
    pub(crate) rows: Rows,
}

impl Default for States {
    fn default() -> Self {
        Self::Nodes(Vec::new())
    }
}

impl States {
    pub(crate) fn len(&self) -> usize {
        match self {
            Self::Nodes(v) => v.len(),
            Self::Collapsed(c) => c.rows.len(),
        }
    }

    /// State `i` as a node.
    pub(crate) fn node(&self, i: usize) -> Node {
        match self {
            Self::Nodes(v) => v[i].clone(),
            Self::Collapsed(c) => c
                .vars
                .iter()
                .zip(c.rows.row(i))
                .zip(&c.tables)
                .map(|((name, &ix), table)| (name.to_string(), Value::clone(&table[ix as usize])))
                .collect(),
        }
    }

    /// State `i` with the constants: an evaluation environment.
    pub(crate) fn env(&self, consts: &Constants, i: usize) -> State {
        self.env_of_vars(consts, i, None)
    }

    /// State `i` with the constants, only the variables in `only` when it
    /// is given: the environment of a formula that reads no others.
    pub(crate) fn env_of_vars(
        &self,
        consts: &Constants,
        i: usize,
        only: Option<&HashSet<String>>,
    ) -> State {
        let wanted = |k: &str| only.is_none_or(|o| o.contains(k));
        let mut env = consts.clone();
        match self {
            Self::Nodes(v) => env.extend(
                v[i].iter()
                    .filter(|(k, _)| wanted(k))
                    .map(|(k, x)| (nixie_tla::Name::from(k), x.clone())),
            ),
            Self::Collapsed(c) => {
                for ((name, &ix), table) in c.vars.iter().zip(c.rows.row(i)).zip(&c.tables) {
                    if wanted(name.as_str()) {
                        env.insert(name.clone(), Value::clone(&table[ix as usize]));
                    }
                }
            }
        }
        env
    }

    /// Append a node. Only the solver enumeration appends, and its states
    /// are nodes; collapsed ones are expanded first.
    fn push_node(&mut self, node: Node) {
        match self {
            Self::Nodes(v) => v.push(node),
            Self::Collapsed(_) => {
                let mut nodes: Vec<Node> = (0..self.len()).map(|i| self.node(i)).collect();
                nodes.push(node);
                *self = Self::Nodes(nodes);
            }
        }
    }
}

/// Environments built from a graph's states on demand, the last few kept:
/// a graph's edges are grouped by source, so the source's is reused, and
/// no environment of every state is ever held at once.
pub(crate) struct Envs<'g> {
    graph: &'g Graph,
    consts: &'g Constants,
    /// The variables to build, when not all of them.
    only: Option<HashSet<String>>,
    kept: Vec<(usize, Rc<State>)>,
}

impl<'g> Envs<'g> {
    pub(crate) fn new(graph: &'g Graph, consts: &'g Constants) -> Self {
        Self {
            graph,
            consts,
            only: None,
            kept: Vec::with_capacity(4),
        }
    }

    /// Environments of only the variables `prop`'s state formulas read: a
    /// copy of a state is most of a product's time, and a property usually
    /// reads few of the variables. A formula that calls a recursive
    /// operator or asks `ENABLED` may read any, and gets them all.
    fn for_property(graph: &'g Graph, consts: &'g Constants, prop: &Temporal) -> Self {
        let mut env = Self::new(graph, consts);
        let mut names: HashSet<String> = HashSet::new();
        let mut seen: HashSet<*const Kera> = HashSet::new();
        let mut temporal = vec![prop];
        let mut all = false;
        while let Some(t) = temporal.pop() {
            match t {
                Temporal::Node(k) => {
                    let mut stack = vec![k];
                    while let Some(k) = stack.pop() {
                        if !seen.insert(Arc::as_ptr(k)) {
                            continue;
                        }
                        match k.as_ref() {
                            Kera::Var(n) => {
                                names.insert(n.as_str().to_string());
                            }
                            Kera::RecCall { .. } | Kera::Enabled(_) => all = true,
                            _ => {}
                        }
                        stack.extend(k.as_ref().children());
                    }
                }
                Temporal::Always(x) | Temporal::Eventually(x) | Temporal::Not(x) => {
                    temporal.push(x);
                }
                Temporal::And(a, b)
                | Temporal::Or(a, b)
                | Temporal::Implies(a, b)
                | Temporal::Equiv(a, b) => {
                    temporal.push(a);
                    temporal.push(b);
                }
                Temporal::Ite(c, a, b) => {
                    temporal.push(c);
                    temporal.push(a);
                    temporal.push(b);
                }
            }
        }
        if !all {
            env.only = Some(names);
        }
        env
    }

    pub(crate) fn get(&mut self, i: usize) -> Rc<State> {
        if let Some((_, e)) = self.kept.iter().find(|(j, _)| *j == i) {
            return Rc::clone(e);
        }
        let e = Rc::new(
            self.graph
                .states
                .env_of_vars(self.consts, i, self.only.as_ref()),
        );
        if self.kept.len() >= 4 {
            self.kept.remove(0);
        }
        self.kept.push((i, Rc::clone(&e)));
        e
    }
}

/// The ids of each state's outgoing edges, in order.
#[derive(Debug)]
pub(crate) enum Out {
    /// A list per state: the edges of a graph built an edge at a time.
    Lists(Vec<Vec<u32>>),
    /// The edges stand state by state: where each state's begin, and past
    /// the last state where they end.
    Ranges(Vec<u32>),
}

impl Default for Out {
    fn default() -> Self {
        Self::Lists(Vec::new())
    }
}

/// The explicit state graph.
#[derive(Debug, Default)]
pub(crate) struct Graph {
    /// The states, in discovery order.
    pub(crate) states: States,
    /// Each state's index (`Value` has no `Hash`, so a tree map).
    pub(crate) index: BTreeMap<Node, usize>,
    /// The initial states, in discovery order.
    pub(crate) initial: Vec<usize>,
    /// The edges, in discovery order: `(from, to)`.
    pub(crate) edges: Vec<(u32, u32)>,
    /// For each state, the ids of its outgoing edges, in order.
    pub(crate) out: Out,
    /// Per edge that has any: the skolem witnesses' values on the step it was read from
    /// – "some member at the step the quantifier is evaluated", which the
    /// transition relation names and the evaluator must be told.
    pub(crate) edge_witness: BTreeMap<usize, Node>,
    /// Per initial state: the witnesses `Init` was read with.
    pub(crate) init_witness: BTreeMap<usize, Node>,
}

impl Graph {
    pub(crate) fn intern(&mut self, node: Node) -> usize {
        if let Some(&i) = self.index.get(&node) {
            return i;
        }
        let i = self.states.len();
        self.index.insert(node.clone(), i);
        self.states.push_node(node);
        if let Out::Lists(out) = &mut self.out {
            out.push(Vec::new());
        }
        i
    }

    /// The ids of the edges out of `s`, in order.
    pub(crate) fn out(&self, s: usize) -> impl Iterator<Item = usize> + '_ {
        let (range, list): (std::ops::Range<usize>, &[u32]) = match &self.out {
            Out::Lists(out) => (0..0, &out[s]),
            Out::Ranges(at) => (at[s] as usize..at[s + 1] as usize, &[]),
        };
        range.chain(list.iter().map(|&e| e as usize))
    }

    /// Edge `e`: from, to.
    pub(crate) fn ends(&self, e: usize) -> (usize, usize) {
        let (s, t) = self.edges[e];
        (s as usize, t as usize)
    }

    /// The edge `from -> to`, its id, in a graph built an edge at a time.
    pub(crate) fn edge(&mut self, from: usize, to: usize) -> Res<usize> {
        if let Some(e) = self.out(from).find(|&e| self.ends(e).1 == to) {
            return Ok(e);
        }
        let e = self.edges.len();
        let small = |x: usize| u32::try_from(x).map_err(|_| "more than 2^32 states or edges");
        let edge = (small(from)?, small(to)?);
        match &mut self.out {
            Out::Lists(out) => out[from].push(small(e)?),
            Out::Ranges(_) => return Err("internal: an edge added to a finished graph".into()),
        }
        self.edges.push(edge);
        Ok(e)
    }
}

/// The fairness facts of the graph, per instance.
#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) struct Facts {
    pub(crate) kind: Kind,
    /// Per state: whether the instance is assumed there (its guards).
    pub(crate) assumed: Bits,
    /// Per state: whether its step is enabled there (meaningful where
    /// assumed).
    pub(crate) enabled: Bits,
    /// Per edge: whether its step is taken (meaningful where the source
    /// state assumes the instance).
    pub(crate) taken: Bits,
}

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

/// A lasso as the search found it: the positions (state indices), the edge
/// taken out of each (the closing one included, out of the last position),
/// and where the cycle starts; the last position's successor is the
/// cycle's first.
pub(crate) struct Walk {
    pub(crate) positions: Vec<usize>,
    pub(crate) steps: Vec<usize>,
    pub(crate) cycle_at: usize,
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
            Self::cross_check(&graph, &facts, &lasso.prop, &constant_values, &walked)?;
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

/// The truth of a temporal tree at `pos` on the lasso `states` whose cycle
/// starts at `cycle_at` (the last state's successor is `cycle_at`): the
/// suffix semantics of `[]`/`<>` on an ultimately periodic word, computed
/// bottom-up with the evaluator on the leaves. Independent of the product
/// graph the search uses, which is what makes it a verification.
pub(crate) fn lasso_value(
    t: &Temporal,
    states: &[State],
    cycle_at: usize,
    pos: usize,
) -> Res<bool> {
    let n = states.len();
    let mut ev = nixie_tla::Evaluator::new();
    let mut memo: nixie_tla::Map<(*const Temporal, usize), bool> = Default::default();
    go(t, pos, states, cycle_at, n, &mut ev, &mut memo)
}

fn go(
    t: &Temporal,
    pos: usize,
    states: &[State],
    cycle_at: usize,
    n: usize,
    ev: &mut nixie_tla::Evaluator,
    memo: &mut nixie_tla::Map<(*const Temporal, usize), bool>,
) -> Res<bool> {
    nixie_core::stack_guard!(Err(Stop::Unknown("stack budget exhausted".to_string())));
    let key = (t as *const Temporal, pos);
    if let Some(&v) = memo.get(&key) {
        return Ok(v);
    }
    let v = match t {
        Temporal::Node(k) => {
            let next = &states[if pos + 1 == n { cycle_at } else { pos + 1 }];
            let r = if super::mentions_prime(k) {
                ev.eval_action(k, &states[pos], next)
            } else {
                ev.eval_state(k, &states[pos])
            };
            match r {
                Ok(Value::Bool(b)) => b,
                Ok(v) => return Err(format!("a leaf evaluated to {v}, not a Boolean").into()),
                Err(e) => return Err(format!("a leaf could not be evaluated: {e}").into()),
            }
        }
        Temporal::Not(x) => !go(x, pos, states, cycle_at, n, ev, memo)?,
        Temporal::And(a, b) => {
            go(a, pos, states, cycle_at, n, ev, memo)? && go(b, pos, states, cycle_at, n, ev, memo)?
        }
        Temporal::Or(a, b) => {
            go(a, pos, states, cycle_at, n, ev, memo)? || go(b, pos, states, cycle_at, n, ev, memo)?
        }
        Temporal::Implies(a, b) => {
            !go(a, pos, states, cycle_at, n, ev, memo)?
                || go(b, pos, states, cycle_at, n, ev, memo)?
        }
        Temporal::Equiv(a, b) => {
            go(a, pos, states, cycle_at, n, ev, memo)? == go(b, pos, states, cycle_at, n, ev, memo)?
        }
        Temporal::Ite(c, x, y) => {
            if go(c, pos, states, cycle_at, n, ev, memo)? {
                go(x, pos, states, cycle_at, n, ev, memo)?
            } else {
                go(y, pos, states, cycle_at, n, ev, memo)?
            }
        }
        Temporal::Always(x) => {
            let mut holds = true;
            for j in (pos..n).chain(cycle_at..n) {
                if !go(x, j, states, cycle_at, n, ev, memo)? {
                    holds = false;
                    break;
                }
            }
            holds
        }
        Temporal::Eventually(x) => {
            let mut holds = false;
            for j in (pos..n).chain(cycle_at..n) {
                if go(x, j, states, cycle_at, n, ev, memo)? {
                    holds = true;
                    break;
                }
            }
            holds
        }
    };
    memo.insert(key, v);
    Ok(v)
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

// ======== the product graph and the cycle search ========

/// The property's temporal nodes, in a deterministic (post-)order.
struct Temporals<'a> {
    /// The `[]`/`<>` nodes, by id.
    at: Vec<&'a Temporal>,
}

fn collect_temporals<'a>(t: &'a Temporal, out: &mut Vec<&'a Temporal>) {
    nixie_core::stack_guard!();
    // Post-order, so a node comes after its temporal children.
    match t {
        Temporal::Always(x) | Temporal::Eventually(x) => collect_temporals(x, out),
        Temporal::Not(x) => collect_temporals(x, out),
        Temporal::And(a, b)
        | Temporal::Or(a, b)
        | Temporal::Implies(a, b)
        | Temporal::Equiv(a, b) => {
            collect_temporals(a, out);
            collect_temporals(b, out);
        }
        Temporal::Ite(c, x, y) => {
            collect_temporals(c, out);
            collect_temporals(x, out);
            collect_temporals(y, out);
        }
        Temporal::Node(_) => {}
    }
    if matches!(t, Temporal::Always(_) | Temporal::Eventually(_)) {
        out.push(t);
    }
}

impl<'a> Temporals<'a> {
    fn new(prop: &'a Temporal) -> Res<Self> {
        let mut at = Vec::new();
        collect_temporals(prop, &mut at);
        if at.len() > MAX_TEMPORAL_NODES {
            return Err(format!(
                "the property has {} temporal nodes; the unbounded search is built for at most \
                 {MAX_TEMPORAL_NODES}",
                at.len()
            )
            .into());
        }
        Ok(Self { at })
    }

    fn id(&self, t: &Temporal) -> Option<usize> {
        self.at.iter().position(|p| std::ptr::eq(*p, t))
    }

    fn operand(&self, id: usize) -> &'a Temporal {
        match self.at[id] {
            Temporal::Always(x) | Temporal::Eventually(x) => x,
            _ => unreachable!("a temporal node"),
        }
    }

    fn is_eventually(&self, id: usize) -> bool {
        matches!(self.at[id], Temporal::Eventually(_))
    }
}

/// What one edge of the state graph says at one position of the product:
/// with the temporal nodes' **next** values given (bit `id` of the
/// assignment the row is indexed by), the tableau's recurrences give the
/// root's value at this position (`root`) and the nodes' values here
/// (`prev`, bit `id`); `child` is each node's operand's value here.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
struct Step {
    root: bool,
    prev: u32,
    child: u32,
}

/// The product graph: for every state edge and every assignment of next
/// values, the step; and the product edges by source position
/// (`state * nb + bits`).  Edges that observed the property alike share one
/// row (see `ObsNode`).
struct Product {
    m: usize,
    /// The distinct rows, end to end: `2^m` steps each.
    rows: Vec<Step>,
    /// Per edge: its row in `rows`.
    row_of: Vec<u32>,
    /// The product edges, by source position: those of `p` are
    /// `succ[succ_at[p]..succ_at[p + 1]]`, each its target state and bits.
    succ_at: Vec<usize>,
    succ: Vec<(u32, u32)>,
    /// What the build did, for the measurement behind issue #119.
    stats: ProductStats,
}

impl Product {
    /// What edge `e` says with the temporal nodes' next values `next`.
    fn step(&self, e: usize, next: u32) -> Step {
        self.rows[((self.row_of[e] as usize) << self.m) + next as usize]
    }

    /// The product edges out of `(s, bits)`.
    fn succ(&self, s: usize, bits: u32) -> &[(u32, u32)] {
        let p = (s << self.m) + bits as usize;
        &self.succ[self.succ_at[p]..self.succ_at[p + 1]]
    }
}

/// The rows built so far, keyed by the leaf observations their construction
/// demanded: the root asks nothing, each node asks one leaf not asked
/// before it on the path, its two branches are the answers, and a node
/// at which the demands end holds the reference edge's row.
///
/// An edge is probed down the trie: each leaf on the path is evaluated on
/// it (served from the edge's memo when asked again), and the answer picks
/// the branch.  A probe that reaches a row reuses it; that is sound
/// because the leaves a walk demands are a function of the tree, the
/// assignment and the answers given so far, so an edge that answered alike
/// on every leaf the reference demanded demands exactly those leaves and no
/// others – the short circuits fall the same way – and computes the same
/// row.  A leaf on the path that fails to evaluate on the probed edge fails
/// on its own walk too, at the same point and with the same message: the
/// path to it is the walk's.  A probe that runs out of path runs the walk
/// with the demands recorded and inserts the rest.
struct ObsNode {
    leaf: Option<KeraRef>,
    yes: Option<Box<ObsNode>>,
    no: Option<Box<ObsNode>>,
    /// The number of the row, in the product's.
    row: Option<u32>,
}

impl ObsNode {
    fn root() -> Self {
        ObsNode {
            leaf: None,
            yes: None,
            no: None,
            row: None,
        }
    }

    /// Probe an edge, evaluating each leaf on the path through `leaf`: the
    /// row the path ends at, if it ends at one.
    fn probe(&self, leaf: &mut dyn FnMut(&KeraRef) -> Res<bool>) -> Res<Option<u32>> {
        let mut node = self;
        loop {
            if let Some(row) = node.row {
                return Ok(Some(row));
            }
            let Some(k) = &node.leaf else {
                return Ok(None);
            };
            let v = leaf(k)?;
            let next = if v {
                node.yes.as_deref()
            } else {
                node.no.as_deref()
            };
            node = match next {
                Some(n) => n,
                None => return Ok(None),
            };
        }
    }

    /// Insert `row` under the demands of a walk (leaf, answer), in order:
    /// a leaf asked before on the path is skipped – its answer is the
    /// memo's, the one the probe saw – and each new leaf's answer opens the
    /// branch to the next; the last leaves `row`.  The prefix the probe
    /// walked already exists; the walk below it is created.
    fn extend(&mut self, demands: &[(KeraRef, bool)], row: u32) {
        let mut node = self;
        let mut asked: Vec<*const Kera> = Vec::new();
        for (k, v) in demands {
            if asked.contains(&Arc::as_ptr(k)) {
                continue;
            }
            asked.push(Arc::as_ptr(k));
            // A row here would mean a reference edge demanded fewer leaves
            // while answering alike, which the demand determinism rules out.
            debug_assert!(
                node.row.is_none(),
                "a demand sequence extends a complete one"
            );
            if node.leaf.is_none() {
                node.leaf = Some(Arc::clone(k));
            }
            debug_assert!(node.leaf.as_ref().map(Arc::as_ptr) == Some(Arc::as_ptr(k)));
            let slot = if *v { &mut node.yes } else { &mut node.no };
            node = slot.get_or_insert_with(|| Box::new(ObsNode::root()));
        }
        node.row = Some(row);
    }
}

/// Evaluate the tree with the temporal nodes' next values `next`, their
/// values here written to `values`; `leaf` evaluates a state/action leaf.
fn local(
    t: &Temporal,
    tp: &Temporals,
    leaf: &mut dyn FnMut(&KeraRef) -> Res<bool>,
    next: u32,
    values: &mut [bool],
) -> Res<bool> {
    nixie_core::stack_guard!(Err(Stop::Unknown("stack budget exhausted".to_string())));
    Ok(match t {
        Temporal::Node(k) => leaf(k)?,
        Temporal::Not(x) => !local(x, tp, leaf, next, values)?,
        Temporal::And(a, b) => {
            local(a, tp, leaf, next, values)? && local(b, tp, leaf, next, values)?
        }
        Temporal::Or(a, b) => {
            local(a, tp, leaf, next, values)? || local(b, tp, leaf, next, values)?
        }
        Temporal::Implies(a, b) => {
            !local(a, tp, leaf, next, values)? || local(b, tp, leaf, next, values)?
        }
        Temporal::Equiv(a, c) => {
            local(a, tp, leaf, next, values)? == local(c, tp, leaf, next, values)?
        }
        Temporal::Ite(c, x, y) => {
            if local(c, tp, leaf, next, values)? {
                local(x, tp, leaf, next, values)?
            } else {
                local(y, tp, leaf, next, values)?
            }
        }
        Temporal::Always(x) => {
            let id = tp.id(t).ok_or("a temporal node without an id")?;
            let child = local(x, tp, leaf, next, values)?;
            let v = child && (next >> id) & 1 == 1;
            values[id] = v;
            v
        }
        Temporal::Eventually(x) => {
            let id = tp.id(t).ok_or("a temporal node without an id")?;
            let child = local(x, tp, leaf, next, values)?;
            let v = child || (next >> id) & 1 == 1;
            values[id] = v;
            v
        }
    })
}

/// What a product build did, for the measurement behind issue #119 (the
/// share of a product's rows that repeat another edge's row); read back
/// from the prover as [`super::Bmc::product_stats`].
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct ProductStats {
    /// State edges the product was built over.
    pub edges: u64,
    /// The property's temporal nodes, in bits.
    pub nodes: u64,
    /// Rows the product stands for (`edges × 2^m`).
    pub rows: u64,
    /// Distinct rows among them.
    pub distinct: u64,
    /// Leaf evaluations (memo hits excluded).
    pub leaf_evals: u64,
    /// Tree walks (`local` calls) the rows' construction made: one set per
    /// distinct observation, none for a reused row.
    pub walks: u64,
}

/// Build the product: every state edge × every assignment of next values,
/// once per distinct observation of the property (issue #119): on
/// `fsm`-shaped and counter products 99.99 % of the rows repeat another
/// edge's (`studies/2026-12-05-issue-119-shared-rows.md`).
fn product(graph: &Graph, prop: &Temporal, tp: &Temporals, consts: &Constants) -> Res<Product> {
    let m = tp.at.len();
    let nb = 1u32 << m;
    let leaf_evals = Cell::new(0u64);
    let walks = Cell::new(0u64);
    let mut envs = Envs::for_property(graph, consts, prop);
    let mut ev = nixie_tla::Evaluator::new();
    // The current edge's leaves: an edge asks for its own alone.
    let mut leaf_memo: nixie_tla::Map<*const Kera, bool> = Default::default();
    // Whether a leaf is read of a step: a question of its term, not of the
    // edge.
    let mut leaf_steps: nixie_tla::Map<*const Kera, bool> = Default::default();
    let mut trie = ObsNode::root();
    let mut rows: Vec<Step> = Vec::new();
    let mut row_of: Vec<u32> = Vec::with_capacity(graph.edges.len());
    for e in 0..graph.edges.len() {
        let (s, t) = graph.ends(e);
        leaf_memo.clear();
        // The leaves this edge's walk demands, in order, recorded whether
        // evaluated or served from the memo.
        let mut demands: Vec<(KeraRef, bool)> = Vec::new();
        let mut leaf = |k: &KeraRef, record: bool| -> Res<bool> {
            let key = Arc::as_ptr(k);
            let v = if let Some(&v) = leaf_memo.get(&key) {
                v
            } else {
                leaf_evals.set(leaf_evals.get() + 1);
                let step = *leaf_steps
                    .entry(key)
                    .or_insert_with(|| super::mentions_prime(k));
                let r = if step {
                    ev.eval_action(k, &envs.get(s), &envs.get(t))
                } else {
                    ev.eval_state(k, &envs.get(s))
                };
                let v = match r {
                    Ok(Value::Bool(b)) => b,
                    Ok(v) => return Err(format!("a leaf evaluated to {v}, not a Boolean").into()),
                    Err(er) => return Err(format!("a leaf could not be evaluated: {er}").into()),
                };
                leaf_memo.insert(key, v);
                v
            };
            if record {
                demands.push((Arc::clone(k), v));
            }
            Ok(v)
        };
        let row = if let Some(row) = trie.probe(&mut |k| leaf(k, false))? {
            row
        } else {
            // Fewer rows than edges, whose ids are `u32`s.
            let row = (rows.len() >> m) as u32;
            for next in 0..nb {
                let mut child = 0u32;
                for id in 0..m {
                    let mut scratch = vec![false; m];
                    walks.set(walks.get() + 1);
                    if local(
                        tp.operand(id),
                        tp,
                        &mut |k| leaf(k, true),
                        next,
                        &mut scratch,
                    )? {
                        child |= 1 << id;
                    }
                }
                let mut values = vec![false; m];
                walks.set(walks.get() + 1);
                let root = local(prop, tp, &mut |k| leaf(k, true), next, &mut values)?;
                // Each node's value here, by its own recurrence from its
                // operand's value (`child`) and its value at the successor
                // (`next`): `[]x` is `x /\ next`, `<>x` is `x \/ next`.
                // Not the root walk's `values`: that walk short-circuits,
                // and a node it did not reach – the `<>Q` of `P => <>Q`
                // where `P` is false – was left `false` whatever its value,
                // which forced the same wrong bit backwards along every path
                // through the position: a spurious violation where `Q` held
                // there, and a real one the product could not represent.
                let mut prev = 0u32;
                for id in 0..m {
                    let c = (child >> id) & 1 == 1;
                    let n = (next >> id) & 1 == 1;
                    let v = if tp.is_eventually(id) { c || n } else { c && n };
                    if v {
                        prev |= 1 << id;
                    }
                }
                rows.push(Step { root, prev, child });
            }
            // The demands behind the probed path are this node's to ask.
            trie.extend(&demands, row);
            row
        };
        row_of.push(row);
    }
    // The product edges, sorted by source position by counting them, the
    // edges' order kept within one: per position, how many; then where each
    // position's end; then each put before those put there already.
    let positions = graph.states.len() << m;
    let mut succ_at = vec![0usize; positions + 1];
    let row = |e: usize| &rows[(row_of[e] as usize) << m..][..nb as usize];
    for e in 0..row_of.len() {
        let s = graph.ends(e).0;
        for step in row(e) {
            succ_at[(s << m) + step.prev as usize] += 1;
        }
    }
    let mut end = 0;
    for at in &mut succ_at {
        end += *at;
        *at = end;
    }
    let mut succ = vec![(0u32, 0u32); end];
    for e in (0..row_of.len()).rev() {
        let (s, t) = graph.edges[e];
        for (next, step) in row(e).iter().enumerate().rev() {
            let at = &mut succ_at[((s as usize) << m) + step.prev as usize];
            *at -= 1;
            succ[*at] = (t, next as u32);
        }
    }
    let distinct = rows.chunks_exact(nb as usize).collect::<HashSet<_>>().len();
    let stats = ProductStats {
        edges: graph.edges.len() as u64,
        nodes: m as u64,
        rows: (row_of.len() * nb as usize) as u64,
        distinct: distinct as u64,
        leaf_evals: leaf_evals.get(),
        walks: walks.get(),
    };
    Ok(Product {
        m,
        rows,
        row_of,
        succ_at,
        succ,
        stats,
    })
}

/// The product positions reachable from an initial position at which the
/// property's root is false, each with the position it was reached from
/// (`None` for the initial ones): the prefixes of the lassoes.
fn reachable(graph: &Graph, prod: &Product) -> Reach {
    let nb = 1u32 << prod.m;
    let mut seen = Reach {
        m: prod.m,
        from: nixie_tla::Map::default(),
    };
    let mut queue: VecDeque<(u32, u32)> = VecDeque::new();
    for &s in &graph.initial {
        for e in graph.out(s) {
            for next in 0..nb {
                let step = prod.step(e, next);
                if !step.root && seen.reach((s, step.prev), None) {
                    queue.push_back((s as u32, step.prev));
                }
            }
        }
    }
    while let Some((s, bits)) = queue.pop_front() {
        let s = s as usize;
        for &(t, next) in prod.succ(s, bits) {
            if seen.reach((t as usize, next), Some((s, bits))) {
                queue.push_back((t, next));
            }
        }
    }
    seen
}

/// Product positions, each with the position it was reached from: a number
/// each, a position being one of `states × 2^m`.
struct Reach {
    m: usize,
    from: nixie_tla::Map<u64, u64>,
}

/// What an initial position was reached from.
const NOWHERE: u64 = u64::MAX;

impl Reach {
    fn number(&self, (s, bits): (usize, u32)) -> u64 {
        (s as u64) << self.m | u64::from(bits)
    }

    fn position(&self, p: u64) -> (usize, u32) {
        ((p >> self.m) as usize, (p & ((1 << self.m) - 1)) as u32)
    }

    /// `at`, reached from `from`: whether it is new.
    fn reach(&mut self, at: (usize, u32), from: Option<(usize, u32)>) -> bool {
        let from = from.map_or(NOWHERE, |p| self.number(p));
        match self.from.entry(self.number(at)) {
            std::collections::hash_map::Entry::Vacant(entry) => {
                entry.insert(from);
                true
            }
            std::collections::hash_map::Entry::Occupied(_) => false,
        }
    }

    fn contains(&self, at: (usize, u32)) -> bool {
        self.from.contains_key(&self.number(at))
    }

    /// What `at` was reached from, `None` within for an initial position;
    /// `None` where it was not reached.
    fn get(&self, at: (usize, u32)) -> Option<Option<(usize, u32)>> {
        let &from = self.from.get(&self.number(at))?;
        Some((from != NOWHERE).then(|| self.position(from)))
    }
}

/// The strongly connected components of the states allowed by `allowed`,
/// under the edges valid at the constant bits `bits`: iterative Tarjan.
fn components(graph: &Graph, prod: &Product, allowed: &[bool], bits: u32) -> Vec<Vec<usize>> {
    let n = graph.states.len();
    // The allowed states' valid edges as an array of offsets and one of
    // their targets: two allocations where a list per state was n of them,
    // and the graph is walked once per restriction and per mask.
    let mut offsets: Vec<usize> = Vec::with_capacity(n + 1);
    let mut targets: Vec<u32> = Vec::with_capacity(graph.edges.len());
    offsets.push(0);
    for s in 0..n {
        if allowed[s] {
            for e in graph.out(s) {
                let to = graph.ends(e).1;
                if allowed[to] && prod.step(e, bits).prev == bits {
                    targets.push(to as u32);
                }
            }
        }
        offsets.push(targets.len());
    }
    #[derive(Clone, Copy)]
    struct Frame {
        v: usize,
        child: usize,
    }
    let mut index = vec![u32::MAX; n];
    let mut low = vec![0u32; n];
    let mut on_stack = vec![false; n];
    let mut stack: Vec<usize> = Vec::new();
    let mut next_index = 0u32;
    let mut out: Vec<Vec<usize>> = Vec::new();
    for start in 0..n {
        if !allowed[start] || index[start] != u32::MAX {
            continue;
        }
        let mut call: Vec<Frame> = vec![Frame {
            v: start,
            child: offsets[start],
        }];
        index[start] = next_index;
        low[start] = next_index;
        next_index += 1;
        stack.push(start);
        on_stack[start] = true;
        while !call.is_empty() {
            let top = call.len() - 1;
            let v = call[top].v;
            if call[top].child < offsets[v + 1] {
                let w = targets[call[top].child] as usize;
                call[top].child += 1;
                if index[w] == u32::MAX {
                    index[w] = next_index;
                    low[w] = next_index;
                    next_index += 1;
                    stack.push(w);
                    on_stack[w] = true;
                    call.push(Frame {
                        v: w,
                        child: offsets[w],
                    });
                } else if on_stack[w] {
                    low[v] = low[v].min(index[w]);
                }
            } else {
                call.pop();
                if let Some(parent) = call.last() {
                    let pv = parent.v;
                    low[pv] = low[pv].min(low[v]);
                }
                if low[v] == index[v] {
                    let mut comp = Vec::new();
                    while let Some(w) = stack.pop() {
                        on_stack[w] = false;
                        comp.push(w);
                        if w == v {
                            break;
                        }
                    }
                    comp.sort_unstable();
                    out.push(comp);
                }
            }
        }
    }
    out
}

/// The strongly connected components of `states` – sorted, distinct – under
/// the edges valid at `bits` that lead into `states`: the same walk as
/// [`components`], over local indices, so that the work is the states' and
/// their edges'. A component pruned and split is far smaller than the graph
/// it came from, and the splitting is repeated.
fn components_of(
    graph: &Graph,
    prod: &Product,
    states: &[usize],
    bits: u32,
    scratch: &mut Scratch,
) -> Vec<Vec<usize>> {
    scratch.mark(states);
    let k = states.len();
    let mut offsets: Vec<usize> = Vec::with_capacity(k + 1);
    let mut targets: Vec<u32> = Vec::new();
    offsets.push(0);
    for &s in states {
        for e in graph.out(s) {
            if let Some(at) = scratch
                .position(graph.ends(e).1)
                .filter(|_| prod.step(e, bits).prev == bits)
            {
                targets.push(at);
            }
        }
        offsets.push(targets.len());
    }
    #[derive(Clone, Copy)]
    struct Frame {
        v: usize,
        child: usize,
    }
    let mut index = vec![u32::MAX; k];
    let mut low = vec![0u32; k];
    let mut on_stack = vec![false; k];
    let mut stack: Vec<usize> = Vec::new();
    let mut next_index = 0u32;
    let mut out: Vec<Vec<usize>> = Vec::new();
    for start in 0..k {
        if index[start] != u32::MAX {
            continue;
        }
        let mut call: Vec<Frame> = vec![Frame {
            v: start,
            child: offsets[start],
        }];
        index[start] = next_index;
        low[start] = next_index;
        next_index += 1;
        stack.push(start);
        on_stack[start] = true;
        while !call.is_empty() {
            let top = call.len() - 1;
            let v = call[top].v;
            if call[top].child < offsets[v + 1] {
                let w = targets[call[top].child] as usize;
                call[top].child += 1;
                if index[w] == u32::MAX {
                    index[w] = next_index;
                    low[w] = next_index;
                    next_index += 1;
                    stack.push(w);
                    on_stack[w] = true;
                    call.push(Frame {
                        v: w,
                        child: offsets[w],
                    });
                } else if on_stack[w] {
                    low[v] = low[v].min(index[w]);
                }
            } else {
                call.pop();
                if let Some(parent) = call.last() {
                    let pv = parent.v;
                    low[pv] = low[pv].min(low[v]);
                }
                if low[v] == index[v] {
                    let mut comp: Vec<usize> = Vec::new();
                    while let Some(w) = stack.pop() {
                        on_stack[w] = false;
                        comp.push(states[w]);
                        if w == v {
                            break;
                        }
                    }
                    comp.sort_unstable();
                    out.push(comp);
                }
            }
        }
    }
    out
}

/// A position the walk must visit.
#[derive(Clone, Copy)]
enum Visit {
    Node(usize),
    Edge(usize),
}

/// What the lasso search did, for the measurement behind issue #112 (the
/// strong-fairness restrictions it did not have to enumerate); read back
/// from the prover as [`super::Bmc::search_stats`].
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct SearchStats {
    /// Strongly-connected-component computations.
    pub scc_runs: u64,
    /// States the pruning removed from candidate components.
    pub vertices_removed: u64,
    /// Restrictions (temporal assignment × fairness mask) the restriction
    /// search examined.
    pub masks_tried: u64,
    /// Restrictions it would have examined without the pruning's verdict.
    pub masks_skipped: u64,
}

/// The component's edges, valid at `bits`, both ends inside.
/// Membership and local index by a stamp: a cell per state of the graph,
/// set for one component at a time. Neither is cleared per component: the
/// components are many, and most of them small beside the graph.
struct Scratch {
    stamp: Vec<u32>,
    index: Vec<u32>,
    now: u32,
}

impl Scratch {
    fn new(n: usize) -> Self {
        Self {
            stamp: vec![0; n],
            index: vec![0; n],
            now: 0,
        }
    }

    /// `comp`'s states are the members, each at its position in it.
    fn mark(&mut self, comp: &[usize]) {
        self.now += 1;
        for (at, &s) in comp.iter().enumerate() {
            self.stamp[s] = self.now;
            self.index[s] = at as u32;
        }
    }

    /// The position of `s` in the marked component, if it is one.
    fn position(&self, s: usize) -> Option<u32> {
        (self.stamp[s] == self.now).then_some(self.index[s])
    }
}

fn inside_edges(
    graph: &Graph,
    prod: &Product,
    comp: &[usize],
    bits: u32,
    scratch: &mut Scratch,
) -> Vec<usize> {
    scratch.mark(comp);
    comp.iter()
        .flat_map(|&s| graph.out(s))
        .filter(|&e| scratch.position(graph.ends(e).1).is_some() && prod.step(e, bits).prev == bits)
        .collect()
}

/// The components that could carry a strong-fair cycle at `bits` (issue
/// #112): from every maximal component, a strong-fairness instance assumed
/// in it that has no taken edge inside it must never be enabled on the
/// cycle, so its enabling states go; what remains is split into components
/// again, and so on until every instance left has a taken edge inside or
/// no enabling state there.  A component of the fixpoint has a fair closed
/// walk through every witness – strong connectivity gives the paths – and
/// a cycle exists in some restriction iff one survives here.
fn fair_components(
    graph: &Graph,
    prod: &Product,
    facts: &[Facts],
    strong: &[usize],
    bits: u32,
    stats: &mut SearchStats,
) -> Vec<Vec<usize>> {
    let n = graph.states.len();
    stats.scc_runs += 1;
    let mut scratch = Scratch::new(n);
    let mut work: Vec<Vec<usize>> = components(graph, prod, &vec![true; n], bits);
    let mut out = Vec::new();
    while let Some(comp) = work.pop() {
        let inside = inside_edges(graph, prod, &comp, bits, &mut scratch);
        if inside.is_empty() {
            continue;
        }
        // The instances assumed anywhere in the component: the guards are
        // constant-level in a legal specification (a fairness quantifier's
        // domain is), so one state decides whether the instance is assumed.
        // The marks are the component's own, by position: a mark per state
        // of the graph, and a split of what remains over the whole graph,
        // made every round the graph's size – and the rounds are the
        // component's states, one removal at a time.
        let mut remove = vec![false; comp.len()];
        for &i in strong {
            let f = &facts[i];
            if comp.iter().any(|&s| f.assumed[s]) && !inside.iter().any(|&e| f.taken[e]) {
                for (at, &s) in comp.iter().enumerate() {
                    if f.assumed[s] && f.enabled[s] {
                        remove[at] = true;
                    }
                }
            }
        }
        let removed = remove.iter().filter(|&&r| r).count();
        stats.vertices_removed += removed as u64;
        if removed == 0 {
            out.push(comp);
            continue;
        }
        // Sorted, as the component is.
        let rest: Vec<usize> = comp
            .iter()
            .zip(&remove)
            .filter(|(_, r)| !**r)
            .map(|(&s, _)| s)
            .collect();
        stats.scc_runs += 1;
        work.extend(components_of(graph, prod, &rest, bits, &mut scratch));
    }
    out
}

/// The entry the cycle starts at: the component's state reachable from a
/// violating initial position at `bits`, with the shortest prefix; `None`
/// when none is.
fn entry(
    comp: &[usize],
    reach: &Reach,
    prefix_len: &dyn Fn((usize, u32)) -> usize,
    bits: u32,
) -> Option<usize> {
    comp.iter()
        .copied()
        .filter(|&s| reach.contains((s, bits)))
        .min_by_key(|&s| (prefix_len((s, bits)), s))
}

/// The canonical fixpoint's visit obligations under a guess: a `[]`
/// guessed false has its operand false somewhere on the cycle, a `<>`
/// guessed true has it true somewhere – their witness edges in `inside`,
/// or `false` when the component has none.
fn obligations_met(
    tp: &Temporals,
    prod: &Product,
    inside: &[usize],
    bits: u32,
    need: &mut Vec<Visit>,
) -> bool {
    let mut ok = true;
    for id in 0..tp.at.len() {
        let guessed = (bits >> id) & 1 == 1;
        let wanted = match (tp.is_eventually(id), guessed) {
            (false, false) => false,
            (true, true) => true,
            _ => continue,
        };
        match inside
            .iter()
            .copied()
            .find(|e| ((prod.step(*e, bits).child >> id) & 1 == 1) == wanted)
        {
            Some(e) => need.push(Visit::Edge(e)),
            None => ok = false,
        }
    }
    ok
}

/// The weak-fairness visits the cycle owes: an instance assumed at `w`
/// with a taken edge inside is visited there, or else at a state that does
/// not enable it; neither, and the component carries no fair cycle.  The
/// guards are constant-level in a legal specification (a fairness
/// quantifier's domain is), so one state of the cycle decides whether the
/// instance is assumed.
fn weak_fairness_met(
    facts: &[Facts],
    comp: &[usize],
    inside: &[usize],
    w: usize,
    need: &mut Vec<Visit>,
) -> bool {
    for f in facts.iter().filter(|f| f.kind == Kind::Weak) {
        if !f.assumed[w] {
            continue;
        }
        match inside.iter().copied().find(|&e| f.taken[e]) {
            Some(e) => need.push(Visit::Edge(e)),
            None => match comp.iter().copied().find(|&s| !f.enabled[s]) {
                Some(s) => need.push(Visit::Node(s)),
                None => return false,
            },
        }
    }
    true
}

/// The search proper: some fair lasso violating the property, or `None`.
///
/// Two searches over the same product.  A component pruned to strong
/// fairness (`fair_components`) is a necessary shape for any restriction's
/// component – a restriction's component survives the pruning, and the
/// obligations, the weak fairness and reachability only get harder to meet
/// on a subset – so a temporal assignment with no pruned component meeting
/// them carries no lasso, and the restriction search skips it; otherwise
/// the restriction search runs as before and picks the lasso reported –
/// the shortest, deterministic – so the pruning changes no witness.  Past
/// sixteen strong instances the restriction search is not run: the pruned
/// components are the candidates, and the lasso is one fair witness, not
/// the shortest.
pub(crate) fn search(
    graph: &Graph,
    facts: &[Facts],
    prop: &Temporal,
    consts: &Constants,
    stats: &mut Option<ProductStats>,
    search_stats: &mut Option<SearchStats>,
    memory: Option<&crate::explicit::memory::Memory>,
) -> Res<Option<Walk>> {
    let tp = Temporals::new(prop)?;
    let prod = product(graph, prop, &tp, consts)?;
    *stats = Some(prod.stats);
    // The memory limit (`nixie_tla_check::explicit`'s `--max-memory`) is
    // read where this search holds the most: the product beside the graph,
    // and the reachability tree beside both.
    within_memory(memory, "after the product graph is built")?;
    let reach = reachable(graph, &prod);
    within_memory(memory, "after the graph's reachability is built")?;
    let nb = 1u32 << prod.m;
    let n = graph.states.len();
    // The strong-fairness instances assumed anywhere: on a cycle, each
    // either has a taken step or the cycle avoids every state enabling it.
    let strong: Vec<usize> = facts
        .iter()
        .enumerate()
        .filter(|(_, f)| f.kind == Kind::Strong && f.assumed.any())
        .map(|(i, _)| i)
        .collect();
    let mut counted = SearchStats::default();
    let walked = if strong.len() > 16 {
        pruned_search(graph, facts, &strong, &prod, &tp, &reach, nb, &mut counted)?
    } else {
        // The pruning's verdict per assignment, first. An assignment no
        // initial position can reach is entered from nowhere: no lasso is
        // at it, and its pruning is not run.
        let entered = entered(&reach, nb);
        let mut viable = vec![false; nb as usize];
        let mut scratch = Scratch::new(graph.states.len());
        for bits in 0..nb {
            if !entered[bits as usize] {
                continue;
            }
            viable[bits as usize] =
                fair_components(graph, &prod, facts, &strong, bits, &mut counted)
                    .iter()
                    .any(|comp| {
                        let inside = inside_edges(graph, &prod, comp, bits, &mut scratch);
                        let Some(w) = entry(comp, &reach, &|_| 0, bits) else {
                            return false;
                        };
                        let mut need = Vec::new();
                        obligations_met(&tp, &prod, &inside, bits, &mut need)
                            && weak_fairness_met(facts, comp, &inside, w, &mut need)
                    });
        }
        counted.masks_skipped =
            (0..nb as usize).filter(|&b| !viable[b]).count() as u64 * (1u64 << strong.len());
        restriction_search(
            graph,
            facts,
            &strong,
            &prod,
            &tp,
            &reach,
            nb,
            n,
            &viable,
            &mut counted,
        )?
    };
    *search_stats = Some(counted);
    Ok(walked)
}

/// The memory limit, read at a phase of the search over the graph: past
/// it, the caller's `Unknown` with what is held.
fn within_memory(memory: Option<&crate::explicit::memory::Memory>, when: &str) -> Res<()> {
    match memory {
        Some(m) if m.over(0) => Err(Stop::Unknown(m.reason(0, when))),
        _ => Ok(()),
    }
}

/// How far an initial violating position is from `key` along the
/// reachability tree, memoised: a component's entry is picked by it for
/// every assignment and every mask, and a walk of the chain per state was
/// the component's size times the graph's depth, again and again.
fn prefix_len_of(reach: &Reach) -> impl Fn((usize, u32)) -> usize + use<'_> {
    let memo: std::cell::RefCell<nixie_tla::Map<(usize, u32), usize>> = Default::default();
    move |key| {
        if let Some(&len) = memo.borrow().get(&key) {
            return len;
        }
        // Up the chain to a position whose length is known, or the root;
        // then down it, one more each.
        let mut path = vec![key];
        let mut at = key;
        let mut known: Option<usize> = None;
        while let Some(Some(parent)) = reach.get(at) {
            if let Some(&len) = memo.borrow().get(&parent) {
                // `at` is the parent's child: one further than the parent.
                known = Some(len + 1);
                break;
            }
            path.push(parent);
            at = parent;
        }
        let mut len = known.unwrap_or(0);
        for position in path.into_iter().rev() {
            memo.borrow_mut().insert(position, len);
            len += 1;
        }
        len - 1
    }
}

/// The temporal assignments a position is reachable at: a lasso is entered
/// at one of them, and no other carries one.
fn entered(reach: &Reach, nb: u32) -> Vec<bool> {
    let mut entered = vec![false; nb as usize];
    for &p in reach.from.keys() {
        entered[reach.position(p).1 as usize] = true;
    }
    entered
}

/// The pruning alone, for a specification with more strong-fairness
/// instances than the restriction search enumerates: every pruned
/// component meeting the obligations, its strong instances with a taken
/// edge inside visited there; the shortest such lasso.
fn pruned_search(
    graph: &Graph,
    facts: &[Facts],
    strong: &[usize],
    prod: &Product,
    tp: &Temporals,
    reach: &Reach,
    nb: u32,
    stats: &mut SearchStats,
) -> Res<Option<Walk>> {
    let prefix_len = prefix_len_of(reach);
    let entered = entered(reach, nb);
    let mut scratch = Scratch::new(graph.states.len());
    let mut best: Option<(usize, usize, Walk)> = None;
    for bits in 0..nb {
        if !entered[bits as usize] {
            continue;
        }
        for comp in fair_components(graph, prod, facts, strong, bits, stats) {
            let inside = inside_edges(graph, prod, &comp, bits, &mut scratch);
            let Some(w) = entry(&comp, reach, &prefix_len, bits) else {
                continue;
            };
            let mut need = Vec::new();
            if !obligations_met(tp, prod, &inside, bits, &mut need)
                || !weak_fairness_met(facts, &comp, &inside, w, &mut need)
            {
                continue;
            }
            for &i in strong {
                let f = &facts[i];
                if f.assumed[w] {
                    if let Some(e) = inside.iter().copied().find(|&e| f.taken[e]) {
                        need.push(Visit::Edge(e));
                    }
                }
            }
            let walk = assemble(graph, reach, &inside, w, bits, &need)?;
            let key = (walk.cycle_at, walk.positions.len() - walk.cycle_at);
            if best.as_ref().is_none_or(|(p, c, _)| key < (*p, *c)) {
                best = Some((key.0, key.1, walk));
            }
        }
    }
    Ok(best.map(|(_, _, walk)| walk))
}

/// The restriction search: for every temporal assignment that may carry a
/// lasso (`viable`), every subset of the strong-fairness instances, the
/// components of the states enabling none of the subset, and the shortest
/// fair lasso through one that meets every obligation.  Deterministic
/// throughout: the lasso reported is the one nearest the initial states.
fn restriction_search(
    graph: &Graph,
    facts: &[Facts],
    strong: &[usize],
    prod: &Product,
    tp: &Temporals,
    reach: &Reach,
    nb: u32,
    n: usize,
    viable: &[bool],
    stats: &mut SearchStats,
) -> Res<Option<Walk>> {
    let prefix_len = prefix_len_of(reach);
    let mut scratch = Scratch::new(n);
    let mut best: Option<(usize, usize, Walk)> = None;
    for bits in 0..nb {
        if !viable[bits as usize] {
            continue;
        }
        // The canonical fixpoint's visit obligations under this guess.
        let obligations: Vec<(usize, bool)> = (0..tp.at.len())
            .filter_map(|id| {
                let guessed = (bits >> id) & 1 == 1;
                match (tp.is_eventually(id), guessed) {
                    (false, false) => Some((id, false)),
                    (true, true) => Some((id, true)),
                    _ => None,
                }
            })
            .collect();
        for mask in 0..(1usize << strong.len()) {
            stats.masks_tried += 1;
            let restricted: Vec<usize> = strong
                .iter()
                .enumerate()
                .filter(|(k, _)| mask >> k & 1 == 1)
                .map(|(_, &i)| i)
                .collect();
            let allowed: Vec<bool> = (0..n)
                .map(|s| {
                    !restricted
                        .iter()
                        .any(|&i| facts[i].assumed[s] && facts[i].enabled[s])
                })
                .collect();
            stats.scc_runs += 1;
            for comp in components(graph, prod, &allowed, bits) {
                // The component's edges, valid at `bits`, both ends inside.
                let inside = inside_edges(graph, prod, &comp, bits, &mut scratch);
                // A single state is a cycle only by a self-loop.
                if inside.is_empty() {
                    continue;
                }
                // Reachable from a violating initial position: the entry
                // with the shortest prefix.
                let Some(w) = entry(&comp, reach, &prefix_len, bits) else {
                    continue;
                };
                let mut need: Vec<Visit> = Vec::new();
                let mut ok = true;
                for &(id, wanted) in &obligations {
                    let found = inside
                        .iter()
                        .copied()
                        .find(|e| ((prod.step(*e, bits).child >> id) & 1 == 1) == wanted);
                    match found {
                        Some(e) => need.push(Visit::Edge(e)),
                        None => ok = false,
                    }
                }
                for (i, f) in facts.iter().enumerate() {
                    if !ok {
                        break;
                    }
                    // The guards are constant-level in a legal specification
                    // (a fairness quantifier's domain is), so one state of
                    // the cycle decides whether the instance is assumed.
                    if !f.assumed[w] {
                        continue;
                    }
                    let taken_inside = inside.iter().copied().find(|&e| f.taken[e]);
                    match (f.kind, restricted.contains(&i)) {
                        (Kind::Strong, true) => {}
                        _ => match taken_inside {
                            Some(e) => need.push(Visit::Edge(e)),
                            None => match f.kind {
                                Kind::Weak => match comp.iter().copied().find(|&s| !f.enabled[s]) {
                                    Some(s) => need.push(Visit::Node(s)),
                                    None => ok = false,
                                },
                                Kind::Strong => ok = false,
                            },
                        },
                    }
                }
                if !ok {
                    continue;
                }
                let walk = assemble(graph, reach, &inside, w, bits, &need)?;
                let key = (walk.cycle_at, walk.positions.len() - walk.cycle_at);
                if best.as_ref().is_none_or(|(p, c, _)| key < (*p, *c)) {
                    best = Some((key.0, key.1, walk));
                }
            }
        }
    }
    Ok(best.map(|(_, _, walk)| walk))
}

impl Bmc {
    /// The cross-check behind issue #112: with the pruning's verdict set
    /// aside, the restriction search over every assignment, and the lasso
    /// it reports compared with the one found – `Unknown` names a
    /// disagreement, so a harness sees it and a proof never rests on it.
    fn cross_check(
        graph: &Graph,
        facts: &[Facts],
        prop: &Temporal,
        consts: &Constants,
        found: &Option<Walk>,
    ) -> Res<()> {
        let tp = Temporals::new(prop)?;
        let prod = product(graph, prop, &tp, consts)?;
        let reach = reachable(graph, &prod);
        let nb = 1u32 << prod.m;
        let n = graph.states.len();
        let strong: Vec<usize> = facts
            .iter()
            .enumerate()
            .filter(|(_, f)| f.kind == Kind::Strong && f.assumed.any())
            .map(|(i, _)| i)
            .collect();
        if strong.len() > 16 {
            return Ok(());
        }
        let viable = vec![true; nb as usize];
        let mut stats = SearchStats::default();
        let reference = restriction_search(
            graph, facts, &strong, &prod, &tp, &reach, nb, n, &viable, &mut stats,
        )?;
        let same = match (found, &reference) {
            (None, None) => true,
            (Some(a), Some(b)) => {
                a.positions == b.positions && a.steps == b.steps && a.cycle_at == b.cycle_at
            }
            _ => false,
        };
        if !same {
            return Err(Stop::Unknown(
                "the lasso search disagrees with the restriction search it prunes".to_string(),
            ));
        }
        Ok(())
    }
}

/// Put the walk together: the prefix from a violating initial position to
/// `w` (through `reach`'s parents), then a closed walk from `w` through
/// every position to visit and back. Each step is recorded as the edge
/// taken, for the witnesses the evaluator reads.
fn assemble(
    graph: &Graph,
    reach: &Reach,
    inside: &[usize],
    w: usize,
    bits: u32,
    need: &[Visit],
) -> Res<Walk> {
    let edge_id = |from: usize, to: usize| -> Res<usize> {
        graph
            .out(from)
            .find(|&e| graph.ends(e).1 == to)
            .ok_or_else(|| {
                Stop::Unknown("two consecutive positions are not joined by an edge".to_string())
            })
    };
    // The prefix: the states from the initial position to `w`.
    let mut prefix: Vec<usize> = Vec::new();
    let mut cur = (w, bits);
    loop {
        prefix.push(cur.0);
        match reach.get(cur) {
            Some(Some(p)) => cur = p,
            Some(None) => break,
            None => return Err("a cycle position is not reachable".into()),
        }
    }
    prefix.reverse();
    let mut positions = prefix.clone();
    let mut steps: Vec<usize> = Vec::new();
    for pair in prefix.windows(2) {
        steps.push(edge_id(pair[0], pair[1])?);
    }
    // Paths inside the component, as the edges taken.
    let path = |from: usize, to: usize| -> Res<Vec<(usize, usize)>> {
        if from == to {
            return Ok(Vec::new());
        }
        let mut parent: HashMap<usize, usize> = HashMap::new();
        let mut queue: VecDeque<usize> = VecDeque::from([from]);
        'bfs: while let Some(v) = queue.pop_front() {
            for &e in inside {
                let (s, u) = graph.ends(e);
                if s != v || u == from || parent.contains_key(&u) {
                    continue;
                }
                parent.insert(u, v);
                if u == to {
                    break 'bfs;
                }
                queue.push_back(u);
            }
        }
        if !parent.contains_key(&to) {
            return Err("the component is not strongly connected".into());
        }
        let mut out = Vec::new();
        let mut c = to;
        while c != from {
            let p = parent[&c];
            out.push((c, edge_id(p, c)?));
            c = p;
        }
        out.reverse();
        Ok(out)
    };
    // The cycle: from `w` through each witness, back to `w`. `cycle` holds
    // the states after `w`, `cycle_steps` the edge into each of them.
    let mut at = w;
    let mut cycle: Vec<usize> = Vec::new();
    let mut cycle_steps: Vec<usize> = Vec::new();
    for visit in need {
        let target = match *visit {
            Visit::Node(s) => s,
            Visit::Edge(e) => graph.ends(e).0,
        };
        for (u, e) in path(at, target)? {
            cycle.push(u);
            cycle_steps.push(e);
        }
        if let Visit::Edge(e) = *visit {
            cycle.push(graph.ends(e).1);
            cycle_steps.push(e);
        }
        at = *cycle.last().unwrap_or(&w);
    }
    for (u, e) in path(at, w)? {
        cycle.push(u);
        cycle_steps.push(e);
    }
    // The closing step: the last position back to `w`. A cycle that never
    // left `w` is its self-loop, and `w` is already the last position.
    if cycle.is_empty() {
        let e = inside
            .iter()
            .copied()
            .find(|&e| graph.ends(e) == (w, w))
            .ok_or_else(|| {
                Stop::Unknown("a cycle with one position needs a self-loop".to_string())
            })?;
        steps.push(e);
    } else {
        let n = cycle.len() - 1;
        positions.extend(cycle[..n].iter().copied());
        steps.extend(cycle_steps[..n].iter().copied());
        let last = positions.last().copied().ok_or("an empty cycle")?;
        steps.push(edge_id(last, w)?);
    }
    let cycle_at = prefix.len().saturating_sub(1);
    if positions.len() <= cycle_at || steps.len() != positions.len() {
        return Err("an empty cycle".into());
    }
    Ok(Walk {
        positions,
        steps,
        cycle_at,
    })
}

/// The trace of a walk: each state with the constants, the witnesses of
/// the step taken out of it (and, in the first state, of `Init`), and
/// `__InLoop` set from the cycle's start – as the bounded lasso's traces
/// carry it.
pub(crate) fn explicit_trace(graph: &Graph, walk: &Walk, consts: &Constants) -> Trace {
    let mut states = Vec::with_capacity(walk.positions.len());
    for (i, &s) in walk.positions.iter().enumerate() {
        let mut st = graph.states.env(consts, s);
        if i == 0
            && let Some(w) = graph.init_witness.get(&s)
        {
            st.extend(w.iter().map(|(k, v)| (nixie_tla::Name::from(k), v.clone())));
        }
        if let Some(&e) = walk.steps.get(i)
            && let Some(w) = graph.edge_witness.get(&e)
        {
            st.extend(w.iter().map(|(k, v)| (nixie_tla::Name::from(k), v.clone())));
        }
        st.insert(
            nixie_tla::Name::from(crate::temporal::IN_LOOP),
            Value::Bool(i >= walk.cycle_at),
        );
        states.push(st);
    }
    Trace { states }
}
