//! Explicit-state model checking: TLC's method, on this crate's front end.
//!
//! # Why a second engine
//!
//! The bounded checker answers "no counterexample of `k` steps or fewer",
//! and is a proof only when `k` reaches the diameter. The models TLC is
//! written for are small and deep: a few thousand states, 15–25 steps to
//! the farthest. TLC walks them in a second; an SMT query unrolled to depth
//! 25 often does not come back at all, and one built through a recursive
//! operator or a set with no literal bound has no encoding. Breadth-first
//! search over concrete states is the established method for exactly this
//! class (Holzmann's SPIN, Yu–Manolios–Lamport's TLC): no unrolling, no
//! encoding, the diameter found rather than guessed.
//!
//! # What it checks, and what a verdict means
//!
//! Every state reachable from `Init` by `Next` is enumerated – the
//! successors exactly as TLC computes them (see `successors.rs`) – and each is
//! checked against the invariants, each step against the action
//! invariants, and a state with no successor is a deadlock when deadlocks
//! are checked. A temporal property is read as TLC reads it
//! (`SpecProcessor.processConfigProps`): its safety conjuncts – `[]P` an
//! implied invariant, `[][A]_v` an implied action – are checked on every
//! state and step as the search goes, a failure reported as the path to it
//! whatever fairness the specification states ([`Verdict::Safety`]); the
//! rest is decided on the full state graph by the unbounded search of
//! `--prove` (issue #48): a fair lasso that violates it, verified on its
//! own before it is reported, or a proof that none exists. The fairness a
//! lasso is held to is the specification's own and, for a property that
//! assumes fairness in its antecedent (`Delivers => …`), that too
//! (`Spec::property_fairness`).
//!
//! `NoError` is therefore a **proof** for the configuration, as TLC's is:
//! the reachable states were exhausted. What it rests on is the evaluator
//! ([`nixie_tla::Evaluator`]) and this enumeration – not the solver. A
//! budget's end is `Unknown`, never a verdict, and an action that does not
//! determine its successor is refused by name, as TLC refuses it.
//!
//! # Reduction
//!
//! Under [`Options::reduce`], a state is expanded through an **ample set**
//! when one qualifies: the enabled actions of one process, or one of them,
//! each invisible to the checked predicates – writing no variable they
//! read – and independent of every other enabled action. Otherwise the
//! state is expanded whole. Every ample set inside the enabled actions, its
//! actions invisible and independent of the rest, and **every cycle of the
//! reduced graph holding a state expanded whole**: together these preserve
//! every invariant violation and every deadlock of the full graph. A
//! breadth-first search cannot see its cycles while it runs, so it runs on
//! the first conditions alone and the finished graph is read: the states
//! that close a cycle are forced whole and the search is replayed, until
//! the cycle condition holds. A counterexample is a shortest path of the
//! reduced graph. An action invariant, a `[][A]_v` conjunct or a property
//! the graph decides turns the reduction off for the run. An invariant that
//! reads what every action writes leaves nothing to reduce by, and the run
//! says so. [`Options::audit`] checks what each reduction rests on, by
//! brute force, on every state it reduces.
//!
//! # The state graph
//!
//! [`Options::dump`] writes the graph as TLC's `-dump dot,actionlabels`
//! does, every step under the name of the action that took it, as TLC names
//! it (`names`): the name a machine is held to a model through.
//! A reader in the same process takes the graph with no file and no text, as a
//! [`graph::GraphSink`] ([`check_with_graph`], and [`graph::state_graph`] from
//! the two files of a model).
//!
//! # The threads
//!
//! With `--workers=N` a layer of the search is expanded by N threads and
//! merged as the one-threaded search would have found it (`search`): the
//! states, the counters and the trace reported are the same on every N.
//! Each thread lowers the specification for itself, which is why [`Spec`]
//! keeps what it was lowered from, and why a `Value` is shared through
//! `Arc` and a name is interned in the process rather than in a thread: a
//! successor's values cross a thread on their way to the table that keeps
//! them. The fairness facts the graph's search reads are read by the threads
//! as they go, in place of a pass of one thread over the finished graph.
//!
//! # The memory, and the disk
//!
//! The states are kept exact, so a search holds every one it found until it
//! ends. [`Options::max_memory`] is the most the process may hold for it
//! (`memory`): checked between layers and within one, after the preparation
//! and in the search over the graph, and past it the search is `Unknown`
//! with its count and the reason – never a verdict. With [`Options::disk`]
//! the states found earliest move to the disk instead (`disk`): the rows
//! in a file by number, the seen-state set in sorted runs, which a layer's
//! candidates are merged against once at its end. What the search finds,
//! counts and prints is what it finds in memory, on every number of threads.
//!
//! # What it does not do (yet)
//!
//! The reduction's search is one thread, and the temporal properties are
//! decided on the graph by one thread. The values are `nixie_tla::Value`s –
//! trees, cloned freely. The disk holds a search of invariants, action
//! invariants and the safety conjuncts of the properties: the graph a
//! temporal property is decided on needs every state at random, as the
//! reduction and the dump do, and a run with one of those does not take it.
//! A layer's own work – its candidates, their offers – stays in memory. `CHOOSE` is TLC's
//! own: the least satisfying member in the order of [`nixie_tla::Value`],
//! which is TLC's `Value.compareTo`, as TLC 2.19 normalizes a set before it
//! enumerates it.

pub(crate) mod actions;
pub(crate) mod disk;
pub use memory::describe_bytes;
pub mod graph;
pub(crate) mod memory;
pub(crate) mod names;
mod reads;
pub(crate) mod search;
mod steps;
pub(crate) mod successors;
mod values;

use crate::bmc::prove::{Collapsed, Constants, Envs, Facts, Graph, Out, States, Stop};
use crate::bmc::{InvariantKind, SetupError, SpecRoles};
use crate::compact::{self, Bits, Echo, Idents, Lists, Projections, Rows, StateIndex, Values};
use crate::fairness::Instance;
use crate::trace::{State, Trace};
use actions::{Action, Actions};
use disk::Disk;
use memory::Memory;
pub use names::ActionCoverage;
use names::{Dot, StepId};
use nixie_tla::kera::Name;
use nixie_tla::memo::Ident;
use nixie_tla::{Evaluator, Kera, KeraRef, Lowerer, Temporal, Value};
use nixie_tla_syntax::ast::{Expr, ExprKind, Junct};
use nixie_tla_syntax::{FairnessClause, LoadedSpec, Module, TlcConfig, UnitKind};
use std::cell::RefCell;
use std::sync::RwLock;
pub use values::proved_by_values;

type HashMap<K, V> = nixie_tla::Map<K, V>;
type HashSet<T> = nixie_tla::Set<T>;
use std::sync::Arc;
use std::sync::atomic::{AtomicU32, Ordering};
use successors::Assignment;
use successors::{Gen, Mode};

/// A specification lowered for the explicit-state engine.
///
/// The threads of the search (`search`) read one: its terms are as they
/// were lowered, and what their memo nodes were evaluated to is in tables
/// beside them ([`nixie_tla::memo::SharedMemo`]). See `Spec::for_thread`.
pub struct Spec {
    /// The state variables, sorted: the order a state's values are kept in.
    vars: Vec<Name>,
    /// For each state invariant, the positions in `vars` of the variables
    /// it reads: the projection of a state its truth depends on, by which
    /// its evaluations are kept. `None` for an invariant the analysis
    /// cannot read in full.
    invariant_reads: Vec<Option<Vec<usize>>>,
    /// What each property's step conjunct reads of a step's two states, by
    /// the variables' positions in a row: the conjuncts of each property
    /// in order, at [`Self::property_step_slots`]. `None` when not known in
    /// full, or everything: nothing to keep a verdict by.
    step_reads: Vec<Option<Arc<[usize]>>>,
    /// Per property: where its step conjuncts start in [`Self::step_reads`].
    property_step_slots: Vec<usize>,
    /// Per step conjunct: its property's name, for a message.
    step_names: Vec<String>,
    var_set: Arc<HashSet<Name>>,
    init: KeraRef,
    next: KeraRef,
    invariants: Vec<(String, KeraRef)>,
    action_invariants: Vec<(String, KeraRef)>,
    properties: Vec<(String, Temporal)>,
    /// Per property: its safety conjuncts – `[]P` and `[][A]_v` – checked
    /// on every state and step as the search goes, as TLC checks them; and
    /// what is left of it for the graph, if anything.
    split: Vec<Split>,
    fairness: Vec<Instance>,
    /// Per property, its conjuncts at the top level, and the fairness each
    /// assumes in its antecedent (`H => Q` with `H` holding fairness
    /// conditions): assumed of the lasso search for that conjunct, beside
    /// the specification's own. Empty for a conjunct that assumes none, as
    /// every conjunct of most properties does.
    property_fairness: Vec<Vec<(Temporal, Vec<Instance>)>>,
    state_constraints: Vec<KeraRef>,
    action_constraints: Vec<KeraRef>,
    recursive: Arc<nixie_tla::Map<String, nixie_tla::kera::RecDef>>,
    /// TLC's split of `next` into named actions, by node: what names a step
    /// ([`crate::explicit::names`]).
    actions: Arc<names::Actions>,
    /// The actions of `Next` as written, before a constant folds one away.
    declared: Arc<[names::Step]>,
    /// Which nodes of the terms the search evaluates mention `'`.
    primes: Arc<successors::Primes>,
    /// What of the configuration was read and not acted on, said out loud.
    pub notes: Vec<String>,
}

/// A temporal property taken apart for the search: TLC's reading of a
/// property, which checks its safety part as an invariant and an "implied
/// action" on every transition, and only the rest on the graph.
#[derive(Debug, Clone)]
struct Split {
    /// The property, as a message names it.
    name: String,
    /// The `P` of each `[]P` conjunct: read in every state.
    states: Vec<KeraRef>,
    /// The `[A]_v` of each `[][A]_v` conjunct: read on every step.
    steps: Vec<KeraRef>,
    /// The other conjuncts, for the graph search.
    rest: Option<Temporal>,
}

/// A temporal formula with its state formulas' ground subterms folded.
fn fold_temporal(t: &Temporal, f: &mut dyn FnMut(&KeraRef) -> KeraRef) -> Temporal {
    nixie_core::stack_guard!(t.clone());
    let b = |x: &Temporal, f: &mut dyn FnMut(&KeraRef) -> KeraRef| Box::new(fold_temporal(x, f));
    match t {
        Temporal::Node(k) => Temporal::Node(f(k)),
        Temporal::Always(x) => Temporal::Always(b(x, f)),
        Temporal::Eventually(x) => Temporal::Eventually(b(x, f)),
        Temporal::Not(x) => Temporal::Not(b(x, f)),
        Temporal::And(x, y) => Temporal::And(b(x, f), b(y, f)),
        Temporal::Or(x, y) => Temporal::Or(b(x, f), b(y, f)),
        Temporal::Implies(x, y) => Temporal::Implies(b(x, f), b(y, f)),
        Temporal::Equiv(x, y) => Temporal::Equiv(b(x, f), b(y, f)),
        Temporal::Ite(c, x, y) => Temporal::Ite(b(c, f), b(x, f), b(y, f)),
    }
}

/// Take a property apart into its safety conjuncts and the rest.
fn split_property(name: &str, prop: &Temporal) -> Split {
    let mut out = Split {
        name: format!("`{name}`"),
        states: Vec::new(),
        steps: Vec::new(),
        rest: None,
    };
    let mut rest: Vec<Temporal> = Vec::new();
    let mut stack = vec![prop];
    while let Some(t) = stack.pop() {
        match t {
            Temporal::And(a, b) => {
                stack.push(b);
                stack.push(a);
            }
            Temporal::Always(x) => match x.as_ref() {
                Temporal::Node(k) if crate::bmc::mentions_prime(k) => out.steps.push(Arc::clone(k)),
                Temporal::Node(k) => out.states.push(Arc::clone(k)),
                _ => rest.push(t.clone()),
            },
            other => rest.push(other.clone()),
        }
    }
    out.rest = rest
        .into_iter()
        .reduce(|a, b| Temporal::And(Box::new(a), Box::new(b)));
    out
}

/// What a check is asked to do.
#[derive(Debug, Clone)]
pub struct Options {
    /// Whether a state with no successor is an error.
    pub check_deadlock: bool,
    /// The most distinct states to explore; past it the answer is
    /// `Unknown`.
    pub max_states: usize,
    /// Expand a state through an ample set when one qualifies (the module's
    /// _Reduction_): for the invariants and the deadlocks of a run. One
    /// thread, whatever `workers` says.
    pub reduce: bool,
    /// With `reduce`: check, at every reduced state, that the actions taken
    /// commute with the ones postponed and disable none of them, and, at
    /// every state, that the actions' successors are `Next`'s. A failed
    /// check is `Unknown`, never a verdict.
    pub audit: bool,
    /// The threads the search expands a layer on, the calling thread among
    /// them. One: the search is one thread, its every counter and report
    /// as they were. More: the states, the depth, the generated count and
    /// the trace reported are the one-threaded search's still (`search`).
    /// The reduction runs on one thread whatever this says.
    pub workers: usize,
    /// For a test of the audit: two actions to call independent whatever
    /// their footprints say.
    #[cfg(test)]
    pub(crate) pretend_independent: Option<(usize, usize)>,
    /// For a test of the disk: every successor is offered unchecked, as
    /// one the disk may hold is, and the merge checks every new state.
    #[cfg(test)]
    pub(crate) pretend_spilled: bool,
    /// Write the state graph to this file as TLC's `-dump dot,actionlabels`
    /// does (`explicit::names`): every state reached with its
    /// variables, every step generated with the name of the action that took
    /// it, in TLC's format. The whole graph, so not with `reduce`.
    pub dump: Option<std::path::PathBuf>,
    /// Count what each action of `Next` gave ([`Stats::coverage`]). Not with
    /// `reduce`, whose search names no step: nothing is counted then.
    pub coverage: bool,
    /// Measure the search as TLC reports one ([`Stats::shape`]).
    pub shape: bool,
    /// The fewest states a layer must hold to be given to the threads: a
    /// smaller one is expanded by the calling thread alone, which costs
    /// less than waking the others.
    pub small_layer: usize,
    /// `--max-memory=SIZE`: the most the process may hold for the search, in
    /// bytes; `None`: no limit. Checked between layers and within one, after
    /// the preparation and in the search over the graph. Past it the search
    /// is `Unknown`, its count and the reason given – unless `disk` says
    /// where to move states to.
    pub max_memory: Option<u64>,
    /// `--disk=DIR`, with `max_memory` or `disk_after_states`: when the
    /// limit is reached, the states found earliest move to `DIR` instead of
    /// the search stopping. A run that reaches its end removes its files.
    /// Not with `reduce` or `dump`, nor with a property decided on the full
    /// graph (`Spec::wants_graph`).
    pub disk: Option<std::path::PathBuf>,
    /// `--disk-after-states=N`, with `disk`: move states to the disk once
    /// more than `N` are held in memory besides the frontier, whatever the
    /// memory – a repeatable run of the disk for a test.
    pub disk_after_states: Option<usize>,
    /// Say how far the search is, no oftener than this, by this: between the
    /// chunks of states the calling thread takes. `None`: nothing is said.
    pub progress: Option<(std::time::Duration, fn(&Progress))>,
}

/// How far a search is, as it says it while it goes on
/// ([`Options::progress`]).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Progress {
    /// The depth of the states being expanded.
    pub depth: usize,
    /// How many of them were taken so far, and how many there are.
    pub expanded: usize,
    /// See `expanded`.
    pub layer: usize,
    /// The distinct states found so far, those the disk may hold left out
    /// until the layer ends.
    pub states: usize,
}

impl Default for Options {
    fn default() -> Self {
        Self {
            check_deadlock: true,
            max_states: 50_000_000,
            workers: 1,
            reduce: false,
            audit: false,
            #[cfg(test)]
            pretend_independent: None,
            #[cfg(test)]
            pretend_spilled: false,
            dump: None,
            coverage: false,
            shape: false,
            small_layer: search::SMALL_LAYER,
            max_memory: None,
            disk: None,
            disk_after_states: None,
            progress: None,
        }
    }
}

/// The search's size, for the outcome line and the comparison with TLC's.
#[derive(Debug, Clone, Default)]
pub struct Stats {
    /// Distinct states found.
    pub states: usize,
    /// Successors generated, duplicates included (TLC's "states generated").
    pub generated: usize,
    /// The depth of the breadth-first search: the longest shortest path,
    /// counting the initial states as depth 1, as TLC counts it.
    pub depth: usize,
    /// The states expanded through an ample set rather than whole.
    pub reduced: usize,
    /// The enabled actions those expansions left for another state, summed.
    pub postponed: usize,
    /// The passes of the reduced search: one more each time the cycle
    /// condition forced states whole.
    pub replays: usize,
    /// How many times a state invariant was asked of a fresh state whose
    /// values of the variables it reads no state before had: evaluated, or
    /// known by what an earlier evaluation read ([`nixie_tla::reads`]), which
    /// differs from run to run and is not reported.
    pub invariant_evaluations: usize,
    /// How many fresh states a state invariant was not evaluated on, its
    /// truth being kept from a state with the same values of the variables
    /// it reads.
    pub invariant_memo_hits: usize,
    /// The actions of `Next` the reduction works on; 0 when the search is
    /// not reduced.
    pub actions: usize,
    /// The leaves those actions come from; 0 when the search is not reduced.
    pub leaves: usize,
    /// Why a reduction that was asked for did not apply, when it did not.
    pub not_reduced: Option<String>,
    /// How many states the search had found when it asked the solver's
    /// 1-induction ([`check_inductively`]); `None` when it never did.
    pub induction_at: Option<usize>,
    /// The states and the steps of the state graph written
    /// ([`Options::dump`]); `None` when none was.
    pub dumped: Option<(usize, usize)>,
    /// What each action of `Next` gave, those that took no step included, in
    /// the order they are written ([`Options::coverage`]); empty when not
    /// asked for. Of a search a violation ended, what it gave up to there.
    pub coverage: Vec<ActionCoverage>,
    /// The same as the search counts it, by the actions' numbers.
    pub(crate) counts: names::Counts,
    /// The initial states generated, those found twice counted twice, and
    /// those outside a `CONSTRAINT` too.
    pub initial: usize,
    /// The search as TLC reports one, where it was asked for
    /// ([`Options::shape`]).
    pub shape: Option<Shape>,
    /// Where a violation stopped the search: the state being expanded, and
    /// whether the state found there was new.
    pub(crate) stopped: Option<(u32, bool)>,
    /// The behaviour up to the state an evaluation failed in, when one did:
    /// that state last.
    pub failed: Vec<State>,
    /// The layers of the search that were given to its threads, the calling
    /// thread among them: 0 on one thread, and for every layer too small to
    /// be worth waking the others.
    pub shared_layers: usize,
    /// The states moved to the disk (`Options::disk`); 0 when none were.
    pub spilled: usize,
    /// What the disk held for the run at its end, in bytes (`Options::disk`).
    pub disk_bytes: u64,
    /// The most the process held where its memory was read, in bytes, when a
    /// `max_memory` was given; `None` otherwise.
    pub peak_bytes: Option<u64>,
}

/// What TLC says of a search beside its counts.
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct Shape {
    /// The distinct initial states.
    pub initial: usize,
    /// The states found and not expanded: TLC's queue as the search ended.
    pub left: usize,
    /// The deepest level a state was found at, the initial states' being 1.
    pub depth: usize,
    /// Of the states expanded in full, how many were the first to reach how
    /// many states: TLC's "outdegree".
    pub degrees: std::collections::BTreeMap<u32, usize>,
}

/// The shape of the search `ex` records: a whole one, or one that stopped at
/// the state `stopped` names ([`Stats::stopped`]).
fn shape(ex: &Explored, stopped: Option<(u32, bool)>) -> Result<Shape, String> {
    let n = ex.rows.len();
    let expanded = stopped.map_or(n, |(s, _)| s as usize);
    let mut children = vec![0u32; n];
    let mut initial = 0;
    // By number, and not by the parents in memory: with a disk, the earliest
    // are there.
    for i in 0..n {
        match ex.parent_of(u32::try_from(i).map_err(|_| "more than 2^32 states".to_string())?)? {
            u32::MAX => initial += 1,
            p => children[p as usize] += 1,
        }
    }
    let mut degrees = std::collections::BTreeMap::new();
    for &c in children.iter().take(expanded) {
        *degrees.entry(c).or_insert(0) += 1;
    }
    // The last state found is among the deepest: the search goes by layers.
    let mut depth = 0;
    let mut at = n.checked_sub(1);
    while let Some(i) = at {
        depth += 1;
        let i = u32::try_from(i).map_err(|_| "more than 2^32 states".to_string())?;
        at = Some(ex.parent_of(i)? as usize).filter(|p| *p != u32::MAX as usize);
    }
    Ok(Shape {
        initial,
        left: stopped.map_or(0, |(s, new)| {
            n.saturating_sub(s as usize + 1 + usize::from(new))
        }),
        depth,
        degrees,
    })
}

/// A trace taken again, step by step, as TLC takes it to print it.
#[derive(Debug, Default)]
pub(crate) struct Replay {
    /// The states, their values as the enumeration made them this time.
    pub states: Vec<State>,
    /// The action of each step: the first of the split that takes it.
    pub steps: Vec<StepId>,
    /// The successors generated on the way, by their action: those of every
    /// action tried up to the one that took the step, and all of its own.
    pub generated: Vec<(StepId, usize)>,
}

/// Take the steps of `trace` again. TLC keeps a trace as fingerprints and
/// finds its states again by enumerating: which is where the names it prints
/// come from, and part of what its coverage counts.
pub(crate) fn replay(spec: &Spec, trace: &[State]) -> Result<Replay, String> {
    scoped(spec, || {
        let taken = Arc::new(AtomicU32::new(0));
        let mut succ = Gen::with_actions(
            Arc::clone(&spec.var_set),
            Arc::clone(&spec.primes),
            Arc::clone(&spec.actions),
        )
        .counting_actions(Arc::clone(&taken));
        let same = |a: &State, b: &State| spec.vars.iter().all(|v| a.get(v) == b.get(v));
        let mut out = Replay::default();
        let Some(first) = trace.first() else {
            return Ok(out);
        };
        let mut env = initial_states(spec, &mut succ)?
            .into_iter()
            .find(|a| same(a, first))
            .unwrap_or_else(|| first.clone());
        out.states.push(env.clone());
        for next in trace.iter().skip(1) {
            let mut found: Option<(State, StepId, u32)> = None;
            let generated = &mut out.generated;
            succ.enumerate(Mode::Action, &spec.next, &mut env, &mut |a, action| {
                let instance = taken.load(Ordering::Relaxed);
                if found.as_ref().is_some_and(|(_, _, i)| *i != instance) {
                    return false;
                }
                let Some(action) = action else {
                    return true;
                };
                generated.push((action, 1));
                if found.is_none() && same(a, next) {
                    found = Some((a.clone(), action, instance));
                }
                true
            })
            .map_err(|st| st.0)?;
            let Some((state, action, _)) = found else {
                return Err("internal: a step of the trace is none of `Next`".to_string());
            };
            out.steps.push(action);
            env = state;
            out.states.push(env.clone());
        }
        Ok(out)
    })
}

/// The most replays the cycle condition may ask for before the search is
/// given up for the unreduced one.
const MAX_REPLAYS: usize = 32;

/// The lowerer's work budget for the explicit engine, in steps of the
/// lowering walk: a hundred times the encoder's
/// ([`nixie_tla::lower::DEFAULT_STEP_BUDGET`]).
///
/// That one is set to fail *fast* on inlining that doubles at every level,
/// which the SMT encoder meets on a whole term it then encodes once. This
/// engine lowers `Next` whole where TLC's laziness never would, and a model
/// of thirty actions over shared helpers – mitos's Syscall, with its
/// fairness lowered per task – is ordinary at 3 million steps (1.2 s). A
/// blow-up still ends in the same diagnostic, in seconds rather than a tenth
/// of one.
const LOWERING_BUDGET: usize = 100 * nixie_tla::lower::DEFAULT_STEP_BUDGET;

/// The answer.
#[derive(Debug)]
pub enum Verdict {
    /// Every reachable state was explored and nothing failed: a proof for
    /// this configuration. `proved` names the temporal properties decided.
    NoError {
        /// The properties proved on the full state graph.
        proved: Vec<String>,
    },
    /// A state violates an invariant; the trace is a shortest path to it.
    Invariant {
        /// The invariant.
        name: String,
        /// From an initial state to the violating one.
        trace: Trace,
    },
    /// A step violates an action invariant.
    ActionInvariant {
        /// The invariant.
        name: String,
        /// From an initial state through the violating step.
        trace: Trace,
    },
    /// A reachable state has no successor.
    Deadlock {
        /// From an initial state to the deadlocked one.
        trace: Trace,
    },
    /// A property's safety conjunct fails: a `[]P` in the last state of
    /// the trace, or a `[][A]_v` on its last step (`step`). Reported as
    /// TLC reports an implied invariant or an implied action, on the state
    /// and the step, whatever fairness the specification states.
    Safety {
        /// The property.
        name: String,
        /// From an initial state to the failing state, or through the
        /// failing step.
        trace: Trace,
        /// Whether the step to the last state fails a `[][A]_v` conjunct,
        /// rather than the last state a `[]P` one.
        step: bool,
    },
    /// A fair behaviour violates a temporal property: a lasso, verified.
    Property {
        /// The property.
        name: String,
        /// The lasso's states; the loop starts at `cycle_at`, and the last
        /// state's successor is the state at `cycle_at`.
        trace: Trace,
        /// Where the cycle starts.
        cycle_at: usize,
    },
    /// No verdict, with the reason.
    Unknown(String),
}

/// Lowering, without the solver.
impl Spec {
    /// Every term the search evaluates, for the memo nodes in them.
    fn searched(&self) -> impl Iterator<Item = &KeraRef> {
        let named = self.invariants.iter().chain(&self.action_invariants);
        let split = self
            .split
            .iter()
            .flat_map(|s| s.states.iter().chain(&s.steps));
        let fair = self
            .fairness
            .iter()
            .flat_map(|i| i.guards.iter().chain([&i.action, &i.subscript, &i.step]));
        [&self.init, &self.next]
            .into_iter()
            .chain(named.map(|(_, t)| t))
            .chain(split)
            .chain(fair)
            .chain(&self.state_constraints)
            .chain(&self.action_constraints)
            .chain(self.recursive.values().map(|d| &d.body))
    }

    /// The specification as one more thread of the search holds it: the
    /// same terms, and of its own what an evaluation counts a reference to
    /// – the set of variables, the table of definitions – which the threads
    /// would otherwise pass a cache line about for. A property's formula is
    /// read once the search is over, by the calling thread, and is not here.
    fn for_thread(&self) -> Self {
        let var_set = Arc::new(HashSet::clone(&self.var_set));
        Self {
            vars: self.vars.clone(),
            invariant_reads: self.invariant_reads.clone(),
            step_reads: self.step_reads.clone(),
            property_step_slots: self.property_step_slots.clone(),
            step_names: self.step_names.clone(),
            init: Arc::clone(&self.init),
            next: Arc::clone(&self.next),
            invariants: self.invariants.clone(),
            action_invariants: self.action_invariants.clone(),
            properties: Vec::new(),
            split: self
                .split
                .iter()
                .map(|s| Split {
                    name: s.name.clone(),
                    states: s.states.clone(),
                    steps: s.steps.clone(),
                    rest: None,
                })
                .collect(),
            fairness: self.fairness.clone(),
            property_fairness: Vec::new(),
            state_constraints: self.state_constraints.clone(),
            action_constraints: self.action_constraints.clone(),
            recursive: Arc::new(nixie_tla::Map::clone(&self.recursive)),
            actions: Arc::new(self.actions.for_thread(&var_set)),
            declared: Arc::clone(&self.declared),
            primes: Arc::clone(&self.primes),
            var_set,
            notes: Vec::new(),
        }
    }
}

impl<'a> Spec {
    /// Lower `roles`, the invariants and the temporal properties under
    /// `config`, with recursive operators called rather than inlined, under
    /// no memory limit ([`Self::prepare_limited`] for one).
    ///
    /// # Errors
    ///
    /// As [`Self::prepare_limited`].
    pub fn prepare(
        spec: &'a LoadedSpec,
        root: &'a Module,
        roles: &'a SpecRoles<'a>,
        invariants: &'a [String],
        properties: &'a [String],
        fairness: &'a [nixie_tla_syntax::FairnessClause<'a>],
        config: &'a TlcConfig,
    ) -> Result<Spec, SetupError> {
        Self::prepare_limited(
            None, spec, root, roles, invariants, properties, fairness, config,
        )
    }

    /// Whether a temporal property is decided on the full state graph, as
    /// one that is not made of safety conjuncts alone is.
    #[must_use]
    pub fn wants_graph(&self) -> bool {
        self.split.iter().any(|sp| sp.rest.is_some())
    }

    /// Lower `roles`, the invariants and the temporal properties under
    /// `config`, with recursive operators called rather than inlined, and
    /// stop once the process holds more than `limit` bytes: the lowering's
    /// tables are read once they are done with, and the whole once the plan
    /// is made. A specification that does not fit before its first state is
    /// refused here, not after an hour of search.
    ///
    /// # Errors
    ///
    /// A role, invariant or property that does not lower, a level that is
    /// wrong for its role, a `<-` replacement that names nothing, or an
    /// `ASSUME` that evaluates to `FALSE`.
    #[allow(clippy::too_many_lines)]
    pub fn prepare_limited(
        limit: Option<u64>,
        spec: &'a LoadedSpec,
        root: &'a Module,
        roles: &'a SpecRoles<'a>,
        invariants: &'a [String],
        properties: &'a [String],
        fairness: &'a [nixie_tla_syntax::FairnessClause<'a>],
        config: &'a TlcConfig,
    ) -> Result<Spec, SetupError> {
        let within = |what: &str| -> Result<(), SetupError> {
            if let Some(limit) = limit
                && let Some(held) = memory::resident()
                && held > limit
            {
                return Err(SetupError::Memory {
                    limit: memory::describe_bytes(limit),
                    held: memory::describe_bytes(held),
                    when: what.into(),
                });
            }
            Ok(())
        };
        let mut low = Lowerer::new()
            .with_recursive_calls()
            .with_enabled()
            .with_let_bindings()
            .with_action_names()
            .with_shared_terms()
            .with_step_budget(LOWERING_BUDGET);
        low.add_spec(spec);
        let mut notes: Vec<String> = Vec::new();
        // The configuration, as the bounded checker applies it: `<-` rebinds
        // a definition, `=` substitutes a constant.
        for (name, r) in &config.replacements {
            match &r.module {
                Some(m) => {
                    return Err(SetupError::Lower {
                        name: name.clone(),
                        why: format!(
                            "`{name} <- [{m}]{}` replaces inside an INSTANCE, which this \
                             checker does not do; checking without it would check another \
                             specification",
                            r.to
                        ),
                    });
                }
                None => {
                    low.replace_definition(name, &r.to)
                        .map_err(|e| SetupError::Replacement {
                            name: name.clone(),
                            with: r.to.clone(),
                            why: e.to_string(),
                        })?
                }
            }
        }
        for (name, value) in &config.assignments {
            match crate::bmc::config_value_to_kera(value) {
                Some(v) => low.bind_constant(name, v),
                None => {
                    return Err(SetupError::Lower {
                        name: name.clone(),
                        why: "a module-qualified constant value is not interpreted".into(),
                    });
                }
            }
        }
        for opt in config.unused_options() {
            notes.push(format!(
                "{opt} is read and not acted on: every state is explored as itself"
            ));
        }
        if let Some((name, _, why)) = low.instance_problems().first() {
            return Err(SetupError::Lower {
                name: format!("INSTANCE {name}"),
                why: format!("the instantiated module `{name}` {why}"),
            });
        }
        // The level check once: the reports the roles are read through, the
        // temporal walk's reading of a property's members through an
        // instance, and the checker kept for the arguments of the action
        // names below.
        let mut levels = nixie_tla_syntax::levels_of_spec(spec);
        let reports: Vec<(String, nixie_tla_syntax::LevelReport)> = levels
            .iter()
            .map(|(name, l)| (name.clone(), l.report()))
            .collect();
        low = low.with_levels(&reports);

        // `Init`: every conjunct, a prime in it read in the initial state.
        let mut init_parts = Vec::with_capacity(roles.init.len());
        for role in &roles.init {
            let t = crate::bmc::lower_role(&mut low, spec, root, role)?;
            init_parts.push(nixie_tla::lower::strip_primes(&t));
        }
        let init = match init_parts.len() {
            1 => init_parts.pop().unwrap_or_else(Kera::t),
            _ => Kera::And(init_parts).rc(),
        };
        low.name_binders_by_height(true);
        let next = crate::bmc::lower_role(&mut low, spec, root, &roles.next)?;
        // What names the steps of `next` ([`names`]), and nothing else's.
        let recorded = low.take_action_marks(&next);

        let mut invs = Vec::new();
        let mut action_invs = Vec::new();
        for name in invariants {
            let level = crate::bmc::role_level(spec, root, &reports, name);
            let body = crate::bmc::lower_one(&mut low, spec, root, root, name)?;
            match crate::bmc::invariant_kind(level) {
                InvariantKind::State if !primed_outside_enabled(&body) => {
                    invs.push((name.clone(), body));
                }
                InvariantKind::State | InvariantKind::Action => {
                    action_invs.push((name.clone(), body));
                }
                InvariantKind::Temporal => {
                    return Err(SetupError::Level {
                        name: name.clone(),
                        role: "an invariant",
                        found: "a temporal formula".into(),
                        wanted: "a state or action formula".into(),
                    });
                }
            }
        }
        // Per property, its conjuncts at the top level, each with the
        // fairness its antecedent assumes ([`property_parts`]).
        let mut props = Vec::new();
        let mut parts: Vec<Vec<(Temporal, Vec<FairnessClause<'a>>)>> = Vec::new();
        for name in properties {
            let def = crate::bmc::visible_zero_arg(spec, root, name).map_err(|why| {
                SetupError::Lower {
                    name: name.clone(),
                    why: why.message(),
                }
            })?;
            let Some((_, home)) = reports.iter().find(|(n, _)| n == &def.module.name.name) else {
                return Err(SetupError::Lower {
                    name: name.clone(),
                    why: "its module has no level report".into(),
                });
            };
            let (tree, own) = property_parts(spec, &mut low, root, &def, home, &reports, name)?;
            props.push((name.clone(), tree));
            parts.push(own);
        }
        let instances = if props.is_empty() || fairness.is_empty() {
            Vec::new()
        } else {
            crate::fairness::lower(fairness, &mut low, root).map_err(|why| SetupError::Lower {
                name: "the specification's fairness".into(),
                why,
            })?
        };
        // The fairness each property's conjuncts assume, instantiated as
        // the specification's own is.
        let mut own_raw: Vec<Vec<(Temporal, Vec<Instance>)>> = Vec::new();
        for ((name, _), parts) in props.iter().zip(parts) {
            let mut own = Vec::new();
            for (tree, clauses) in parts {
                let inst = if clauses.is_empty() {
                    Vec::new()
                } else {
                    notes.push(format!(
                        "`{name}` assumes fairness in its antecedent: {}; assumed of its own \
                         search, beside the specification's",
                        clauses
                            .iter()
                            .map(|c| format!("`{}`", c.rendered))
                            .collect::<Vec<_>>()
                            .join(", ")
                    ));
                    crate::fairness::lower(&clauses, &mut low, root).map_err(|why| {
                        SetupError::Lower {
                            name: name.clone(),
                            why: format!("its antecedent assumes fairness that cannot be: {why}"),
                        }
                    })?
                };
                own.push((tree, inst));
            }
            own_raw.push(own);
        }
        let mut state_constraints = Vec::new();
        for name in &config.state_constraints {
            state_constraints.push(crate::bmc::lower_one(&mut low, spec, root, root, name)?);
        }
        let mut action_constraints = Vec::new();
        for name in &config.action_constraints {
            action_constraints.push(crate::bmc::lower_one(&mut low, spec, root, root, name)?);
        }
        // `ASSUME`: a false one is the specification's own refusal; one
        // that does not evaluate is said, not silently trusted.
        let mut assumptions = Vec::new();
        for (i, unit) in root.units.iter().enumerate() {
            if let UnitKind::Assume { body, .. } = &unit.kind {
                match low.lower(body) {
                    Ok(k) => assumptions.push((format!("ASSUME #{i}"), k)),
                    Err(e) => notes.push(format!("ASSUME #{i} does not lower ({e}); not checked")),
                }
            }
        }
        let recursive: HashMap<String, nixie_tla::kera::RecDef> = low
            .recursive_definitions()
            .map_err(|e| SetupError::Lower {
                name: "a recursive operator".into(),
                why: e.to_string(),
            })?
            .into_iter()
            .collect();
        let recursive = Arc::new(recursive);
        {
            let _scope = nixie_tla::RecursiveScope::enter(Arc::clone(&recursive));
            for (label, a) in &assumptions {
                match Evaluator::new().eval(a) {
                    Ok(Value::Bool(true)) => {}
                    Ok(Value::Bool(false)) => {
                        return Err(SetupError::AssumptionViolated {
                            name: label.clone(),
                        });
                    }
                    Ok(_) | Err(_) => notes.push(format!("{label} does not evaluate; not checked")),
                }
            }
        }
        let mut vars: Vec<Name> = crate::bmc::all_state_variables(spec)
            .iter()
            .map(Name::from)
            .collect();
        vars.sort();
        let var_set = Arc::new(vars.iter().cloned().collect::<HashSet<_>>());
        // Lowering is done: what it kept to share its work goes, and with it
        // every term nothing below reads. Each step from here on frees what
        // it alone needed before the next begins – a large model's tables
        // per node, all kept to the end, were most of what its run held.
        drop(assumptions);
        drop(low);
        within("while lowering the specification")?;
        // The copies that inlining made of one definition are one term from
        // here on (`nixie_tla::lower::Canonical`), each term freed as its
        // own is made. Not `Init`, whose binders are enumerated.
        let mut one = nixie_tla::lower::Canonical::new(recursive.values());
        let (next, recorded) = {
            let lowered = next;
            let asked = recorded.keys().copied().collect();
            let (next, went) = one.apart(&lowered, &asked);
            // A mark on a node with no `'` names no step.
            let marks: nixie_tla::Map<*const Kera, nixie_tla::lower::ActionMark<'_>> = recorded
                .into_iter()
                .filter_map(|(at, mark)| Some((Arc::as_ptr(went.get(&at)?), mark)))
                .collect();
            (next, marks)
        };
        // A next-state action read through an instance (`Spec == Y!Spec`) is
        // one substituted body to TLC, which enters none of its definitions:
        // every step of it is `UnnamedAction`.
        let whole = !roles.next.through().is_empty();
        let step_root = match &roles.next {
            nixie_tla_syntax::RoleSource::Name { name, .. } if !whole => Name::from(name.as_str()),
            _ => Name::from("UnnamedAction"),
        };
        // The actions as written, before the folding drops one that a
        // constant turned off.
        let declared: Arc<[names::Step]> = {
            let _scope = nixie_tla::RecursiveScope::enter(Arc::clone(&recursive));
            let none = nixie_tla::Map::default();
            let marks = if whole { &none } else { &recorded };
            names::Actions::build(&next, marks, &mut levels, &var_set, step_root.clone())
                .steps()
                .into()
        };
        let recursive: Arc<HashMap<String, nixie_tla::kera::RecDef>> = Arc::new(
            Arc::unwrap_or_clone(recursive)
                .into_iter()
                .map(|(n, mut d)| {
                    d.body = one.share(&d.body);
                    (n, d)
                })
                .collect(),
        );
        let mut name = |k: &KeraRef| one.name(k);
        let mut named = |ks: Vec<(String, KeraRef)>| -> Vec<(String, KeraRef)> {
            ks.into_iter().map(|(n, k)| (n, name(&k))).collect()
        };
        let invs = named(invs);
        let action_invs = named(action_invs);
        let props: Vec<(String, Temporal)> = props
            .into_iter()
            .map(|(n, t)| (n, fold_temporal(&t, &mut name)))
            .collect();
        let instances: Vec<Instance> = instances
            .into_iter()
            .map(|i| fold_instance(i, &mut name))
            .collect();
        let own_raw: Vec<Vec<(Temporal, Vec<Instance>)>> = own_raw
            .into_iter()
            .map(|parts| {
                parts
                    .into_iter()
                    .map(|(t, inst)| {
                        (
                            fold_temporal(&t, &mut name),
                            inst.into_iter()
                                .map(|i| fold_instance(i, &mut name))
                                .collect(),
                        )
                    })
                    .collect()
            })
            .collect();
        let state_constraints: Vec<KeraRef> = state_constraints.iter().map(&mut name).collect();
        let action_constraints: Vec<KeraRef> = action_constraints.iter().map(&mut name).collect();
        drop(one);
        // Every term the run evaluates, its ground subterms folded once.
        let mut folder = nixie_tla::Folder::answering(recorded.keys().copied().collect());
        let mut f = |k: &KeraRef| folder.fold(k);
        let init = {
            let lowered = init;
            f(&lowered)
        };
        let next = {
            let lowered = next;
            f(&lowered)
        };
        let invs: Vec<(String, KeraRef)> = invs.into_iter().map(|(n, k)| (n, f(&k))).collect();
        let action_invs: Vec<(String, KeraRef)> =
            action_invs.into_iter().map(|(n, k)| (n, f(&k))).collect();
        let props: Vec<(String, Temporal)> = props
            .into_iter()
            .map(|(n, t)| (n, fold_temporal(&t, &mut f)))
            .collect();
        let instances: Vec<Instance> = instances
            .into_iter()
            .map(|i| fold_instance(i, &mut f))
            .collect();
        let property_fairness: Vec<Vec<(Temporal, Vec<Instance>)>> = own_raw
            .into_iter()
            .map(|parts| {
                parts
                    .into_iter()
                    .map(|(t, inst)| {
                        (
                            fold_temporal(&t, &mut f),
                            inst.into_iter().map(|i| fold_instance(i, &mut f)).collect(),
                        )
                    })
                    .collect()
            })
            .collect();
        let state_constraints: Vec<KeraRef> =
            state_constraints.into_iter().map(|k| f(&k)).collect();
        let action_constraints: Vec<KeraRef> =
            action_constraints.into_iter().map(|k| f(&k)).collect();
        let folded_recursive = Arc::new(
            recursive
                .iter()
                .map(|(n, d)| {
                    let mut d = d.clone();
                    d.body = f(&d.body);
                    (n.clone(), d)
                })
                .collect::<nixie_tla::Map<_, _>>(),
        );
        // The action marks were keyed by the nodes as they were lowered; the
        // folding and the plan rebuilt the parents of what they changed, so
        // each mark follows its node through both.
        let recorded: Vec<(KeraRef, nixie_tla::lower::ActionMark<'_>)> = recorded
            .into_iter()
            .filter_map(|(at, mark)| Some((folder.rewritten(at)?, mark)))
            .collect();
        drop(folder);
        // The terms evaluated at every state, their loop-invariant subterms
        // memoised (`nixie_tla::memo`). Not the initial predicate, whose
        // conjuncts assign the variables they name, nor the temporal and
        // fairness terms, which other readers take apart.
        let plan = nixie_tla::memo::plan;
        let (next, planned) = nixie_tla::memo::plan_mapped(&next);
        let mut marks: nixie_tla::Map<*const Kera, nixie_tla::lower::ActionMark<'_>> =
            nixie_tla::Map::default();
        for (folded, mark) in &recorded {
            let at = Arc::as_ptr(folded);
            // A plan that wrapped nothing keeps every node as it was.
            let now = planned.get(at).map_or(at, |now| Arc::as_ptr(&now));
            marks.insert(now, mark.clone());
        }
        if whole {
            marks.clear();
        }
        // TLC's names for the steps of `next` ([`names`]): the marks resolved
        // into one role per node the enumeration walks through, with SANY's
        // levels of the arguments and the evaluator for a constant bound.
        let actions = {
            let _scope = nixie_tla::RecursiveScope::enter(Arc::clone(&folded_recursive));
            Arc::new(names::Actions::build(
                &next,
                &marks,
                &mut levels,
                &var_set,
                step_root,
            ))
        };
        drop((marks, planned, recorded));
        let invs: Vec<(String, KeraRef)> = invs.into_iter().map(|(n, k)| (n, plan(&k))).collect();
        let action_invs: Vec<(String, KeraRef)> = action_invs
            .into_iter()
            .map(|(n, k)| (n, plan(&k)))
            .collect();
        let state_constraints = state_constraints.iter().map(plan).collect();
        let action_constraints = action_constraints.iter().map(plan).collect();
        // The fairness steps and the properties' step conjuncts are read on
        // every edge out of a state, once per instance, and a step's
        // enabledness is probed in every state: their state-only subterms
        // are memoised across those readings (`nixie_tla::memo::plan_state`),
        // a recursive call keyed by every name its body reads.
        // What each property's step conjunct reads, read before the plan
        // wraps the term: a verdict on a step is kept by the two states'
        // values of what the conjunct reads.
        let projection = |k: &KeraRef| -> Option<Arc<[usize]>> {
            let read = actions::reads_of(k, &var_set, &recursive)?;
            let pos: Vec<usize> = vars
                .iter()
                .enumerate()
                .filter(|(_, v)| read.contains(*v))
                .map(|(i, _)| i)
                .collect();
            (!(read.is_empty() || read.len() == vars.len())).then_some(pos.into())
        };
        let mut step_reads: Vec<Option<Arc<[usize]>>> = Vec::new();
        let mut property_step_slots: Vec<usize> = Vec::new();
        let mut step_names: Vec<String> = Vec::new();
        for (name, p) in &props {
            property_step_slots.push(step_reads.len());
            let sp = split_property(name, p);
            for k in &sp.steps {
                step_reads.push(projection(k));
                step_names.push(sp.name.clone());
            }
        }
        let plan_state = |k: &KeraRef| nixie_tla::memo::plan_state(k, &recursive);
        let instances: Vec<Instance> = instances
            .into_iter()
            .map(|i| finish_instance(i, &plan_state))
            .collect();
        let property_fairness: Vec<Vec<(Temporal, Vec<Instance>)>> = property_fairness
            .into_iter()
            .map(|parts| {
                parts
                    .into_iter()
                    .map(|(t, inst)| {
                        (
                            t,
                            inst.into_iter()
                                .map(|i| finish_instance(i, &plan_state))
                                .collect(),
                        )
                    })
                    .collect()
            })
            .collect();
        let split: Vec<Split> = props
            .iter()
            .map(|(name, p)| {
                let mut sp = split_property(name, p);
                sp.steps = sp.steps.iter().map(&plan_state).collect();
                sp
            })
            .collect();
        let recursive = folded_recursive;
        // What each state invariant reads, to keep its evaluations by it.
        let invariant_reads: Vec<Option<Vec<usize>>> = invs
            .iter()
            .map(|(_, body)| actions::reads_of(body, &var_set, &recursive))
            .map(|read| {
                read.map(|names| {
                    vars.iter()
                        .enumerate()
                        .filter(|(_, v)| names.contains(*v))
                        .map(|(i, _)| i)
                        .collect()
                })
            })
            .collect();
        within("while preparing the specification")?;
        let mut prepared = Self {
            vars,
            invariant_reads,
            var_set,
            init,
            next,
            invariants: invs,
            action_invariants: action_invs,
            split,
            properties: props,
            fairness: instances,
            property_fairness,
            step_reads,
            property_step_slots,
            step_names,
            state_constraints,
            action_constraints,
            recursive,
            actions,
            declared,
            primes: Arc::default(),
            notes,
        };
        prepared.primes = Arc::new(successors::Primes::of(prepared.searched()));
        Ok(prepared)
    }

    /// The actions of the split, each at its number.
    pub(crate) fn steps(&self) -> &[names::Step] {
        self.actions.steps()
    }

    /// The actions as written, those a constant turned off among them.
    pub(crate) fn declared_steps(&self) -> &[names::Step] {
        &self.declared
    }

    /// What of each property is left to the graph, where anything is.
    pub(crate) fn live_parts(&self) -> impl Iterator<Item = &Temporal> {
        self.split.iter().filter_map(|sp| sp.rest.as_ref())
    }

    /// The state variables, in the order states are kept in.
    #[must_use]
    pub fn variables(&self) -> &[Name] {
        &self.vars
    }

    /// The same with these state invariants left out: proved, and nothing to
    /// check in a state.
    pub fn without(&mut self, proved: &[String]) {
        let keep: Vec<bool> = self
            .invariants
            .iter()
            .map(|(n, _)| !proved.contains(n))
            .collect();
        let mut kept = keep.iter();
        self.invariants.retain(|_| kept.next() != Some(&false));
        let mut kept = keep.iter();
        self.invariant_reads.retain(|_| kept.next() != Some(&false));
    }

    /// Whether a state or a step has anything to be checked for, a missing
    /// successor aside.
    #[must_use]
    pub fn checks_nothing(&self) -> bool {
        self.invariants.is_empty()
            && self.action_invariants.is_empty()
            && self.properties.is_empty()
    }

    /// The names of the state invariants the search checks.
    #[must_use]
    pub fn state_invariant_names(&self) -> Vec<String> {
        self.invariants.iter().map(|(n, _)| n.clone()).collect()
    }
}

/// An invariant the solver proved 1-inductive ([`inductive`]).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Proved {
    /// The invariant.
    pub name: String,
    /// The other invariants it was proved with: it is 1-inductive only
    /// under them, and each of them is proved with it.
    pub with: Vec<String>,
}

/// Which state invariants the solver proved 1-inductive, and which are left
/// to the search.
#[derive(Debug, Default)]
pub struct Inductive {
    /// Each invariant proved.
    pub proved: Vec<Proved>,
    /// The invariants left to the search, in their order.
    pub remaining: Vec<String>,
    /// What the solver said of each invariant left, and why nothing was
    /// asked when nothing was.
    pub notes: Vec<String>,
}

/// Ask the solver's 1-induction of the state invariants of `prepared`, the
/// specification as the search lowers it ([`crate::bmc::Bmc::induction_step_of`]):
/// no transition out of a state that satisfies the invariant and the
/// constraints ends in one that violates it.
///
/// The base case is not asked of the solver. `Init`'s states are a
/// handful, and the search enumerates and checks them; so they are
/// enumerated and evaluated here, as the search will, and an invariant
/// that fails in one is not asked. The solver's base query was the dearer
/// of the two on the corpus: the one that ran out of its budget on
/// ChangRoberts.
///
/// Each invariant left is asked alone first; then all of them together,
/// since one may be inductive only under another. An `Unsat` is a proof
/// that the invariant holds of every reachable state – the search walks
/// states reachable under the same `Init`, `Next` and constraints, and has
/// found the initial ones sound – and it leaves the search. A refutation,
/// an encoding the solver declines or cannot take or a budget that ends
/// leave it there. After a query the budget ends, no other is asked: the
/// step is the same `Next` for every invariant, and what the solver could
/// not decide in one it will not decide in the next. The proof rests on
/// the bounded checker's encoder, as its own unbounded results do.
///
/// # Errors
///
/// Not returned: everything that goes wrong is a note, and the invariant
/// stays with the search.
pub fn inductive(
    prepared: &Spec,
    spec: &LoadedSpec,
    root: &Module,
    roles: &SpecRoles<'_>,
    config: &TlcConfig,
) -> Inductive {
    let names = prepared.state_invariant_names();
    let mut out = Inductive {
        remaining: names.clone(),
        ..Inductive::default()
    };
    if names.is_empty() {
        out.notes
            .push("there is no state invariant to ask of".to_string());
        return out;
    }
    // ======== the base case, by evaluation ========
    let base = scoped(prepared, || {
        let mut succ = Gen::new(Arc::clone(&prepared.var_set), Arc::clone(&prepared.primes));
        let inits = initial_states(prepared, &mut succ)?;
        let mut ev = Evaluator::new().with_max_depth(100_000);
        ev.set_call_memo(true);
        let mut left: Vec<(String, KeraRef)> = Vec::new();
        for (name, term) in &prepared.invariants {
            let mut sound = true;
            let mut failure = Ok(());
            'state: for a in &inits {
                let mut env: nixie_tla::Env = a.clone();
                ev.forget_calls();
                for c in &prepared.state_constraints {
                    match holds(
                        &mut ev,
                        c,
                        &mut env,
                        None,
                        &prepared.var_set,
                        "a CONSTRAINT",
                    ) {
                        Ok(true) => {}
                        Ok(false) => continue 'state,
                        Err(e) => {
                            failure = Err(e);
                            break 'state;
                        }
                    }
                }
                match holds(&mut ev, term, &mut env, None, &prepared.var_set, name) {
                    Ok(true) => {}
                    Ok(false) => sound = false,
                    Err(e) => {
                        failure = Err(e);
                        break;
                    }
                }
            }
            if !sound {
                out.notes.push(format!(
                    "`{name}` fails in an initial state, which the search finds: not asked"
                ));
            } else if let Err(e) = failure {
                out.notes.push(format!(
                    "`{name}` could not be evaluated on an initial state ({e}): the search \
                     checks it"
                ));
            } else {
                left.push((name.clone(), Arc::clone(term)));
            }
        }
        Ok::<_, String>(left)
    });
    let candidates = match base {
        Ok(c) => c,
        Err(e) => {
            out.notes.push(format!(
                "the initial states could not be enumerated ({e}): nothing is asked"
            ));
            return out;
        }
    };
    if candidates.is_empty() {
        out.remaining.retain(|n| {
            !prepared.invariants.iter().any(|(m, _)| {
                m == n
                    && !out
                        .notes
                        .iter()
                        .any(|note| note.starts_with(&format!("`{m}` fails")))
            })
        });
        return out;
    }
    // ======== the inductive step, by the solver ========
    let owned: Vec<&str> = candidates.iter().map(|(n, _)| n.as_str()).collect();
    let roles = SpecRoles {
        init: roles.init.clone(),
        next: roles.next.clone(),
        inv: &owned,
        constraints: roles.constraints,
        subscript: roles.subscript.clone(),
    };
    let mut tm = nixie_core::TermManager::new();
    let mut bmc = match crate::bmc::Bmc::prepare_spec(spec, root, roles, config, &mut tm) {
        Ok(b) => b,
        Err(e) => {
            out.notes
                .push(format!("the solver could not take the specification: {e}"));
            out.remaining = names
                .iter()
                .filter(|n| {
                    !out.notes
                        .iter()
                        .any(|note| note.starts_with(&format!("`{n}` fails")))
                })
                .cloned()
                .collect();
            return out;
        }
    };
    let invs: Vec<(String, KeraRef)> = bmc.invariants().to_vec();
    if invs.len() != candidates.len() {
        out.notes.push(format!(
            "the solver took {} of the {} state invariants left",
            invs.len(),
            candidates.len()
        ));
    }
    let mut rest: Vec<(String, KeraRef)> = Vec::new();
    let mut over = false;
    let mut unencodable = false;
    for (name, term) in invs.iter().cloned() {
        let asked = (name.clone(), term.clone());
        let raw = bmc.induction_step_of(&[asked], &mut tm);
        match raw.map(|a| a.answer) {
            Ok(crate::bmc::Induction::Holds) => out.proved.push(Proved {
                name,
                with: Vec::new(),
            }),
            Ok(crate::bmc::Induction::Refuted) => {
                out.notes.push(format!(
                    "`{name}` is not 1-inductive: a state satisfies it from which a step \
                     leaves it – the search checks it"
                ));
                rest.push((name, term));
            }
            Ok(crate::bmc::Induction::Undecided) => {
                out.notes.push(format!(
                    "`{name}`: the solver could not decide its 1-induction within the \
                     budget – the search checks it, and no other invariant is asked"
                ));
                rest.push((name, term));
                over = true;
                break;
            }
            Ok(crate::bmc::Induction::Declined(why)) => {
                out.notes.push(format!(
                    "`{name}`: {why} – the search checks it, and no other is asked"
                ));
                rest.push((name, term));
                over = true;
                break;
            }
            Err(e) => {
                out.notes.push(format!(
                    "`{name}` could not be encoded ({e}) – the search checks it"
                ));
                rest.push((name, term));
                unencodable = true;
            }
        }
    }
    let failed_base: Vec<String> = names
        .iter()
        .filter(|n| {
            out.notes
                .iter()
                .any(|note| note.starts_with(&format!("`{n}` fails")))
        })
        .cloned()
        .collect();
    let left_names = |rest: &[(String, KeraRef)]| -> Vec<String> {
        let mut left: Vec<String> = rest.iter().map(|(n, _)| n.clone()).collect();
        left.extend(failed_base.iter().cloned());
        left.sort_by(|a, b| {
            names
                .iter()
                .position(|n| n == a)
                .cmp(&names.iter().position(|n| n == b))
        });
        left
    };
    if over || unencodable {
        out.remaining = left_names(&rest);
        return out;
    }
    // Together, all of them: an invariant may be inductive only under
    // another, and one proved alone is still a hypothesis worth having.
    // With one invariant there is nothing new to ask.
    if invs.len() >= 2 {
        let all: Vec<String> = invs.iter().map(|(n, _)| n.clone()).collect();
        match bmc.induction_step_of(&invs, &mut tm).map(|a| a.answer) {
            Ok(crate::bmc::Induction::Holds) => {
                for (name, _) in rest.drain(..) {
                    let with: Vec<String> = all.iter().filter(|n| **n != name).cloned().collect();
                    out.proved.push(Proved { name, with });
                }
            }
            Ok(crate::bmc::Induction::Refuted) => {
                if rest.len() != invs.len() {
                    out.notes.push(format!(
                        "and the {} left are not 1-inductive together either",
                        rest.len()
                    ));
                }
            }
            Ok(crate::bmc::Induction::Undecided) => out.notes.push(format!(
                "the {} left: the solver could not decide their 1-induction together \
                 within the budget",
                rest.len()
            )),
            Ok(crate::bmc::Induction::Declined(why)) => {
                out.notes.push(format!("the {} left: {why}", rest.len()))
            }
            Err(e) => out.notes.push(format!(
                "the {} left could not be encoded together ({e})",
                rest.len()
            )),
        }
    }
    out.remaining = left_names(&rest);
    out
}

/// Whether a term mentions `'` other than inside `ENABLED`: `ENABLED A` is
/// a state predicate whatever `A` primes, so an invariant built of it is a
/// state invariant.
fn primed_outside_enabled(term: &KeraRef) -> bool {
    let mut seen: HashSet<*const Kera> = HashSet::default();
    let mut stack = vec![term];
    while let Some(t) = stack.pop() {
        if !seen.insert(Arc::as_ptr(t)) {
            continue;
        }
        match t.as_ref() {
            Kera::Prime(_) => return true,
            Kera::Enabled(_) => {}
            other => stack.extend(other.children()),
        }
    }
    false
}

/// A state: the variables' values in [`Spec::vars`] order.
/// One variable's distinct values, each held once.
///
/// Found by identity first: a successor's unchanged variable is the very
/// value the table holds (a state's values are copied out of the tables,
/// and a copy shares its allocation), so its address finds it without
/// hashing a whole function of records. Only the identities of the values
/// the table holds are kept – they live as long as the table, so an
/// address stays theirs – never a successor's own, which may be freed and
/// its address reused.
#[derive(Default)]
struct Table {
    values: Values,
    by_ident: Idents,
}

/// Whether `NIXIE_TLA_DEBUG_ROWS` is set: read once, being asked at every
/// value of every successor.
fn debug_rows() -> bool {
    static SET: std::sync::LazyLock<bool> =
        std::sync::LazyLock::new(|| std::env::var_os("NIXIE_TLA_DEBUG_ROWS").is_some());
    *SET
}

impl Table {
    /// The index of the value whose identity `id` is, that of `v`.
    fn by_ident(&self, id: Option<&Ident>, v: &Value) -> Option<u32> {
        let i = self.by_ident.find(&self.values, id?)?;
        // `NIXIE_TLA_DEBUG_ROWS=1`: an index found by identity is the
        // value's own (`search::Thread::admit`).
        if debug_rows() && self.values.get(i) != v {
            eprintln!(
                "NIXIE_TLA_DEBUG_ROWS: a value's identity found index {i} of a table whose \
                 value is another"
            );
        }
        Some(i)
    }

    fn intern(&mut self, v: &Value) -> Result<u32, String> {
        match self.by_ident(Ident::of(v).as_ref(), v) {
            Some(i) => Ok(i),
            None => self.intern_hashed(v, compact::hash_value(v)),
        }
    }

    /// As [`Self::intern`], of a value no identity here finds and whose
    /// hash is known.
    fn intern_hashed(&mut self, v: &Value, h: u32) -> Result<u32, String> {
        if let Some(i) = self.values.find(v, h) {
            return Ok(i);
        }
        let i = u32::try_from(self.values.len())
            .map_err(|_| "more than 2^32 values of one variable".to_string())?;
        // The held copy shares `v`'s allocation: its identity is `v`'s, and
        // the table now keeps it alive.
        self.values.push(v.clone(), h, i);
        if let Some(id) = Ident::of(v) {
            self.by_ident.insert(&self.values, &id, i);
        }
        Ok(i)
    }
}

/// The search's own record of what it found: the states collapsed (see
/// [`States`]), a row of value indices each.
struct Explored {
    tables: Vec<Table>,
    rows: Rows,
    /// The states in memory, by their rows: those before [`Rows::base`] are
    /// on the disk, and a merge asks the disk about them (`Explored::spill`).
    index: StateIndex,
    /// The state each in-memory state was first reached from; `u32::MAX` for
    /// an initial one. The parents of the rest are on the disk.
    parent: Vec<u32>,
    /// Whether each state was expanded through all it enables, rather than
    /// through an ample set. What the reduction's cycle condition reads.
    whole: Bits,
    initial: Vec<u32>,
    /// The edges to the successors a state was expanded through, kept when a
    /// temporal property needs the graph or the reduction checks its cycles.
    out: Option<Lists>,
    /// The states moved to the disk (`Options::disk`); `None` when none are.
    /// Boxed that the record stay the size it was, in the search's `End`.
    disk: Option<Box<Disk>>,
    /// The states on the disk the last merge found again, for the threads
    /// of the layer that follows ([`compact::Echo`]); with the disk alone.
    echo: Option<Echo>,
}

impl Explored {
    fn new(vars: usize, want_out: bool, disk: Option<Box<Disk>>) -> Self {
        let rows = if disk.is_some() {
            Rows::on_disk(vars)
        } else {
            Rows::new(vars)
        };
        let echo = disk.as_ref().map(|_| Echo::new(vars));
        Self {
            tables: (0..vars).map(|_| Table::default()).collect(),
            rows,
            index: StateIndex::default(),
            parent: Vec::new(),
            whole: Bits::default(),
            initial: Vec::new(),
            out: want_out.then(Lists::default),
            disk,
            echo,
        }
    }

    /// The state on the disk whose row is `row`, where the last merge
    /// found it again: a thread's step back to it ends at once.
    fn echo_find(&self, row: &[u32]) -> Option<u32> {
        self.echo.as_ref().and_then(|e| e.find(row))
    }

    /// The echo of the next layer: what it held, and the states this merge
    /// found on the disk. A state a thread resolved through the echo was
    /// no candidate, so the merge did not see it: kept, not replaced, or
    /// every other layer would offer the same states again. Past
    /// [`Echo::FULL`] it starts over with what this merge found.
    fn echo_again<'r>(&mut self, found: impl Iterator<Item = (&'r [u32], u32)>) {
        if let Some(echo) = self.echo.as_mut() {
            if echo.len() >= Echo::FULL {
                let width = echo.width();
                *echo = Echo::new(width);
            }
            for (row, id) in found {
                echo.push(row, id);
            }
        }
    }

    /// The disk of a record, boxed ([`Self::disk`]).
    fn boxed(disk: Disk) -> Option<Box<Disk>> {
        Some(Box::new(disk))
    }

    /// The bytes the record holds: its rows, its index, its parents and its
    /// marks, and the arrays of its value tables. What the values hold on
    /// their own is not counted.
    fn held(&self) -> usize {
        self.rows.memory()
            + self.index.memory()
            + self.parent.capacity() * 4
            + self.whole.memory()
            + self.initial.capacity() * 4
            + self.out.as_ref().map_or(0, Lists::memory)
            + self.echo.as_ref().map_or(0, Echo::memory)
            + self.disk.as_ref().map_or(0, |d| d.memory())
            + self
                .tables
                .iter()
                .map(|t| t.values.memory() + t.by_ident.memory())
                .sum::<usize>()
    }

    /// The state of `row`, first reached from `parent`, as number `i`: the
    /// count of those before it.
    fn push(&mut self, i: u32, row: &[u32], parent: u32) {
        self.rows.push(row);
        self.index.insert(&self.rows, i);
        self.parent.push(parent);
        self.whole.push(false);
        if let Some(out) = self.out.as_mut() {
            out.push_empty();
        }
    }

    /// How many leading chunks of states move to the disk for the record
    /// to hold at most `most` bytes: the least whole chunks, all of them
    /// before `keep_from` (the frontier's first state), and none when what
    /// is held is little enough already. What the index keeps is rebuilt to
    /// what stays, so the count is read before it can say: a little more
    /// goes than the least.
    fn chunks_to_fit(&self, keep_from: usize, most: usize) -> usize {
        let mut c = self.rows.droppable(keep_from);
        if c == 0 {
            return 0;
        }
        // A chunk's states: their rows and their parents.
        let chunk = |k: usize| self.rows.chunk_memory(k) + self.rows.chunk_rows() * 4;
        let mut without: usize = self.held() - (0..c).map(chunk).sum::<usize>();
        while c > 0 && without + chunk(c - 1) <= most {
            c -= 1;
            without += chunk(c);
        }
        c
    }

    /// As [`Self::chunks_to_fit`], for at most `most` states in memory.
    fn chunks_to_leave(&self, keep_from: usize, most: usize) -> usize {
        let mut c = self.rows.droppable(keep_from);
        while c > 0 && self.rows.in_memory() - (c - 1) * self.rows.chunk_rows() <= most {
            c -= 1;
        }
        c
    }

    /// Move the first `chunks` chunks of states to the disk: their rows and
    /// parents by number, a run by row. The index and the invariants' memo
    /// keep the states in memory alone – a verdict the memo kept by a row
    /// now on the disk is asked for again, never rested on.
    fn spill(
        &mut self,
        chunks: usize,
        memo: &mut [Projections],
        spec: &Spec,
    ) -> Result<usize, String> {
        let Some(disk) = self.disk.as_mut() else {
            return Ok(0);
        };
        let from =
            u32::try_from(self.rows.base()).map_err(|_| "more than 2^32 states".to_string())?;
        let records: Vec<(u32, &[u32], u32)> = (0u32..)
            .zip(self.rows.first(chunks))
            .zip(&self.parent)
            .map(|((i, row), &parent)| (i, row, parent))
            .collect();
        let n = records.len();
        disk.spill(from, records)
            .map_err(|e| self.disk_error(&e, true))?;
        self.rows.drop_first(chunks);
        self.parent.drain(..n);
        let base =
            u32::try_from(self.rows.base()).map_err(|_| "more than 2^32 states".to_string())?;
        self.index.rebuild(&self.rows, base);
        for (kept, reads) in memo.iter_mut().zip(&spec.invariant_reads) {
            if let Some(pos) = reads.as_deref() {
                kept.forget_below(base, pos, &self.rows);
            }
        }
        Ok(n)
    }

    /// Why the disk could not be used, in the search's own words.
    fn disk_error(&self, e: &std::io::Error, writing: bool) -> String {
        let dir = self
            .disk
            .as_ref()
            .map_or_else(|| "the disk".to_string(), |d| d.dir().display().to_string());
        if disk::full(e) {
            format!("the disk is full: {e} ({dir})")
        } else if writing {
            format!("the disk cannot be written to: {e} ({dir})")
        } else {
            format!("the disk cannot be read: {e} ({dir})")
        }
    }

    /// Whether a state whose row is `row` may be on the disk: `false` is
    /// certain, and a thread checks a successor then as it always did;
    /// `true` is not, and the thread offers it unchecked for the merge to
    /// ask the disk ([`search::Thread::fresh`]). No disk: certain.
    fn may_be_on_disk(&self, row: &[u32]) -> bool {
        self.disk.as_ref().is_some_and(|d| d.may_hold(row))
    }

    /// Ask the disk about `probes`, sorted by row: each gets the number of
    /// the state whose row it is, where a run holds one.
    fn probe<P>(&self, probes: &mut [disk::Probe<'_, P>]) -> Result<(), String> {
        self.disk.as_ref().map_or(Ok(()), |d| {
            d.probe(probes).map_err(|e| self.disk_error(&e, false))
        })
    }

    /// What the disk holds, in bytes; 0 with no disk.
    fn disk_bytes(&self) -> u64 {
        self.disk.as_ref().map_or(0, |d| d.bytes())
    }

    /// The state each state was first reached from; `u32::MAX` for an
    /// initial one.
    fn parent_of(&self, i: u32) -> Result<u32, String> {
        if i as usize >= self.rows.base() {
            return Ok(self.parent[i as usize - self.rows.base()]);
        }
        self.disk
            .as_ref()
            .ok_or_else(|| "internal: a state before the rows in memory with no disk".to_string())?
            .record(i)
            .map(|(_, p)| p)
            .map_err(|e| self.disk_error(&e, false))
    }

    /// The state `i`, which must be in memory.
    fn env(&self, vars: &[Name], i: u32) -> nixie_tla::Env {
        let row = self.rows.row(i as usize);
        self.of_row(vars, row)
    }

    /// The state `i`, from the disk where it has moved to.
    fn state(&self, vars: &[Name], i: u32) -> Result<nixie_tla::Env, String> {
        if i as usize >= self.rows.base() {
            return Ok(self.env(vars, i));
        }
        let (row, _) = self
            .disk
            .as_ref()
            .ok_or_else(|| "internal: a state before the rows in memory with no disk".to_string())?
            .record(i)
            .map_err(|e| self.disk_error(&e, false))?;
        Ok(self.of_row(vars, &row))
    }

    fn of_row(&self, vars: &[Name], row: &[u32]) -> nixie_tla::Env {
        vars.iter()
            .zip(row)
            .zip(&self.tables)
            .map(|((name, &ix), t)| (name.clone(), t.values.get(ix).clone()))
            .collect()
    }

    /// The row of a complete assignment, its values interned.
    fn row(&mut self, vars: &[Name], a: &nixie_tla::Env) -> Result<Vec<u32>, String> {
        let mut row = Vec::with_capacity(vars.len());
        for (v, table) in vars.iter().zip(&mut self.tables) {
            let Some(x) = a.get(v) else {
                return Err(format!(
                    "internal: `{v}` missing from a complete assignment"
                ));
            };
            row.push(table.intern(x)?);
        }
        Ok(row)
    }

    /// The shortest path the search took to state `i`.
    fn path(&self, vars: &[Name], i: u32) -> Result<Vec<State>, String> {
        let mut at = i;
        let mut rev = vec![self.state(vars, at)?];
        loop {
            at = self.parent_of(at)?;
            if at == u32::MAX {
                break;
            }
            rev.push(self.state(vars, at)?);
        }
        rev.reverse();
        Ok(rev)
    }
}

/// What became of a state offered to the search.
enum Admit {
    /// Seen before, at this index.
    Known(u32),
    /// New, at this index: to be expanded.
    Fresh(u32),
    /// Outside a `CONSTRAINT`: not a state of the model, and not explored,
    /// as TLC does not explore it.
    Excluded,
    /// It violates an invariant.
    Violation(Verdict),
}

/// Once the search has this many states and still goes on, it has shown
/// itself long enough to be worth a bounded question to the solver
/// ([`check_inductively`]). The states of a search cost 25 to 160 µs each
/// on the public corpus, so this is a few seconds of search: a shorter one
/// ends before the gate and pays nothing.
pub const INDUCT_GATE: usize = 50_000;

/// Run the check.
#[must_use]
pub fn check(spec: &Spec, opts: &Options, stats: &mut Stats) -> Verdict {
    scoped(spec, || check_inner(spec, opts, stats, None, None)).unwrap_or_else(Verdict::Unknown)
}

/// Run the check, and tell `sink` the state graph as the search finds it: every
/// state and every step, as [`Options::dump`] writes them to a file. Where
/// [`Options::dump`] is given too, both have the graph.
///
/// The graph is the whole one only where the verdict is
/// [`Verdict::NoError`]: a search that ends early told a part of it. It is not to
/// be had with [`Options::reduce`], whose search leaves steps out, nor with
/// [`Options::disk`].
#[must_use]
pub fn check_with_graph(
    spec: &Spec,
    opts: &Options,
    stats: &mut Stats,
    sink: &mut dyn graph::GraphSink,
) -> Verdict {
    if opts.reduce {
        return Verdict::Unknown(
            "a reduced search leaves steps out of the state graph, which is asked for whole".into(),
        );
    }
    scoped(spec, || check_inner(spec, opts, stats, None, Some(sink)))
        .unwrap_or_else(Verdict::Unknown)
}

/// Run the check, and once the search has [`INDUCT_GATE`] states and still
/// goes on, ask the solver – through `ask`, once – whether a state
/// invariant is 1-inductive ([`inductive`]). One it proves holds of every
/// reachable state: the search stops checking it from there, and what it
/// read stops keeping an action visible to a reduction. A search that ends
/// before the gate never asks, and pays nothing.
///
/// The question is asked with the search's state alive but paused, and the
/// evaluator's scopes are save-and-restore guards, so `ask` may evaluate
/// and prepare of its own.
#[must_use]
pub fn check_inductively(
    spec: &Spec,
    opts: &Options,
    stats: &mut Stats,
    ask: &mut dyn FnMut(&Spec) -> Vec<Proved>,
) -> Verdict {
    scoped(spec, || {
        check_inner(spec, opts, stats, Some((INDUCT_GATE, ask)), None)
    })
    .unwrap_or_else(Verdict::Unknown)
}

/// The initial states, as the search enumerates them.
fn initial_states(spec: &Spec, succ: &mut Gen) -> Result<Vec<Assignment>, String> {
    let mut inits: Vec<Assignment> = Vec::new();
    let mut env = nixie_tla::Env::default();
    succ.enumerate(Mode::Init, &spec.init, &mut env, &mut |a, _| {
        inits.push(a.clone());
        true
    })
    .map_err(|st| format!("`Init`: {}", st.0))?;
    Ok(inits)
}

/// Whether `part`, a conjunct of a property, is a state predicate that holds
/// of every initial state: as a temporal formula it says that of the first
/// state of a behaviour, and no more. `false` for any other formula, for a
/// predicate that fails of one, and for one that cannot be evaluated: those
/// are the graph search's, which reports what it finds.
fn holds_at_start(spec: &Spec, part: &Temporal, inits: &[Assignment]) -> bool {
    let Temporal::Node(p) = part else {
        return false;
    };
    if crate::bmc::mentions_prime(p) {
        return false;
    }
    let mut ev = Evaluator::new().with_max_depth(100_000);
    inits.iter().all(|a| {
        holds(
            &mut ev,
            p,
            &mut a.clone(),
            None,
            &spec.var_set,
            "a start predicate",
        ) == Ok(true)
    })
}

/// Evaluate under a run's scopes: the recursive definitions, the ground
/// values, and `ENABLED` answered by the enumeration.
fn scoped<T>(spec: &Spec, f: impl FnOnce() -> T) -> T {
    let _scope = nixie_tla::RecursiveScope::enter(Arc::clone(&spec.recursive));
    // `ENABLED A`, wherever it is evaluated during the run: one successor
    // of `A` from the state, by the same enumeration `Next` gets.
    let _enabled = nixie_tla::EnabledScope::enter(search::enabled_oracle(spec));
    f()
}

fn holds(
    ev: &mut Evaluator,
    t: &KeraRef,
    env: &mut nixie_tla::Env,
    next: Option<&mut nixie_tla::Env>,
    vars: &Arc<HashSet<Name>>,
    what: &str,
) -> Result<bool, String> {
    match ev.eval_in(t, env, next, vars) {
        Ok(Value::Bool(b)) => Ok(b),
        Ok(other) => Err(format!("{what} is {}, not a boolean", other.kind())),
        Err(e) => Err(format!("{what} could not be evaluated: {e}")),
    }
}

#[allow(clippy::too_many_lines)]
fn check_inner(
    spec: &Spec,
    opts: &Options,
    stats: &mut Stats,
    gate: Option<(usize, &mut dyn FnMut(&Spec) -> Vec<Proved>)>,
    sink: Option<&mut dyn graph::GraphSink>,
) -> Result<Verdict, String> {
    // The state graph ([`Options::dump`]): opened before the first state,
    // written as the search goes, closed whatever the search found – TLC
    // leaves a graph it wrote whole at the end of its run, and one it
    // stopped short where the error was.
    let mut dump = match &opts.dump {
        Some(path) => Some(Dot::open(path).map_err(|e| {
            format!(
                "the state graph cannot be written to {}: {e}",
                path.display()
            )
        })?),
        None => None,
    };
    // The memory limit (`--max-memory`): read from the first state on.
    let memory = opts.max_memory.map(memory::Memory::new);
    // Whoever is told the graph: the file, the caller's sink, or both.
    let mut both;
    let mut told: Option<&mut dyn graph::GraphSink> = match (&mut dump, sink) {
        (Some(dot), Some(sink)) => {
            both = graph::Both(dot, sink);
            Some(&mut both)
        }
        (Some(dot), None) => Some(dot),
        (None, Some(sink)) => Some(&mut *sink),
        (None, None) => None,
    };
    let out = search_inner(spec, opts, stats, gate, &mut told, memory.as_ref());
    if !stats.counts.is_empty() {
        stats.coverage = names::coverage(spec.actions.steps(), &spec.declared, &stats.counts);
    }
    if let Some(d) = dump {
        stats.dumped = Some(
            d.finish()
                .map_err(|e| format!("the state graph could not be written: {e}"))?,
        );
    }
    if let Some(m) = &memory {
        stats.peak_bytes = Some(m.peak());
    }
    out
}

/// The bytes the invariants' memo holds: the search's own table, one per
/// invariant.
fn memo_bytes(memo: &[Projections]) -> usize {
    memo.iter().map(Projections::memory).sum()
}

/// Between two layers of the breadth-first search, with the layer's work
/// gone: the memory limit (`--max-memory`) is read, and past it the states
/// found earliest move to the disk (`--disk`) rather than the search
/// ending – the disk that is not there is the search that ends here. Then
/// `--disk-after-states` moves what it counts, whatever the memory.
/// `keep_from` is the frontier's first state: its row is read by the next
/// layer, and it stays in memory. `checks`: the bytes of what is kept of the
/// checks by what they read, which does not move.
fn between_layers(
    spec: &Spec,
    opts: &Options,
    stats: &mut Stats,
    ex: &RwLock<Explored>,
    memo: &RwLock<Vec<Projections>>,
    memory: Option<&Memory>,
    checks: usize,
    keep_from: Option<u32>,
    depth: usize,
) -> Result<(), String> {
    if memory.is_none() && opts.disk_after_states.is_none() {
        return Ok(());
    }
    let mut ex = ex.write().unwrap_or_else(|e| e.into_inner());
    let mut memo = memo.write().unwrap_or_else(|e| e.into_inner());
    let keep_from = keep_from.map_or(usize::MAX, |i| i as usize);
    if let Some(m) = memory {
        let held = ex.held() + memo_bytes(&memo) + checks;
        if m.over(held) {
            // Over by either reading: the disk takes the earliest states
            // until the search's share is under half the limit, less what
            // the process holds past the limit, which the share does not
            // see – the lowered terms, the evaluator's tables.
            let excess = m
                .used(held)
                .max(m.resident().unwrap_or(0))
                .saturating_sub(m.limit);
            let goal = m.goal().saturating_sub(excess + checks as u64);
            let chunks = ex.chunks_to_fit(keep_from, usize::try_from(goal).unwrap_or(usize::MAX));
            let moved = ex.spill(chunks, &mut memo, spec)?;
            stats.spilled += moved;
            let held = ex.held() + memo_bytes(&memo) + checks;
            if m.used(held) > m.limit {
                stats.states = ex.rows.len();
                let why = if moved > 0 {
                    ", though its earliest states are on the disk"
                } else {
                    ""
                };
                return Err(m.reason(held, &format!("after the layer at depth {depth}{why}")));
            }
        }
    }
    if ex.disk.is_some()
        && let Some(after) = opts.disk_after_states
    {
        // The frontier's states, and `after` more, stay in memory.
        let frontier = ex.rows.len().saturating_sub(keep_from);
        let chunks = ex.chunks_to_leave(keep_from, frontier.saturating_add(after));
        stats.spilled += ex.spill(chunks, &mut memo, spec)?;
    }
    stats.disk_bytes = ex.disk_bytes();
    Ok(())
}

#[allow(clippy::too_many_lines)]
fn search_inner(
    spec: &Spec,
    opts: &Options,
    stats: &mut Stats,
    mut gate: Option<(usize, &mut dyn FnMut(&Spec) -> Vec<Proved>)>,
    dump: &mut Option<&mut dyn graph::GraphSink>,
    memory: Option<&Memory>,
) -> Result<Verdict, String> {
    let vars = &spec.vars;
    // With the graph written, every successor comes under the name TLC
    // gives its step; without it, the walk reads no roles.
    let counting = opts.coverage && !opts.reduce;
    if counting {
        stats.counts = vec![(0, 0); spec.actions.steps().len()];
    }
    let mut succ = if dump.is_some() || counting {
        Gen::with_actions(
            Arc::clone(&spec.var_set),
            Arc::clone(&spec.primes),
            Arc::clone(&spec.actions),
        )
    } else {
        Gen::new(Arc::clone(&spec.var_set), Arc::clone(&spec.primes))
    };
    // Two evaluators, each keeping recursive calls' values for one state:
    // `ev` for a new state's invariants, `ev_step` for the steps out of the
    // state being expanded. One would mix the two states' values.
    let mut ev = Evaluator::new().with_max_depth(100_000);
    ev.set_call_memo(true);
    let mut ev_step = Evaluator::new().with_max_depth(100_000);
    ev_step.set_call_memo(true);
    // A property's safety conjuncts are read on every state and step, and
    // a failure is reported there: the path to it, as TLC reports an
    // implied invariant and an implied action (`SpecProcessor`), whatever
    // fairness the specification states. Deferred to the graph search under
    // fairness – exact, since the path may lie on no fair behaviour – it
    // never ended on a graph without end, where TLC's report is at once
    // (mitos's `Boxes.SteerIntoAny`: `Unknown` after fifty million states
    // against a violation at depth 4). One that never fails is proved
    // outright: every step of every behaviour is an edge of the graph or a
    // stutter.
    //
    // What a property says of the start alone, the `Init` of a refinement's
    // `Init /\ [][Next]_v`, is read of the initial states, and where it holds
    // of each nothing of it is left to the graph.
    let inits = initial_states(spec, &mut succ)?;
    let want_graph = spec
        .split
        .iter()
        .filter_map(|sp| sp.rest.as_ref())
        .flat_map(conjuncts)
        .any(|part| !holds_at_start(spec, part, &inits));
    // The disk (`--disk`) is for the search that finds the states whole:
    // the reduction replays it from the first state, the dump writes every
    // state of the one thread's walk, and a property decided on the graph
    // needs every state at random. A run with one of those is refused by
    // name.
    if let Some(dir) = &opts.disk {
        let why = if opts.reduce {
            "the reduction replays the search from its first state"
        } else if dump.is_some() {
            "the dump writes every state of the one thread's walk"
        } else if want_graph {
            "a temporal property is decided on the full state graph, which needs every state              at random"
        } else {
            ""
        };
        if !why.is_empty() {
            return Err(format!(
                "--disk={} cannot go with this run: {why}",
                dir.display()
            ));
        }
    }
    // ======== reduction ========
    // The action table is built when reduction is asked for. Reduction is
    // for state invariants and deadlocks: a step property, a property the
    // graph decides, or a table with no independent pair leaves the search
    // whole, and the run says which.
    let built = opts
        .reduce
        .then(|| Actions::build(&spec.next, &spec.init, &spec.var_set, &spec.recursive))
        .flatten();
    let step_property =
        !spec.action_invariants.is_empty() || spec.split.iter().any(|sp| !sp.steps.is_empty());
    // The state invariants the solver proved 1-inductive once the search
    // showed itself long ([`check_inductively`]): not checked from then on.
    // Asked once per run, whatever the replays.
    let skip: RefCell<HashSet<String>> = RefCell::new(HashSet::default());
    let mut asked = false;
    let predicates = |skip: &HashSet<String>| -> Vec<KeraRef> {
        spec.invariants
            .iter()
            .filter(|(n, _)| !skip.contains(n))
            .map(|(_, p)| Arc::clone(p))
            .chain(spec.split.iter().flat_map(|sp| sp.states.iter().cloned()))
            .collect()
    };
    let mut built = built;
    if let Some(t) = built.as_mut() {
        // The state predicates the search checks: what an action in a
        // proper ample set may not change.
        let predicates = predicates(&skip.borrow());
        t.under(&predicates, &spec.var_set);
    }
    #[cfg(test)]
    if let (Some(t), Some((i, j))) = (built.as_mut(), opts.pretend_independent) {
        t.pretend_independent(i, j);
    }
    // Whether the search expands through ample sets. Decided again when an
    // invariant the solver proved leaves: what is left to check may leave
    // room that the whole list did not.
    let mut reducing = match &built {
        Some(t) => t.reducible() && !step_property && !want_graph,
        None => false,
    };
    if opts.reduce {
        stats.not_reduced = match (&built, reducing) {
            (_, true) => None,
            (None, _) => Some(
                "`Next` leaves no action table: a bound set that reads the state, or a shape \
                 the split does not read"
                    .to_string(),
            ),
            (Some(t), false) if t.len() == 1 => Some(
                "`Next` is one action for the search: a binder's set does not evaluate \
                     without a state and has no frame"
                    .to_string(),
            ),
            (Some(t), false) if !t.reducible() && t.len() > 1 => Some(
                "no action of `Next` is both independent of another and invisible to the \
                 checked predicates (an invariant that reads what every action writes leaves \
                 nothing to reduce by)"
                    .to_string(),
            ),
            (Some(_), false) if step_property => Some(
                "a step property is checked: an action invariant or a `[][A]_v` conjunct"
                    .to_string(),
            ),
            (Some(_), false) => {
                Some("a temporal property is decided on the full state graph".to_string())
            }
        };
        if reducing && let Some(t) = &built {
            stats.actions = t.len();
            stats.leaves = t.leaves();
        }
    }

    // The states the cycle condition forced whole, by their row: kept across
    // the replays, each of which re-runs the search with them whole.
    let mut forced: HashSet<Box<[u32]>> = HashSet::default();
    let mut fallback = false;
    // A new state: interned, constrained, checked.
    let admit = |ex: &mut Explored,
                 ev: &mut Evaluator,
                 memo: &mut [Projections],
                 stats: &mut Stats,
                 a: &nixie_tla::Env,
                 parent: u32,
                 mut dump: Option<&mut dyn graph::GraphSink>,
                 action: Option<&Name>|
     -> Result<Admit, String> {
        let row = ex.row(vars, a)?;
        if let Some(i) = ex.index.find(&ex.rows, &row) {
            // A step to a state seen before is a step of the graph all the
            // same: TLC writes the edge, and no label.
            if parent != u32::MAX
                && let Some(d) = dump.as_deref_mut()
            {
                d.step(parent, i, action)?;
            }
            return Ok(Admit::Known(i));
        }
        let mut env: nixie_tla::Env = vars
            .iter()
            .filter_map(|v| a.get(v).map(|x| (v.clone(), x.clone())))
            .collect();
        ev.forget_calls();
        for c in &spec.state_constraints {
            if !holds(ev, c, &mut env, None, &spec.var_set, "a CONSTRAINT")? {
                return Ok(Admit::Excluded);
            }
        }
        let i = u32::try_from(ex.rows.len()).map_err(|_| "more than 2^32 states".to_string())?;
        if ex.rows.len() >= opts.max_states {
            stats.states = ex.rows.len();
            return Err(format!(
                "the state space exceeds the budget of {} distinct states",
                opts.max_states
            ));
        }
        ex.push(i, &row, parent);
        // The state enters the graph as it enters the search, before its
        // invariants are read: an initial state with a filled node, else the
        // step that reached it and then its label, as TLC writes them.
        if let Some(d) = dump.as_deref_mut() {
            let from = (parent != u32::MAX).then_some(parent);
            d.state(i, from, vars, a)?;
            if let Some(from) = from {
                d.step(from, i, action)?;
            }
        }
        for (k, ((name, inv), kept)) in spec.invariants.iter().zip(memo.iter_mut()).enumerate() {
            // One the solver proved is not checked: it holds of every
            // reachable state.
            if skip.borrow().contains(name) {
                continue;
            }
            // The projection of the state onto what the invariant reads, as
            // the interned values' indices. A read set the analysis could
            // not name keeps nothing.
            // One that reads every variable has no two states to share a
            // verdict between.
            let pos = spec.invariant_reads[k]
                .as_deref()
                .filter(|pos| pos.len() < vars.len());
            let row_at = |i: u32| ex.rows.row(i as usize);
            // What is kept held: the first that does not ends the search.
            if pos.is_some_and(|pos| kept.holds(&row, pos, row_at)) {
                stats.invariant_memo_hits += 1;
                continue;
            }
            stats.invariant_evaluations += 1;
            let holds_now = holds(ev, inv, &mut env, None, &spec.var_set, &format!("`{name}`"))?;
            if let Some(pos) = pos
                && holds_now
            {
                kept.keep(i, pos, row_at);
            }
            if !holds_now {
                return Ok(Admit::Violation(Verdict::Invariant {
                    name: name.clone(),
                    trace: Trace {
                        states: ex.path(vars, i)?,
                    },
                }));
            }
        }
        for ((name, prop), sp) in spec.properties.iter().zip(&spec.split) {
            for p in &sp.states {
                if !holds(ev, p, &mut env, None, &spec.var_set, &format!("`{name}`"))? {
                    let states = ex.path(vars, i)?;
                    return implied(spec, name, prop, states, false).map(Admit::Violation);
                }
            }
        }
        Ok(Admit::Fresh(i))
    };

    // ======== the initial states ========
    stats.initial = inits.len();

    // ======== the search ========
    // Every state expanded whole: layer by layer, on `opts.workers` threads,
    // each merged as the one-threaded search would have found it. The one
    // exception: reduction was asked for and the solver's gate is in force
    // – an invariant it proves may leave room for the reduction, and the
    // search is then replayed with it, which the loop below does; and so
    // does a table that is reducing from the start.
    let mut times = crate::bmc::Times::start();
    // Nor with `--dump`: the graph is written with the name of the action
    // that took each step, which the loop reads as it generates the step
    // and the threads keep no record of; the whole graph, on one thread.
    if (built.is_none() || (!reducing && gate.is_none())) && dump.is_none() {
        let (ex, facts) = match search::run(spec, opts, stats, &inits, want_graph, gate, memory)? {
            search::End::Done(ex, facts) => (*ex, facts),
            search::End::Verdict(v) => return Ok(v),
        };
        times.lap("the explicit search");
        return graph_phase(
            spec, &mut succ, ex, &inits, want_graph, &mut times, facts, memory,
        );
    }
    let mut times = crate::bmc::Times::start();
    // ======== the reduced search, replayed until the cycle condition holds ========
    // A state is expanded through an ample set on independence alone. When
    // the breadth-first search is done, the reduced graph is read: a cycle
    // of it holds a state expanded whole, or the states that close a cycle
    // are forced whole and the search is replayed. What each replay keeps is
    // the forced set; everything else is built again.
    let mut beat = search::Beat::of(opts);
    let ex = 'search: loop {
        stats.replays += 1;
        // The evaluations of the state invariants, by the projection of the
        // state onto what each reads: an invariant's truth on a state
        // depends on those variables alone, and two fresh states agreeing on
        // them get one evaluation. The keys are the interned values'
        // indices, which the row of the state already holds; they are
        // interned anew by every replay.
        let mut memo: Vec<Projections> = spec
            .invariants
            .iter()
            .map(|_| Projections::default())
            .collect();
        stats.states = 0;
        stats.generated = 0;
        stats.depth = 0;
        stats.reduced = 0;
        stats.postponed = 0;
        let mut ex = Explored::new(vars.len(), want_graph || reducing, None);
        let mut frontier: Vec<u32> = Vec::new();
        for a in &inits {
            stats.generated += 1;
            match admit(
                &mut ex,
                &mut ev,
                &mut memo,
                stats,
                a,
                u32::MAX,
                graph::again(dump),
                None,
            )? {
                Admit::Fresh(i) => {
                    ex.initial.push(i);
                    frontier.push(i);
                }
                Admit::Known(_) | Admit::Excluded => {}
                Admit::Violation(v) => {
                    stats.states = ex.rows.len();
                    stats.depth = 1;
                    return Ok(v);
                }
            }
        }
        if !frontier.is_empty() {
            stats.depth = 1;
        }

        // ======== breadth first ========
        // The memory limit within a layer of the one thread's search: read
        // every so many states, as a thread of the pool reads it at every
        // chunk it takes. The layer's growth is the process's.
        let mut since = memory.and_then(Memory::resident);
        while !frontier.is_empty() {
            let mut deeper: Vec<u32> = Vec::new();
            for (at, &s) in frontier.iter().enumerate() {
                if at % 256 == 0
                    && let Some(beat) = &mut beat
                {
                    beat.tell(|| Progress {
                        depth: stats.depth,
                        expanded: at,
                        layer: frontier.len(),
                        states: ex.rows.len(),
                    });
                }
                if at % 256 == 0
                    && let Some(m) = memory
                {
                    let held = ex.held() + memo_bytes(&memo);
                    if m.within(held, since) {
                        stats.states = ex.rows.len();
                        return Err(
                            m.reason(held, &format!("within the layer at depth {}", stats.depth))
                        );
                    }
                }
                // The gate: the search has shown itself long, and the solver
                // is asked, once, what it can take off the search.
                if let Some((at, ask)) = gate.as_mut()
                    && !asked
                    && ex.rows.len() >= *at
                {
                    asked = true;
                    stats.induction_at = Some(ex.rows.len());
                    for p in ask(spec) {
                        skip.borrow_mut().insert(p.name);
                    }
                    let was_reducing = reducing;
                    if let Some(t) = built.as_mut() {
                        // What is left to check decides what a reduction
                        // may change, from here on.
                        let predicates = predicates(&skip.borrow());
                        t.under(&predicates, &spec.var_set);
                        if !reducing && t.reducible() && !step_property && !want_graph {
                            reducing = true;
                            stats.not_reduced = None;
                        }
                        if reducing {
                            stats.actions = t.len();
                            stats.leaves = t.leaves();
                        }
                    }
                    // A reduction that could not apply before, and can now:
                    // the search is replayed from the first state with it,
                    // as the cycle condition replays it. The states so far
                    // are the gate's, a bounded few seconds of search, and
                    // the staircase is worth them.
                    if reducing && !was_reducing {
                        continue 'search;
                    }
                }
                let mut env = ex.env(vars, s);
                // A state the cycle condition forced whole is expanded whole,
                // like one of a search that does not reduce.
                let forced_here = forced.contains(ex.rows.row(s as usize));
                let (mut succs, reduced) = match built.as_ref() {
                    Some(acts) if reducing && !forced_here => {
                        // The reduced search names no step: its graph is not
                        // written (`--dump` is refused with `--reduce`).
                        let (succs, reduced) =
                            successors(s, vars, acts, &spec.next, &mut env, &mut succ, opts.audit)?;
                        (succs.into_iter().map(|a| (a, None)).collect(), reduced)
                    }
                    _ => {
                        ex.whole.set(s as usize);
                        let mut succs: Vec<(nixie_tla::Env, Option<StepId>)> = Vec::new();
                        succ.enumerate(Mode::Action, &spec.next, &mut env, &mut |a, name| {
                            succs.push((a.clone(), name));
                            true
                        })
                        .map_err(|st| {
                            format!("`Next`, from a state at depth {}: {}", stats.depth, st.0)
                        })?;
                        (succs, None)
                    }
                };
                if let Some(r) = &reduced {
                    stats.reduced += 1;
                    stats.postponed += r.postponed.len();
                }
                if succs.is_empty() && opts.check_deadlock {
                    stats.states = ex.rows.len();
                    if opts.shape {
                        stats.shape = Some(shape(&ex, Some((s, false)))?);
                    }
                    return Ok(Verdict::Deadlock {
                        trace: Trace {
                            states: ex.path(vars, s)?,
                        },
                    });
                }
                // The action constraints and invariants below read state `s`.
                ev_step.forget_calls();
                let mut seen_here: HashSet<u32> = HashSet::default();
                let mut edges: Vec<u32> = Vec::new();
                for (a, action) in &mut succs {
                    stats.generated += 1;
                    let count = action.filter(|_| counting).map(|i| i as usize);
                    if let Some(i) = count {
                        stats.counts[i].1 += 1;
                    }
                    let mut keep = true;
                    for c in &spec.action_constraints {
                        if !holds(
                            &mut ev_step,
                            c,
                            &mut env,
                            Some(a),
                            &spec.var_set,
                            "an ACTION_CONSTRAINT",
                        )? {
                            keep = false;
                            break;
                        }
                    }
                    if !keep {
                        continue;
                    }
                    for (name, inv) in &spec.action_invariants {
                        if !holds(
                            &mut ev_step,
                            inv,
                            &mut env,
                            Some(a),
                            &spec.var_set,
                            &format!("`{name}`"),
                        )? {
                            let mut states = ex.path(vars, s)?;
                            states.push(a.clone());
                            stats.states = ex.rows.len();
                            return Ok(Verdict::ActionInvariant {
                                name: name.clone(),
                                trace: Trace { states },
                            });
                        }
                    }
                    let (t, fresh) = match admit(
                        &mut ex,
                        &mut ev,
                        &mut memo,
                        stats,
                        a,
                        s,
                        graph::again(dump),
                        action.map(|i| &spec.actions.steps()[i as usize].name),
                    )? {
                        Admit::Fresh(t) => {
                            if let Some(i) = count {
                                stats.counts[i].0 += 1;
                            }
                            (t, true)
                        }
                        Admit::Known(t) => (t, false),
                        Admit::Excluded => continue,
                        Admit::Violation(v) => {
                            stats.states = ex.rows.len();
                            if let Some(i) = count {
                                stats.counts[i].0 += 1;
                            }
                            if opts.shape {
                                stats.shape = Some(shape(&ex, Some((s, true)))?);
                            }
                            return Ok(v);
                        }
                    };
                    // The properties' `[A]_v` on this step: an edge of the graph,
                    // its target in the model.
                    for ((name, prop), sp) in spec.properties.iter().zip(&spec.split) {
                        for p in &sp.steps {
                            if !holds(
                                &mut ev_step,
                                p,
                                &mut env,
                                Some(a),
                                &spec.var_set,
                                &format!("`{name}`"),
                            )? {
                                let mut states = ex.path(vars, s)?;
                                states.push(ex.state(vars, t)?);
                                stats.states = ex.rows.len();
                                if opts.shape {
                                    stats.shape = Some(shape(&ex, Some((s, fresh)))?);
                                }
                                return implied(spec, name, prop, states, true);
                            }
                        }
                    }
                    if fresh {
                        deeper.push(t);
                    }
                    if ex.out.is_some() && seen_here.insert(t) {
                        edges.push(t);
                    }
                }
                if let Some(out) = ex.out.as_mut() {
                    out.set(s as usize, &edges);
                }
            }
            if !deeper.is_empty() {
                stats.depth += 1;
            }
            frontier = deeper;
            // Between the layers the memory limit is read again, with the
            // layer's work gone; the reduction has no disk to move to.
            if let Some(m) = memory {
                let held = ex.held() + memo_bytes(&memo);
                if m.over(held) {
                    stats.states = ex.rows.len();
                    return Err(
                        m.reason(held, &format!("after the layer at depth {}", stats.depth))
                    );
                }
                since = m.resident();
            }
        }

        // ======== the cycle condition ========
        // Every cycle of a depth-first forest holds a back edge, so the
        // graph is sound once every back edge leaves a state expanded whole.
        // The sources that do not are forced, and the search is replayed; a
        // replay past the budget is abandoned for the unreduced search.
        if reducing {
            let shut = cycle_closures(&ex);
            if !shut.is_empty() {
                if stats.replays <= MAX_REPLAYS {
                    forced.extend(shut);
                    continue 'search;
                }
                reducing = false;
                fallback = true;
                continue 'search;
            }
        }
        stats.states = ex.rows.len();
        if opts.shape {
            stats.shape = Some(shape(&ex, None)?);
        }
        break ex;
    };
    if fallback {
        stats.not_reduced = Some(format!(
            "the cycle condition still closed cycles after {MAX_REPLAYS} replays"
        ));
    } else if reducing && stats.reduced == 0 {
        // The ample sets qualified, and the replay undid every one: each
        // state they expanded closed a cycle. The search is the unreduced
        // one, and says so rather than reporting a reduction of nothing.
        stats.not_reduced = Some(format!(
            "every state an ample set expanded closed a cycle and was expanded \
             whole again ({} pass(es))",
            stats.replays
        ));
    }
    times.lap("the explicit search");
    graph_phase(
        spec, &mut succ, ex, &inits, want_graph, &mut times, None, memory,
    )
}

/// ======== the temporal properties, on the full graph ========
///
/// Every temporal property is decided on the graph the search recorded:
/// the search alone settles those made of safety conjuncts alone, under no
/// fairness; the rest is `--prove`'s search.
#[allow(clippy::too_many_arguments)]
fn graph_phase(
    spec: &Spec,
    succ: &mut Gen,
    ex: Explored,
    inits: &[Assignment],
    want_graph: bool,
    times: &mut crate::bmc::Times,
    facts: Option<Vec<Facts>>,
    memory: Option<&Memory>,
) -> Result<Verdict, String> {
    let mut proved = Vec::new();
    if want_graph {
        // The memory limit, read before the graph is built from the
        // search's record: both are held at once while it is.
        if let Some(why) = memory.and_then(|m| {
            m.over(0)
                .then(|| m.reason(0, "before the state graph is built"))
        }) {
            return Err(why);
        }
        // The search's record is not needed past this point: the graph is
        // its copy.
        let graph = to_graph(ex, spec.vars.clone())?;
        times.lap("the graph, from the search's record");
        let consts: Constants = HashMap::default();
        // Read by the threads as they expanded the states; by a pass over
        // the graph where they did not (the reduction), or could not.
        let facts = match facts {
            Some(f) => {
                // `NIXIE_TLA_DEBUG_FACTS=1`: the pass's facts too, and a
                // refusal where the two differ – that what the threads read
                // is what the pass over the graph reads.
                if std::env::var_os("NIXIE_TLA_DEBUG_FACTS").is_some() {
                    let pass = fairness_facts(&spec.fairness, &graph, succ)?;
                    if let Some(where_) = facts_differ(&pass, &f, &graph) {
                        return Err(format!(
                            "the fairness facts the threads read differ from the pass's over the \
                             graph: {where_}"
                        ));
                    }
                }
                f
            }
            None => fairness_facts(&spec.fairness, &graph, succ)?,
        };
        times.lap("the graph's fairness facts");
        for (kk, ((name, _), sp)) in spec.properties.iter().zip(&spec.split).enumerate() {
            // What the search did not settle: the rest, past the safety
            // conjuncts it read on every state and step.
            if sp.rest.is_none() {
                proved.push(name.clone());
                continue;
            }
            for (tree, own) in &spec.property_fairness[kk] {
                // The fairness the part assumes in its antecedent
                // ([`property_parts`]) is the graph search's too, beside the
                // specification's own, its facts read by a pass over the graph.
                let rest = split_property(name, tree).rest;
                let Some(rest) = rest else {
                    continue;
                };
                let mut with_own: Vec<Facts> = Vec::new();
                let facts: &[Facts] = if own.is_empty() {
                    &facts
                } else {
                    with_own.extend(facts.iter().cloned());
                    with_own.extend(fairness_facts(own, &graph, succ)?);
                    &with_own
                };
                // A conjunction is violated where one of its conjuncts is, and
                // is searched for one conjunct at a time: the product graph of
                // a conjunct is the smaller for it, and a property of conjoined
                // leads-to – `\A p \in S : [](F => <>G)`, its instances – is
                // within reach where the product of all of them was not.
                for part in conjuncts(&rest) {
                    if holds_at_start(spec, part, inits) {
                        continue;
                    }
                    let mut pstats = None;
                    let mut sstats = None;
                    let walked = crate::bmc::prove::search(
                        &graph,
                        facts,
                        part,
                        &consts,
                        &mut pstats,
                        &mut sstats,
                        memory,
                    )
                    .map_err(|e| match e {
                        Stop::Unknown(w) => format!("`{name}`: {w}"),
                        Stop::Setup(s) => format!("`{name}`: {s}"),
                    })?;
                    times.lap(&format!("the graph's search for `{name}`"));
                    if let Some(counted) = &sstats {
                        eprintln!("[nixie-tla time] its search: {counted:?}");
                    }
                    let Some(walk) = walked else {
                        continue;
                    };
                    let trace = crate::bmc::prove::explicit_trace(&graph, &walk, &consts);
                    verify_lasso(spec, part, &trace, walk.cycle_at, succ, own).map_err(|why| {
                        format!("`{name}`: a candidate lasso does not verify: {why}")
                    })?;
                    return Ok(Verdict::Property {
                        name: name.clone(),
                        trace,
                        cycle_at: walk.cycle_at,
                    });
                }
            }
            proved.push(name.clone());
        }
    }
    if !want_graph {
        proved = spec.properties.iter().map(|(n, _)| n.clone()).collect();
    }
    Ok(Verdict::NoError { proved })
}

/// An instance after the lowering's folding pass: its terms folded.
fn fold_instance(mut i: Instance, mut f: &mut dyn FnMut(&KeraRef) -> KeraRef) -> Instance {
    i.guards = i.guards.iter().map(&mut f).collect();
    i.action = f(&i.action);
    i.subscript = f(&i.subscript);
    i.step = f(&i.step);
    i
}

/// An instance as the search reads it: the subscript's change as one guard,
/// `~(v' = v)` – the search enumerates a step to read its facts, and the
/// disjunction of the components' changes is a branch to the enumerator: a
/// branch per component changed, and the same successor emitted from each –
/// and its state-only subterms memoised across the readings
/// (`nixie_tla::memo::plan_state`).
fn finish_instance(mut i: Instance, plan_state: &dyn Fn(&KeraRef) -> KeraRef) -> Instance {
    i.step = Kera::And(vec![
        Arc::clone(&i.action),
        Kera::Not(
            Kera::Eq(
                Kera::Prime(Arc::clone(&i.subscript)).rc(),
                Arc::clone(&i.subscript),
            )
            .rc(),
        )
        .rc(),
    ])
    .rc();
    i.guards = i.guards.iter().map(plan_state).collect();
    i.step = plan_state(&i.step);
    i
}

/// The conjuncts of a formula at its top level, as written: `/\` lists
/// flattened, parentheses and labels off.
fn surface_conjuncts(e: &Expr) -> Vec<&Expr> {
    let mut out = Vec::new();
    let mut stack = vec![e];
    while let Some(e) = stack.pop() {
        match &e.kind {
            ExprKind::Paren(inner) | ExprKind::Label { body: inner, .. } => stack.push(inner),
            ExprKind::Junction {
                kind: Junct::And,
                items,
            } => stack.extend(items.iter().rev()),
            ExprKind::Infix { op, lhs, rhs, .. } if op == "/\\" => {
                stack.push(rhs.as_ref());
                stack.push(lhs.as_ref());
            }
            _ => out.push(e),
        }
    }
    out
}

/// `H => Q` where `e` is an implication: its antecedent and consequent,
/// parentheses and labels off.
fn implication(e: &Expr) -> Option<(&Expr, &Expr)> {
    let mut e = e;
    while let ExprKind::Paren(inner) | ExprKind::Label { body: inner, .. } = &e.kind {
        e = inner;
    }
    match &e.kind {
        ExprKind::Infix { op, lhs, rhs, .. } if op == "=>" => Some((lhs.as_ref(), rhs.as_ref())),
        _ => None,
    }
}

/// The level of `name` where it is defined, for `fairness_only`.
fn level_in<'a>(
    spec: &'a LoadedSpec,
    reports: &'a [(String, nixie_tla_syntax::LevelReport)],
) -> impl Fn(&Module, &str) -> Option<nixie_tla_syntax::Level> + 'a {
    move |m: &Module, n: &str| {
        let d = nixie_tla_syntax::visible_definition(spec, m, n)?;
        reports
            .iter()
            .find(|(mn, _)| mn == &d.module.name.name)
            .and_then(|(_, r)| r.level_of(n))
    }
}

/// `h` as a fairness condition, if it is one as the specification's own
/// walk reads one: a `WF`/`SF` node or a `\A` over one
/// ([`nixie_tla_syntax::fairness_only`]), `K!Fairness` whose body is such,
/// or a name of a temporal-level definition whose body is such (`Delivers`).
/// The clauses as written, for [`crate::fairness::lower`], which expands a
/// name as it lowers; `None` where `h` is anything else.
fn fairness_clauses<'a>(
    h: &'a Expr,
    home: &'a Module,
    through: &[String],
    spec: &'a LoadedSpec,
    reports: &[(String, nixie_tla_syntax::LevelReport)],
    low: &mut Lowerer<'a>,
) -> Option<Vec<FairnessClause<'a>>> {
    let mut clauses = Vec::new();
    // The conjuncts still to read, the next one last, each with its module
    // and the instances it is read through.
    let mut pending = vec![(h, home, through.to_vec())];
    while let Some((h, home, through)) = pending.pop() {
        let mut e = h;
        while let ExprKind::Paren(inner) | ExprKind::Label { body: inner, .. } = &e.kind {
            e = inner;
        }
        let expanded = match &e.kind {
            ExprKind::Name(q) if q.is_qualified() => low.named_temporal_member(home, q),
            ExprKind::Name(q) => q.base().and_then(|id| low.temporal_named(home, &id.name)),
            _ => None,
        };
        let (m, body) = expanded.unwrap_or((home, e));
        if let ExprKind::Junction {
            kind: Junct::And,
            items,
        } = &body.kind
        {
            // The conjuncts of `K!Fairness` are read through `K`, as it is.
            let mut inner = through;
            if expanded.is_some()
                && let ExprKind::Name(q) = &e.kind
                && q.is_qualified()
            {
                inner.extend(q.path.first().map(|i| i.name.clone()));
            }
            pending.extend(items.iter().rev().map(|item| (item, m, inner.clone())));
            continue;
        }
        clauses.push(FairnessClause {
            weak: nixie_tla_syntax::fairness_only(spec, m, &level_in(spec, reports), body)?,
            quantified: false,
            rendered: nixie_tla_syntax::behavior::brief(h),
            span: h.span,
            expr: h,
            home,
            through,
        });
    }
    Some(clauses)
}

/// The property `def` as the tree the search reads, and its conjuncts at
/// the top level, each with the fairness its antecedent assumes.
///
/// A conjunct `H => Q` whose antecedent `H` holds fairness conditions
/// ([`fairness_clauses`]) is checked as `H' => Q`, with the other conjuncts
/// `H'` of the antecedent, **under that fairness assumed** of its own lasso
/// search ([`Spec::property_fairness`]): a behaviour that violates the
/// conjunct is one that satisfies `H` and not `Q`, and satisfying `H` is
/// satisfying its fairness conditions. With `H'` empty the claim `Q` stands
/// alone. A property no conjunct of which assumes fairness is lowered whole,
/// as it always was; a fairness condition anywhere else in a property – the
/// consequent, under a `~`, in a disjunction – is left to the lowering to
/// refuse, as it does.
///
/// # Errors
///
/// A lowering error, as `lower_temporal` and the ordinary lowering report one.
fn property_parts<'a>(
    spec: &'a LoadedSpec,
    low: &mut Lowerer<'a>,
    root: &'a Module,
    def: &nixie_tla_syntax::VisibleDef<'a>,
    home: &nixie_tla_syntax::LevelReport,
    reports: &[(String, nixie_tla_syntax::LevelReport)],
    name: &str,
) -> Result<(Temporal, Vec<(Temporal, Vec<FairnessClause<'a>>)>), SetupError> {
    // A member of an unnamed instance is read under its substitution, all of
    // it.
    let (module, body, through) = (def.module, def.body, def.through());
    let lowered = |low: &mut Lowerer<'a>, e: &'a Expr| {
        low.lower_temporal_through(&through, module, e, home)
            .map_err(|e| SetupError::Lower {
                name: name.to_string(),
                why: e.to_string(),
            })
    };
    let assumes = |low: &mut Lowerer<'a>, c: &'a Expr| {
        implication(c).is_some_and(|(h, _)| {
            surface_conjuncts(h)
                .into_iter()
                .any(|x| fairness_clauses(x, module, &through, spec, reports, low).is_some())
        })
    };
    // No conjunct assumes fairness: the property as lowered, as it always was.
    if !surface_conjuncts(body).into_iter().any(|c| assumes(low, c)) {
        let tree = lowered(low, body)?;
        return Ok((tree.clone(), vec![(tree, Vec::new())]));
    }
    let mut out = Vec::new();
    for c in surface_conjuncts(body) {
        let Some((h, claim)) = implication(c) else {
            out.push((lowered(low, c)?, Vec::new()));
            continue;
        };
        let mut clauses = Vec::new();
        let mut others = Vec::new();
        for conjunct in surface_conjuncts(h) {
            match fairness_clauses(conjunct, module, &through, spec, reports, low) {
                Some(found) => clauses.extend(found),
                None => others.push(conjunct),
            }
        }
        if clauses.is_empty() {
            out.push((lowered(low, c)?, Vec::new()));
            continue;
        }
        let mut rest: Vec<KeraRef> = Vec::new();
        for conjunct in others {
            let read = if through.is_empty() {
                low.lower_expr_in(root, module, conjunct)
            } else {
                low.lower_expr_through(&through, conjunct)
            };
            rest.push(read.map_err(|e| SetupError::Lower {
                name: name.to_string(),
                why: format!(
                    "its antecedent assumes fairness, and its other conjunct `{}` does \
                             not lower: {e}",
                    nixie_tla_syntax::behavior::brief(conjunct)
                ),
            })?);
        }
        let claim = lowered(low, claim)?;
        let tree = match rest.as_slice() {
            [] => claim,
            [one] => Temporal::Implies(Box::new(Temporal::Node(Arc::clone(one))), Box::new(claim)),
            many => Temporal::Implies(
                Box::new(Temporal::Node(Kera::And(many.to_vec()).rc())),
                Box::new(claim),
            ),
        };
        out.push((tree, clauses));
    }
    let whole = out
        .iter()
        .map(|(t, _)| t)
        .cloned()
        .reduce(|a, b| Temporal::And(Box::new(a), Box::new(b)))
        .unwrap_or_else(|| Temporal::Node(Kera::Bool(true).rc()));
    Ok((whole, out))
}

/// The conjuncts of a property at its top level, each once, in order: a
/// conjunction is violated where one of them is, and each is searched for
/// alone ([`graph_phase`]).
fn conjuncts(prop: &Temporal) -> Vec<&Temporal> {
    let mut out: Vec<&Temporal> = Vec::new();
    let mut stack = vec![prop];
    while let Some(t) = stack.pop() {
        if let Temporal::And(a, b) = t {
            stack.push(b);
            stack.push(a);
        } else if !out.contains(&t) {
            out.push(t);
        }
    }
    out
}

/// A state's successors taken through an ample set: the actions whose
/// successors were taken, and the other enabled actions, left to another
/// state.
struct Reduced {
    /// The actions whose successors were taken, each with a successor.
    ample: Vec<usize>,
    /// The other enabled actions.
    postponed: Vec<usize>,
}

/// An action's binder values, entered where the enumeration reads them.
fn bind(env: &mut nixie_tla::Env, act: &Action) {
    for (n, v) in act.binding() {
        env.insert(n.clone(), v.clone());
    }
}

fn unbind(env: &mut nixie_tla::Env, act: &Action) {
    for (n, _) in act.binding() {
        env.remove(n);
    }
}

/// Whether the action has a successor from `env`: by the probe where it
/// answers, by enumeration where it does not.
fn enabled_from(succ: &mut Gen, act: &Action, env: &mut nixie_tla::Env) -> Result<bool, String> {
    bind(env, act);
    let mut on = succ.enabled(act.term(), env).ok().flatten();
    if on.is_none() {
        let mut found = false;
        let out = succ.enumerate(Mode::Action, act.term(), env, &mut |_, _| {
            found = true;
            false
        });
        if out.is_ok() {
            on = Some(found);
        }
    }
    unbind(env, act);
    on.ok_or_else(|| format!("`{}`: the action cannot be enumerated", act.describe()))
}

/// The action's successors from `env`.
fn successors_from(
    succ: &mut Gen,
    act: &Action,
    env: &mut nixie_tla::Env,
) -> Result<Vec<Assignment>, String> {
    bind(env, act);
    let mut out: Vec<Assignment> = Vec::new();
    let r = succ.enumerate(Mode::Action, act.term(), env, &mut |a, _| {
        out.push(a.clone());
        true
    });
    unbind(env, act);
    r.map_err(|st| format!("`{}`: {}", act.describe(), st.0))?;
    Ok(out)
}

/// The ample sets to try at a state, in order: the process of each enabled
/// action in turn, then the action alone. A process's actions are taken
/// together when every one of them is independent of the rest; an action
/// alone when only it is.
fn candidates(enabled: &[usize], acts: &Actions) -> Vec<Vec<usize>> {
    let mut out: Vec<Vec<usize>> = Vec::new();
    for &first in enabled {
        let group: Vec<usize> = enabled
            .iter()
            .copied()
            .filter(|&j| acts.same_group(first, j))
            .collect();
        if !out.contains(&group) {
            out.push(group);
        }
        let single = vec![first];
        if !out.contains(&single) {
            out.push(single);
        }
    }
    out
}

/// A state's values in `vars` order, to compare two assignments.
fn canon(vars: &[Name], a: &Assignment) -> Vec<Value> {
    vars.iter().filter_map(|v| a.get(v).cloned()).collect()
}

/// One state's successors by the action table: through an ample set when one
/// qualifies, else every enabled action's.
///
/// An ample set qualifies when each of its actions is invisible to the
/// checked predicates, independent of every other enabled action, and at
/// least one of them has a successor. Invisible, because a postponed action
/// commuted past the ones taken reaches their image of its own successor,
/// and only an action changing nothing a predicate reads keeps the image's
/// standing with it. Independent, so that it can be commuted at all. Taken
/// in the end is the cycle condition, which the breadth-first search cannot
/// check while it runs and reads when it is done ([`cycle_closures`]).
///
/// What is enabled is decided without building a successor where the probe
/// answers ([`Gen::enabled`]). An action the probe calls enabled but that
/// has no successor is left out of the ample set, and an ample set left
/// empty does not qualify: an ample set is inside the enabled actions, or a
/// deadlock is reported where there is none.
///
/// So is an action whose every successor is the state itself. Such a step
/// adds nothing to the search – the state is seen – and a self-loop is a
/// cycle with no state expanded whole on it, so the cycle condition would
/// undo the reduction at every state that has one, and a process that can
/// re-read what it has read has one everywhere. The ample set without its
/// self-loops is still inside the enabled actions and invisible; it is
/// independent of the rest when each action that stays is independent of
/// each loop that leaves, which is checked, and failing that the loops stay
/// and the state goes whole in the replay.
fn successors(
    s: u32,
    vars: &[Name],
    acts: &Actions,
    next: &KeraRef,
    env: &mut nixie_tla::Env,
    succ: &mut Gen,
    audit: bool,
) -> Result<(Vec<Assignment>, Option<Reduced>), String> {
    // The split rests on the frames of the variables a binder ranged over
    // by frame: the state's value of each must be inside its frame, or an
    // instance the binder would have allowed is missing.
    for (v, universe) in acts.framed() {
        if let Some(Value::Set(members)) = env.get(v)
            && let Some(missing) = members.iter().find(|m| !universe.contains(*m))
        {
            return Err(format!(
                "the split of `Next` rests on the frame of `{v}`, which does not hold \
                 `{missing}` in a state ({s})"
            ));
        }
    }
    // ======== what is enabled ========
    let mut enabled: Vec<usize> = Vec::new();
    for i in 0..acts.len() {
        if enabled_from(succ, acts.get(i), env)? {
            enabled.push(i);
        }
    }
    let whole = if audit {
        // `Next` as the whole search enumerates it, for the audit.
        let mut whole: Vec<Assignment> = Vec::new();
        succ.enumerate(Mode::Action, next, env, &mut |a, _| {
            whole.push(a.clone());
            true
        })
        .map_err(|st| format!("`Next`: {}", st.0))?;
        Some(whole)
    } else {
        None
    };
    // The state itself, to tell a step that returns to it.
    let here = canon(vars, env);
    // ======== the successors generated along the way ========
    let mut cache: Vec<Option<Vec<Assignment>>> = vec![None; acts.len()];
    let mut generate = |ids: &[usize],
                        cache: &mut Vec<Option<Vec<Assignment>>>|
     -> Result<Vec<Assignment>, String> {
        let mut out: Vec<Assignment> = Vec::new();
        for &i in ids {
            if let Some(c) = &cache[i] {
                out.extend(c.iter().cloned());
                continue;
            }
            let mine = successors_from(succ, acts.get(i), env)?;
            out.extend(mine.iter().cloned());
            cache[i] = Some(mine);
        }
        Ok(out)
    };
    let mut taken: Option<(Vec<usize>, Vec<Assignment>)> = None;
    for cand in candidates(&enabled, acts) {
        // A candidate covering everything enabled is no reduction.
        if cand.len() == enabled.len() {
            continue;
        }
        let rest: Vec<usize> = enabled
            .iter()
            .copied()
            .filter(|i| !cand.contains(i))
            .collect();
        // A proper ample set changes nothing the checked predicates read:
        // its actions are invisible to them, and independent of the rest.
        if !cand
            .iter()
            .all(|&i| !acts.visible(i) && rest.iter().all(|&j| acts.independent(i, j)))
        {
            continue;
        }
        generate(&cand, &mut cache)?;
        // The actions with a successor other than the state, and the ones
        // whose every successor is the state.
        let (moving, loops): (Vec<usize>, Vec<usize>) = cand.iter().copied().partition(|&i| {
            cache[i]
                .as_ref()
                .is_some_and(|c| c.iter().any(|a| canon(vars, a) != here))
        });
        if moving.is_empty() {
            continue;
        }
        // A self-loop leaves the ample set only when each action that stays
        // is independent of it: it is one of the rest then, and the theorem
        // asks that of every pair across the line. Actions of one process
        // are taken together without being independent of each other.
        let apart = moving
            .iter()
            .all(|&i| loops.iter().all(|&j| acts.independent(i, j)));
        let live: Vec<usize> = if apart {
            moving
        } else {
            cand.iter()
                .copied()
                .filter(|&i| cache[i].as_ref().is_some_and(|c| !c.is_empty()))
                .collect()
        };
        if !live.is_empty() {
            let generated = generate(&live, &mut cache)?;
            taken = Some((live, generated));
            break;
        }
    }
    let out = match taken {
        Some((ample, generated)) => {
            let postponed: Vec<usize> = enabled
                .iter()
                .copied()
                .filter(|i| !ample.contains(i))
                .collect();
            (generated, Some(Reduced { ample, postponed }))
        }
        None => (generate(&enabled, &mut cache)?, None),
    };
    // ======== the audit: what the reduction rests on ========
    if let Some(whole) = whole {
        let all = generate(&(0..acts.len()).collect::<Vec<_>>(), &mut cache)?;
        let split = |a: &[Assignment]| -> HashSet<Vec<Value>> {
            a.iter().map(|s| canon(vars, s)).collect()
        };
        if split(&all) != split(&whole) {
            return Err(format!(
                "the audit failed from state {s}: the actions' successors are not `Next`'s \
                 ({} against {})",
                all.len(),
                whole.len()
            ));
        }
        if let Some(r) = &out.1 {
            audit_reduction(s, vars, succ, acts, r, &cache)?;
        }
    }
    Ok(out)
}

/// The states of the reduced graph that close a cycle and were not expanded
/// whole, as their rows: every source of a back edge of a depth-first forest
/// of the graph that an ample set expanded. Every cycle holds a back edge,
/// so once each of these is expanded whole no cycle is without such a state.
///
/// A state an ample set expanded whose successors were all left out by a
/// `CONSTRAINT` has no edges and closes nothing.
fn cycle_closures(ex: &Explored) -> Vec<Box<[u32]>> {
    let Some(out) = &ex.out else {
        return Vec::new();
    };
    // 0: unseen, 1: on the depth-first stack, 2: done.
    let mut color = vec![0u8; ex.rows.len()];
    let mut shut: Vec<Box<[u32]>> = Vec::new();
    let mut seen: HashSet<usize> = HashSet::default();
    for root in 0..ex.rows.len() {
        if color[root] != 0 {
            continue;
        }
        let mut stack: Vec<(usize, usize)> = vec![(root, 0)];
        color[root] = 1;
        while let Some(&mut (u, ref mut at)) = stack.last_mut() {
            if let Some(&v) = out.list(u).get(*at) {
                let v = v as usize;
                *at += 1;
                match color[v] {
                    // A back edge, a self-loop included.
                    1 => {
                        if !ex.whole[u] && seen.insert(u) {
                            shut.push(ex.rows.row(u).into());
                        }
                    }
                    0 => {
                        color[v] = 1;
                        stack.push((v, 0));
                    }
                    _ => {}
                }
            } else {
                color[u] = 2;
                stack.pop();
            }
        }
    }
    shut
}

/// Check, on the concrete successors, the two claims a reduction rests on:
/// for every action taken and every action postponed, that they commute –
/// each successor of the one and each successor of the other have a common
/// successor – and that neither disables the other.
fn audit_reduction(
    s: u32,
    vars: &[Name],
    succ: &mut Gen,
    acts: &Actions,
    r: &Reduced,
    cache: &[Option<Vec<Assignment>>],
) -> Result<(), String> {
    let of = |i: usize| cache[i].clone().unwrap_or_default();
    for &alpha in &r.ample {
        for &beta in &r.postponed {
            for s1 in of(alpha) {
                if !enabled_from(succ, acts.get(beta), &mut s1.clone())? {
                    return Err(format!(
                        "the independence audit failed from state {s}: `{}` is disabled after \
                         a step of `{}`",
                        acts.get(beta).describe(),
                        acts.get(alpha).describe()
                    ));
                }
                let after: HashSet<Vec<Value>> =
                    successors_from(succ, acts.get(beta), &mut s1.clone())?
                        .iter()
                        .map(|s| canon(vars, s))
                        .collect();
                for s2 in of(beta) {
                    if !enabled_from(succ, acts.get(alpha), &mut s2.clone())? {
                        return Err(format!(
                            "the independence audit failed from state {s}: `{}` is disabled \
                             after a step of `{}`",
                            acts.get(alpha).describe(),
                            acts.get(beta).describe()
                        ));
                    }
                    let meets = successors_from(succ, acts.get(alpha), &mut s2.clone())?
                        .iter()
                        .any(|s| after.contains(&canon(vars, s)));
                    if !meets {
                        return Err(format!(
                            "the independence audit failed from state {s}: a step of `{}` \
                             and a step of `{}` have no common successor",
                            acts.get(alpha).describe(),
                            acts.get(beta).describe()
                        ));
                    }
                }
            }
        }
    }
    Ok(())
}

/// A property's safety conjunct fails at the end of `states` – a `[]P` in
/// its last state, a `[][A]_v` on its last step – and the path is reported
/// as it is: an implied invariant or an implied action, which TLC checks on
/// every state and step and reports where it fails, whatever fairness the
/// specification states. The path is checked on its own as a loop closed at
/// its last state is ([`verify_path`]), the property false at the first
/// position; the fairness of that loop is not what is claimed.
pub(super) fn implied(
    spec: &Spec,
    name: &str,
    prop: &Temporal,
    states: Vec<State>,
    step: bool,
) -> Result<Verdict, String> {
    let cycle_at = states.len().saturating_sub(1);
    let trace = Trace { states };
    verify_path(spec, prop, &trace, cycle_at)
        .map_err(|why| format!("`{name}`: a candidate trace does not verify: {why}"))?;
    Ok(Verdict::Safety {
        name: name.to_string(),
        trace,
        step,
    })
}

/// The explored states as `--prove`'s graph: every successor an edge, and
/// every state a stuttering step to itself – `[Next]_vars` allows one
/// everywhere, which is what a liveness property without fairness is
/// usually violated by.
fn to_graph(ex: Explored, vars: Vec<Name>) -> Result<Graph, String> {
    let Explored {
        tables,
        rows,
        index,
        parent,
        whole,
        initial,
        out,
        disk,
        echo,
    } = ex;
    // What found the states is done with, before the graph is built: the
    // index and the parents, the echo, and the disk's files with them.
    drop((index, parent, whole, echo, disk));
    let tables = tables.into_iter().map(|t| t.values.into_values()).collect();
    let n = rows.len();
    let mut edges: Vec<(u32, u32)> = Vec::new();
    let mut starts: Vec<u32> = vec![0; n + 1];
    if let Some(out) = &out {
        edges.reserve_exact(out.total() + n);
        for s in 0..n {
            let from = edges.len();
            let s32 = u32::try_from(s).map_err(|_| "more than 2^32 states".to_string())?;
            for &t in out.list(s).iter().chain([&s32]) {
                if !edges[from..].iter().any(|&(_, x)| x == t) {
                    edges.push((s32, t));
                }
            }
            starts[s + 1] = u32::try_from(edges.len())
                .map_err(|_| "the graph has more than 2^32 edges".to_string())?;
        }
    }
    Ok(Graph {
        states: States::Collapsed(Collapsed { vars, tables, rows }),
        initial: initial.iter().map(|&i| i as usize).collect(),
        edges,
        out: Out::Ranges(starts),
        ..Graph::default()
    })
}

/// `ENABLED <A>_v` at `env`: one successor of the instance's step.
fn enabled(succ: &mut Gen, inst: &Instance, env: &State) -> Result<bool, String> {
    let mut env = env.clone();
    for (name, value) in &inst.bindings {
        env.insert(name.clone(), value.clone());
    }
    let mut found = false;
    succ.enumerate(Mode::Action, &inst.step, &mut env, &mut |_, _| {
        found = true;
        false
    })
    .map_err(|s| format!("`ENABLED` of `{}`: {}", inst.rendered, s.0))?;
    Ok(found)
}

/// The fairness facts of the graph, exactly: assumed by the evaluator,
/// enabled by enumerating the step's successors, taken by the evaluator.
///
/// State by state, each state's environment built once and each edge's
/// target's once, for every instance: no environment of every state is
/// held at once. A step is taken on an edge only where it is enabled –
/// the edge's target is a successor of it – so where the enumeration finds
/// none, no edge out of the state is evaluated.
fn fairness_facts(
    instances: &[Instance],
    graph: &Graph,
    succ: &mut Gen,
) -> Result<Vec<Facts>, String> {
    let n = graph.states.len();
    let consts: Constants = HashMap::default();
    let ones: Vec<[Instance; 1]> = instances.iter().map(|i| [i.clone()]).collect();
    let mut out: Vec<Facts> = instances
        .iter()
        .map(|inst| Facts {
            kind: inst.kind,
            assumed: Bits::default(),
            enabled: Bits::default(),
            taken: Bits::zeros(graph.edges.len()),
        })
        .collect();
    let mut envs = Envs::new(graph, &consts);
    for s in 0..n {
        let env = envs.get(s);
        for ((inst, one), facts) in instances.iter().zip(&ones).zip(&mut out) {
            let a = crate::fairness::assumed(one, &env)?[0];
            facts.assumed.push(a);
            facts.enabled.push(a && enabled(succ, inst, &env)?);
        }
        if !out.iter().any(|f| f.enabled[s]) {
            continue;
        }
        for e in graph.out(s) {
            let to = envs.get(graph.ends(e).1);
            for (one, facts) in ones.iter().zip(&mut out) {
                if facts.enabled[s] && crate::fairness::taken_on(one, &env, &to)?[0] {
                    facts.taken.set(e);
                }
            }
        }
    }
    Ok(out)
}

/// A lasso or a path the search found, checked on its own: `Init` in the
/// first state, every step a successor (or a stutter, or the closing step
/// of a loop at `cycle_at`), and the property false at the first position
/// by the lasso semantics of that loop. The states, stripped of what is
/// not a variable of the specification.
fn verify_path(
    spec: &Spec,
    prop: &Temporal,
    trace: &Trace,
    cycle_at: usize,
) -> Result<Vec<State>, String> {
    let strip = |s: &State| -> State {
        s.iter()
            .filter(|(k, _)| spec.var_set.contains(*k))
            .map(|(k, v)| (k.clone(), v.clone()))
            .collect()
    };
    let states: Vec<State> = trace.states.iter().map(strip).collect();
    let Some(first) = states.first() else {
        return Err("an empty lasso".into());
    };
    let mut ev = Evaluator::new().with_max_depth(100_000);
    let mut env = first.clone();
    if !holds(&mut ev, &spec.init, &mut env, None, &spec.var_set, "`Init`")? {
        return Err("`Init` does not hold in its first state".into());
    }
    let n = states.len();
    for i in 0..n {
        let from = &states[i];
        let to = if i + 1 < n {
            &states[i + 1]
        } else {
            &states[cycle_at]
        };
        if from == to {
            continue;
        }
        let mut env = from.clone();
        let mut to = to.clone();
        if !holds(
            &mut ev,
            &spec.next,
            &mut env,
            Some(&mut to),
            &spec.var_set,
            "`Next`",
        )? {
            return Err(format!("step {i} is not a step of `Next`"));
        }
    }
    if crate::bmc::prove::lasso_value(prop, &states, cycle_at, 0).map_err(|e| match e {
        Stop::Unknown(w) => w,
        Stop::Setup(s) => s.to_string(),
    })? {
        return Err("the property holds of the lasso".into());
    }
    Ok(states)
}

/// A lasso the search found, checked on its own ([`verify_path`]) and the
/// fairness met on its cycle: the specification's own clauses, and the
/// ones the property assumes in its antecedent (`instances`).
fn verify_lasso(
    spec: &Spec,
    prop: &Temporal,
    trace: &Trace,
    cycle_at: usize,
    succ: &mut Gen,
    instances: &[Instance],
) -> Result<(), String> {
    let states = verify_path(spec, prop, trace, cycle_at)?;
    let cycle: Vec<State> = states[cycle_at..].to_vec();
    let mut all: Vec<Instance> = spec.fairness.clone();
    all.extend(instances.iter().cloned());
    match crate::fairness::examine(&all, &cycle, |i, st| enabled(succ, &all[i], st))? {
        crate::fairness::Verdict::Satisfied => Ok(()),
        crate::fairness::Verdict::Violated { why, .. } => {
            Err(format!("the lasso is not fair: {why}"))
        }
    }
}

/// Where two readings of the graph's fairness facts first differ, for the
/// `NIXIE_TLA_DEBUG_FACTS` check: the instance, the state or the edge, and
/// both readings of it. `None` where they agree.
fn facts_differ(pass: &[Facts], threads: &[Facts], graph: &Graph) -> Option<String> {
    let show = |x: Option<bool>| x.map_or_else(|| "-".to_string(), |b| b.to_string());
    let mut why = Vec::new();
    for (i, (p, t)) in pass.iter().zip(threads).enumerate() {
        for s in 0..graph.states.len() {
            if p.assumed.get(s) != t.assumed.get(s) || p.enabled.get(s) != t.enabled.get(s) {
                why.push(format!(
                    "instance {i}, state {s}: assumed {} / {}, enabled {} / {}",
                    show(p.assumed.get(s)),
                    show(t.assumed.get(s)),
                    show(p.enabled.get(s)),
                    show(t.enabled.get(s))
                ));
            }
        }
        for (e, _) in graph.edges.iter().enumerate() {
            if p.taken.get(e) != t.taken.get(e) {
                let (s, to) = graph.ends(e);
                why.push(format!(
                    "instance {i}, edge {e} ({s} -> {to}): taken {} / {}",
                    show(p.taken.get(e)),
                    show(t.taken.get(e))
                ));
            }
        }
        if !why.is_empty() {
            break;
        }
    }
    (!why.is_empty()).then(|| why.iter().take(8).cloned().collect::<Vec<_>>().join("; "))
}

#[cfg(test)]
mod tests {
    use super::{Disk, Explored, Projections, Spec, SpecRoles};
    use nixie_tla_syntax::RoleSource;

    /// A full disk is named by the spill: the error says the disk is full
    /// and where, and nothing of the record moved – the chunks stay until
    /// the disk has them.
    #[test]
    fn a_full_disk_is_named_by_the_spill() {
        let src = "---- MODULE One ----\nVARIABLE x\nInit == x = 0\nNext == x' = x + 1\nInv == x >= \
                   0\nSpec == Init /\\ [][Next]_x\n====\n";
        let spec = nixie_tla_syntax::LoadedSpec::single(
            nixie_tla_syntax::parse_file(src).expect("parses"),
        );
        let module = spec.root_module().expect("a root module");
        let roles = SpecRoles {
            init: vec![RoleSource::Name {
                name: "Init".to_string(),
                home: module,
                through: Vec::new(),
            }],
            next: RoleSource::Name {
                name: "Next".to_string(),
                home: module,
                through: Vec::new(),
            },
            inv: &[],
            constraints: &[],
            subscript: None,
        };
        let config = nixie_tla_syntax::parse_config("SPECIFICATION Spec").expect("config parses");
        let prepared = Spec::prepare(
            &spec,
            module,
            &roles,
            &["Inv".to_string()],
            &[],
            &[],
            &config,
        )
        .expect("prepares");
        assert_eq!(prepared.invariant_reads, vec![Some(vec![0])]);
        let dir = tempfile::tempdir().expect("a scratch directory");
        // Two records of eight bytes fit; a chunk's sixty-four do not.
        let disk = Disk::new(dir.path(), 1).expect("the disk").with_ceiling(16);
        let mut ex = Explored::new(1, false, Explored::boxed(disk));
        let mut memo = vec![Projections::default()];
        let push = |ex: &mut Explored, memo: &mut Projections, i: u32| {
            let env: nixie_tla::Env = [(
                nixie_tla::kera::Name::from("x"),
                nixie_tla::Value::Int(i128::from(i)),
            )]
            .into_iter()
            .collect();
            let row = ex.row(&prepared.vars, &env).expect("a row");
            ex.push(i, &row, i.wrapping_sub(1));
            memo.keep(i, &[0], |j| ex.rows.row(j as usize));
        };
        for i in 0..200u32 {
            push(&mut ex, &mut memo[0], i);
        }
        let e = ex
            .spill(1, &mut memo, &prepared)
            .expect_err("the disk is full");
        assert!(e.starts_with("the disk is full: "), "{e}");
        assert!(e.contains(&dir.path().display().to_string()), "{e}");
        assert_eq!(
            (ex.rows.base(), ex.rows.len(), ex.parent.len()),
            (0, 200, 200)
        );
        assert!(memo[0].holds(&[7], &[0], |j| ex.rows.row(j as usize)));
        // A wider ceiling: the chunk goes, and the memo forgets it.
        let dir = tempfile::tempdir().expect("a scratch directory");
        let disk = Disk::new(dir.path(), 1)
            .expect("the disk")
            .with_ceiling(1 << 20);
        let mut ex = Explored::new(1, false, Explored::boxed(disk));
        let mut memo = vec![Projections::default()];
        for i in 0..200u32 {
            push(&mut ex, &mut memo[0], i);
        }
        assert_eq!(ex.chunks_to_fit(200, usize::MAX), 0, "nothing needs to go");
        assert_eq!(ex.chunks_to_fit(200, ex.held() - 10), 1);
        assert_eq!(ex.chunks_to_leave(200, 100), 2);
        assert_eq!(ex.chunks_to_leave(200, 8), 3);
        assert_eq!(
            ex.spill(3, &mut memo, &prepared).expect("the spill writes"),
            192
        );
        assert_eq!(
            (ex.rows.base(), ex.rows.len(), ex.parent.len()),
            (192, 200, 8)
        );
        assert_eq!(ex.disk_bytes(), 192 * 8);
        assert!(!memo[0].holds(&[7], &[0], |j| ex.rows.row(j as usize)));
        assert!(memo[0].holds(&[195], &[0], |j| ex.rows.row(j as usize)));
        // The states on the disk are read back by their numbers, with their
        // parents, and the index knows the rest alone.
        let five = ex.state(&prepared.vars, 5).expect("reads");
        assert_eq!(
            five.get(&nixie_tla::kera::Name::from("x")),
            Some(&nixie_tla::Value::Int(5))
        );
        assert_eq!(ex.parent_of(5).expect("reads"), 4);
        assert_eq!(ex.parent_of(0).expect("reads"), u32::MAX);
        assert!(ex.index.find(&ex.rows, &[5]).is_none());
        assert_eq!(ex.index.find(&ex.rows, &[195]), Some(195));
        assert_eq!(ex.path(&prepared.vars, 196).expect("reads").len(), 197);
        drop(ex);
        assert_eq!(
            std::fs::read_dir(dir.path())
                .map(|d| d.count())
                .unwrap_or(0),
            0
        );
    }
}
