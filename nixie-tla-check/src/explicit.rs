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
//! are checked. A temporal property is decided on the full state graph by
//! the unbounded search of `--prove` (issue #48): a fair lasso that
//! violates it, verified on its own before it is reported, or a proof that
//! none exists.
//!
//! `NoError` is therefore a **proof** for the configuration, as TLC's is:
//! the reachable states were exhausted. What it rests on is the evaluator
//! ([`nixie_tla::Evaluator`]) and this enumeration – not the solver. A
//! budget's end is `Unknown`, never a verdict, and an action that does not
//! determine its successor is refused by name, as TLC refuses it.
//!
//! # What it does not do (yet)
//!
//! The values are `nixie_tla::Value`s – trees, cloned freely – and the
//! search is one thread. TLC fingerprints states and runs many workers.
//! `CHOOSE` is the evaluator's: the least satisfying member in `Value`'s
//! order, which is one legitimate fixed choice and not necessarily TLC's.

pub(crate) mod successors;

use crate::bmc::prove::{Collapsed, Constants, Envs, Facts, Graph, States, Stop};
use crate::bmc::{InvariantKind, SetupError, SpecRoles};
use crate::fairness::Instance;
use crate::trace::{State, Trace};
use nixie_tla::{Evaluator, Kera, KeraRef, Lowerer, Temporal, Value};
use nixie_tla_syntax::{LoadedSpec, Module, TlcConfig, UnitKind};
use rustc_hash::FxHashMap;
use std::collections::{HashMap, HashSet};
use std::rc::Rc;
use successors::{Gen, Mode};

/// A specification lowered for the explicit-state engine.
pub struct Spec {
    /// The state variables, sorted: the order a state's values are kept in.
    vars: Vec<String>,
    var_set: Rc<HashSet<String>>,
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
    state_constraints: Vec<KeraRef>,
    action_constraints: Vec<KeraRef>,
    recursive: Rc<HashMap<String, nixie_tla::kera::RecDef>>,
    /// What of the configuration was read and not acted on, said out loud.
    pub notes: Vec<String>,
}

/// A temporal property taken apart for the search: TLC's reading of a
/// property, which checks its safety part as an invariant and an "implied
/// action" on every transition, and only the rest on the graph.
#[derive(Debug, Clone)]
struct Split {
    /// The `P` of each `[]P` conjunct: read in every state.
    states: Vec<KeraRef>,
    /// The `[A]_v` of each `[][A]_v` conjunct: read on every step.
    steps: Vec<KeraRef>,
    /// The other conjuncts, for the graph search.
    rest: Option<Temporal>,
}

/// Take a property apart into its safety conjuncts and the rest.
fn split_property(prop: &Temporal) -> Split {
    let mut out = Split {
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
                Temporal::Node(k) if crate::bmc::mentions_prime(k) => out.steps.push(Rc::clone(k)),
                Temporal::Node(k) => out.states.push(Rc::clone(k)),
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
}

impl Default for Options {
    fn default() -> Self {
        Self {
            check_deadlock: true,
            max_states: 50_000_000,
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
}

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
    /// Lower `roles`, the invariants and the temporal properties under
    /// `config`, with recursive operators called rather than inlined.
    ///
    /// # Errors
    ///
    /// A role, invariant or property that does not lower, a level that is
    /// wrong for its role, a `<-` replacement that names nothing, or an
    /// `ASSUME` that evaluates to `FALSE`.
    #[allow(clippy::too_many_lines)]
    pub fn prepare<'a>(
        spec: &'a LoadedSpec,
        root: &'a Module,
        roles: &SpecRoles<'a>,
        invariants: &[String],
        properties: &[String],
        fairness: &[nixie_tla_syntax::FairnessClause<'_>],
        config: &TlcConfig,
    ) -> Result<Self, SetupError> {
        let mut low = Lowerer::new()
            .with_recursive_calls()
            .with_enabled()
            .with_let_bindings();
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
        let reports = nixie_tla_syntax::check_spec(spec);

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
        let next = crate::bmc::lower_role(&mut low, spec, root, &roles.next)?;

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
        let mut props = Vec::new();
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
            let tree = low
                .lower_temporal(def.module, def.body, home)
                .map_err(|e| SetupError::Lower {
                    name: name.clone(),
                    why: e.to_string(),
                })?;
            props.push((name.clone(), tree));
        }
        let instances = if props.is_empty() || fairness.is_empty() {
            Vec::new()
        } else {
            crate::fairness::lower(fairness, &mut low, root).map_err(|why| SetupError::Lower {
                name: "the specification's fairness".into(),
                why,
            })?
        };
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
        let recursive = Rc::new(recursive);
        {
            let _scope = nixie_tla::RecursiveScope::enter(Rc::clone(&recursive));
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
        let mut vars = crate::bmc::all_state_variables(spec);
        vars.sort();
        let var_set = Rc::new(vars.iter().cloned().collect::<HashSet<_>>());
        Ok(Self {
            vars,
            var_set,
            init,
            next,
            invariants: invs,
            action_invariants: action_invs,
            split: props.iter().map(|(_, p)| split_property(p)).collect(),
            properties: props,
            fairness: instances,
            state_constraints,
            action_constraints,
            recursive,
            notes,
        })
    }

    /// The state variables, in the order states are kept in.
    #[must_use]
    pub fn variables(&self) -> &[String] {
        &self.vars
    }
}

/// Whether a term mentions `'` other than inside `ENABLED`: `ENABLED A` is
/// a state predicate whatever `A` primes, so an invariant built of it is a
/// state invariant.
fn primed_outside_enabled(term: &KeraRef) -> bool {
    let mut seen: HashSet<*const Kera> = HashSet::new();
    let mut stack = vec![term];
    while let Some(t) = stack.pop() {
        if !seen.insert(Rc::as_ptr(t)) {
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
#[derive(Default)]
struct Table {
    index: FxHashMap<Rc<Value>, u32>,
    values: Vec<Rc<Value>>,
}

impl Table {
    fn intern(&mut self, v: &Value) -> Result<u32, String> {
        if let Some(&i) = self.index.get(v) {
            return Ok(i);
        }
        let i = u32::try_from(self.values.len())
            .map_err(|_| "more than 2^32 values of one variable".to_string())?;
        let v = Rc::new(v.clone());
        self.index.insert(Rc::clone(&v), i);
        self.values.push(v);
        Ok(i)
    }
}

/// The search's own record of what it found: the states collapsed (see
/// [`States`]), a row of value indices each.
struct Explored {
    tables: Vec<Table>,
    rows: Vec<Rc<[u32]>>,
    index: FxHashMap<Rc<[u32]>, u32>,
    /// The state each was first reached from; `u32::MAX` for an initial one.
    parent: Vec<u32>,
    initial: Vec<u32>,
    /// Successors, kept only when a temporal property needs the graph.
    out: Option<Vec<Vec<u32>>>,
}

impl Explored {
    fn env(&self, vars: &[String], i: u32) -> HashMap<String, Value> {
        vars.iter()
            .zip(self.rows[i as usize].iter())
            .zip(&self.tables)
            .map(|((name, &ix), t)| (name.clone(), Value::clone(&t.values[ix as usize])))
            .collect()
    }

    /// The row of a complete assignment, its values interned.
    fn row(&mut self, vars: &[String], a: &HashMap<String, Value>) -> Result<Rc<[u32]>, String> {
        let mut row = Vec::with_capacity(vars.len());
        for (v, table) in vars.iter().zip(&mut self.tables) {
            let Some(x) = a.get(v) else {
                return Err(format!(
                    "internal: `{v}` missing from a complete assignment"
                ));
            };
            row.push(table.intern(x)?);
        }
        Ok(row.into())
    }

    /// The shortest path the search took to state `i`.
    fn path(&self, vars: &[String], i: u32) -> Vec<State> {
        let mut at = i;
        let mut rev = vec![self.env(vars, at)];
        while self.parent[at as usize] != u32::MAX {
            at = self.parent[at as usize];
            rev.push(self.env(vars, at));
        }
        rev.reverse();
        rev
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

/// Run the check.
#[must_use]
pub fn check(spec: &Spec, opts: &Options, stats: &mut Stats) -> Verdict {
    let _scope = nixie_tla::RecursiveScope::enter(Rc::clone(&spec.recursive));
    // The constant definitions, evaluated once for the run.
    let _ground = nixie_tla::GroundScope::enter();
    // `ENABLED A`, wherever it is evaluated during the run: one successor
    // of `A` from the state, by the same enumeration `Next` gets.
    let vars = Rc::clone(&spec.var_set);
    let _enabled = nixie_tla::EnabledScope::enter(Rc::new(move |a, env| {
        let mut succ = Gen::new(Rc::clone(&vars));
        let mut env = env.clone();
        let mut found = false;
        succ.enumerate(Mode::Action, a, &mut env, &mut |_| {
            found = true;
            false
        })
        .map_err(|s| format!("`ENABLED`: {}", s.0))?;
        Ok(found)
    }));
    match check_inner(spec, opts, stats) {
        Ok(v) => v,
        Err(why) => Verdict::Unknown(why),
    }
}

fn holds(
    ev: &mut Evaluator,
    t: &KeraRef,
    env: &mut HashMap<String, Value>,
    next: Option<&mut HashMap<String, Value>>,
    vars: &Rc<HashSet<String>>,
    what: &str,
) -> Result<bool, String> {
    match ev.eval_in(t, env, next, vars) {
        Ok(Value::Bool(b)) => Ok(b),
        Ok(other) => Err(format!("{what} is {}, not a boolean", other.kind())),
        Err(e) => Err(format!("{what} could not be evaluated: {e}")),
    }
}

#[allow(clippy::too_many_lines)]
fn check_inner(spec: &Spec, opts: &Options, stats: &mut Stats) -> Result<Verdict, String> {
    let vars = &spec.vars;
    let mut succ = Gen::new(Rc::clone(&spec.var_set));
    // Two evaluators, each keeping recursive calls' values for one state:
    // `ev` for a new state's invariants, `ev_step` for the steps out of the
    // state being expanded. One would mix the two states' values.
    let mut ev = Evaluator::new().with_max_depth(100_000);
    ev.set_call_memo(true);
    let mut ev_step = Evaluator::new().with_max_depth(100_000);
    ev_step.set_call_memo(true);
    // A property's safety conjuncts are read on every state and step. A
    // failure is a counterexample only when nothing restricts the
    // behaviours: the path to it, then stuttering, is a behaviour of the
    // specification – but under fairness that edge may lie on no fair
    // behaviour (a specification need not be machine closed), so there the
    // whole property goes to the graph search, which is exact. One that
    // never fails is proved outright: every step of every behaviour is an
    // edge of the graph or a stutter.
    let fair = !spec.fairness.is_empty();
    let mut failed = vec![false; spec.properties.len()];
    let want_graph = spec
        .split
        .iter()
        .any(|sp| sp.rest.is_some() || (fair && !(sp.states.is_empty() && sp.steps.is_empty())));
    let mut ex = Explored {
        tables: vars.iter().map(|_| Table::default()).collect(),
        rows: Vec::new(),
        index: FxHashMap::default(),
        parent: Vec::new(),
        initial: Vec::new(),
        out: want_graph.then(Vec::new),
    };

    // A new state: interned, constrained, checked.
    let admit = |ex: &mut Explored,
                 ev: &mut Evaluator,
                 failed: &mut [bool],
                 succ: &mut Gen,
                 a: &HashMap<String, Value>,
                 parent: u32|
     -> Result<Admit, String> {
        let row = ex.row(vars, a)?;
        if let Some(&i) = ex.index.get(&row) {
            return Ok(Admit::Known(i));
        }
        let mut env: HashMap<String, Value> = vars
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
            return Err(format!(
                "the state space exceeds the budget of {} distinct states",
                opts.max_states
            ));
        }
        ex.index.insert(Rc::clone(&row), i);
        ex.rows.push(row);
        ex.parent.push(parent);
        if let Some(out) = ex.out.as_mut() {
            out.push(Vec::new());
        }
        for (name, inv) in &spec.invariants {
            if !holds(ev, inv, &mut env, None, &spec.var_set, &format!("`{name}`"))? {
                return Ok(Admit::Violation(Verdict::Invariant {
                    name: name.clone(),
                    trace: Trace {
                        states: ex.path(vars, i),
                    },
                }));
            }
        }
        for (k, ((name, prop), sp)) in spec.properties.iter().zip(&spec.split).enumerate() {
            if failed[k] {
                continue;
            }
            for p in &sp.states {
                if !holds(ev, p, &mut env, None, &spec.var_set, &format!("`{name}`"))? {
                    if fair {
                        failed[k] = true;
                        break;
                    }
                    let states = ex.path(vars, i);
                    return stuttered(spec, name, prop, states, succ).map(Admit::Violation);
                }
            }
        }
        Ok(Admit::Fresh(i))
    };

    // ======== the initial states ========
    let mut inits: Vec<HashMap<String, Value>> = Vec::new();
    {
        let mut env = HashMap::new();
        succ.enumerate(Mode::Init, &spec.init, &mut env, &mut |a| {
            inits.push(a.clone());
            true
        })
        .map_err(|s| format!("`Init`: {}", s.0))?;
    }
    let mut frontier: Vec<u32> = Vec::new();
    for a in &inits {
        stats.generated += 1;
        match admit(&mut ex, &mut ev, &mut failed, &mut succ, a, u32::MAX)? {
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
    while !frontier.is_empty() {
        let mut deeper: Vec<u32> = Vec::new();
        for &s in &frontier {
            let mut env = ex.env(vars, s);
            let mut succs: Vec<HashMap<String, Value>> = Vec::new();
            succ.enumerate(Mode::Action, &spec.next, &mut env, &mut |a| {
                succs.push(a.clone());
                true
            })
            .map_err(|st| format!("`Next`, from a state at depth {}: {}", stats.depth, st.0))?;
            if succs.is_empty() && opts.check_deadlock {
                stats.states = ex.rows.len();
                return Ok(Verdict::Deadlock {
                    trace: Trace {
                        states: ex.path(vars, s),
                    },
                });
            }
            // The action constraints and invariants below read state `s`.
            ev_step.forget_calls();
            let mut seen_here: HashSet<u32> = HashSet::new();
            for a in &mut succs {
                stats.generated += 1;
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
                        let mut states = ex.path(vars, s);
                        states.push(a.clone());
                        stats.states = ex.rows.len();
                        return Ok(Verdict::ActionInvariant {
                            name: name.clone(),
                            trace: Trace { states },
                        });
                    }
                }
                let (t, fresh) = match admit(&mut ex, &mut ev, &mut failed, &mut succ, a, s)? {
                    Admit::Fresh(t) => (t, true),
                    Admit::Known(t) => (t, false),
                    Admit::Excluded => continue,
                    Admit::Violation(v) => {
                        stats.states = ex.rows.len();
                        return Ok(v);
                    }
                };
                // The properties' `[A]_v` on this step: an edge of the graph,
                // its target in the model.
                for (k, ((name, prop), sp)) in spec.properties.iter().zip(&spec.split).enumerate() {
                    if failed[k] {
                        continue;
                    }
                    for p in &sp.steps {
                        if !holds(
                            &mut ev_step,
                            p,
                            &mut env,
                            Some(a),
                            &spec.var_set,
                            &format!("`{name}`"),
                        )? {
                            if fair {
                                failed[k] = true;
                                break;
                            }
                            let mut states = ex.path(vars, s);
                            states.push(ex.env(vars, t));
                            stats.states = ex.rows.len();
                            return stuttered(spec, name, prop, states, &mut succ);
                        }
                    }
                }
                if fresh {
                    deeper.push(t);
                }
                if let Some(out) = ex.out.as_mut()
                    && seen_here.insert(t)
                {
                    out[s as usize].push(t);
                }
            }
        }
        if !deeper.is_empty() {
            stats.depth += 1;
        }
        frontier = deeper;
    }
    stats.states = ex.rows.len();

    // ======== the temporal properties, on the full graph ========
    let mut proved = Vec::new();
    if want_graph {
        // The search's record is not needed past this point: the graph is
        // its copy.
        let graph = to_graph(ex, vars.clone());
        let consts: Constants = HashMap::new();
        let facts = fairness_facts(spec, &graph, &mut succ)?;
        for ((name, whole), (sp, &fails)) in
            spec.properties.iter().zip(spec.split.iter().zip(&failed))
        {
            // What the search did not settle: the whole property where a
            // safety conjunct failed (under fairness), else the rest.
            let prop = if fails {
                whole
            } else if let Some(rest) = &sp.rest {
                rest
            } else {
                proved.push(name.clone());
                continue;
            };
            let mut pstats = None;
            let mut sstats = None;
            let walked =
                crate::bmc::prove::search(&graph, &facts, prop, &consts, &mut pstats, &mut sstats)
                    .map_err(|e| match e {
                        Stop::Unknown(w) => format!("`{name}`: {w}"),
                        Stop::Setup(s) => format!("`{name}`: {s}"),
                    })?;
            let Some(walk) = walked else {
                proved.push(name.clone());
                continue;
            };
            let trace = crate::bmc::prove::explicit_trace(&graph, &walk, &consts);
            verify_lasso(spec, prop, &trace, walk.cycle_at, &mut succ)
                .map_err(|why| format!("`{name}`: a candidate lasso does not verify: {why}"))?;
            return Ok(Verdict::Property {
                name: name.clone(),
                trace,
                cycle_at: walk.cycle_at,
            });
        }
    }
    if !want_graph {
        proved = spec.properties.iter().map(|(n, _)| n.clone()).collect();
    }
    Ok(Verdict::NoError { proved })
}

/// A property's safety conjunct fails at the end of `states` (in its last
/// state, or on its last step), and nothing restricts the behaviours: the
/// path, then stuttering forever, is a behaviour of the specification that
/// violates it – a lasso closed at the last state, verified like any other.
fn stuttered(
    spec: &Spec,
    name: &str,
    prop: &Temporal,
    states: Vec<State>,
    succ: &mut Gen,
) -> Result<Verdict, String> {
    let cycle_at = states.len().saturating_sub(1);
    let trace = Trace { states };
    verify_lasso(spec, prop, &trace, cycle_at, succ)
        .map_err(|why| format!("`{name}`: a candidate lasso does not verify: {why}"))?;
    Ok(Verdict::Property {
        name: name.to_string(),
        trace,
        cycle_at,
    })
}

/// The explored states as `--prove`'s graph: every successor an edge, and
/// every state a stuttering step to itself – `[Next]_vars` allows one
/// everywhere, which is what a liveness property without fairness is
/// usually violated by.
fn to_graph(ex: Explored, vars: Vec<String>) -> Graph {
    let mut g = Graph {
        out: vec![Vec::new(); ex.rows.len()],
        ..Graph::default()
    };
    g.states = States::Collapsed(Collapsed {
        vars,
        tables: ex.tables.into_iter().map(|t| t.values).collect(),
        rows: ex.rows,
    });
    g.initial = ex.initial.iter().map(|&i| i as usize).collect();
    if let Some(out) = &ex.out {
        for (s, ts) in out.iter().enumerate() {
            for &t in ts {
                g.edge(s, t as usize);
            }
            g.edge(s, s);
        }
    }
    g
}

/// `ENABLED <A>_v` at `env`: one successor of the instance's step.
fn enabled(succ: &mut Gen, inst: &Instance, env: &State) -> Result<bool, String> {
    let mut env = env.clone();
    for (name, value) in &inst.bindings {
        env.insert(name.as_str().to_string(), value.clone());
    }
    let mut found = false;
    succ.enumerate(Mode::Action, &inst.step, &mut env, &mut |_| {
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
fn fairness_facts(spec: &Spec, graph: &Graph, succ: &mut Gen) -> Result<Vec<Facts>, String> {
    let n = graph.states.len();
    let consts: Constants = HashMap::new();
    let ones: Vec<[Instance; 1]> = spec.fairness.iter().map(|i| [i.clone()]).collect();
    let mut out: Vec<Facts> = spec
        .fairness
        .iter()
        .map(|inst| Facts {
            kind: inst.kind,
            assumed: Vec::with_capacity(n),
            enabled: Vec::with_capacity(n),
            taken: vec![false; graph.edges.len()],
        })
        .collect();
    let mut envs = Envs::new(graph, &consts);
    for s in 0..n {
        let env = envs.get(s);
        for ((inst, one), facts) in spec.fairness.iter().zip(&ones).zip(&mut out) {
            let a = crate::fairness::assumed(one, &env)?[0];
            facts.assumed.push(a);
            facts.enabled.push(a && enabled(succ, inst, &env)?);
        }
        if !out.iter().any(|f| f.enabled[s]) {
            continue;
        }
        for &e in &graph.out[s] {
            let to = envs.get(graph.edges[e].1);
            for (one, facts) in ones.iter().zip(&mut out) {
                if facts.enabled[s] {
                    facts.taken[e] = crate::fairness::taken_on(one, &env, &to)?[0];
                }
            }
        }
    }
    Ok(out)
}

/// A lasso the search found, checked on its own: `Init` in the first
/// state, every step a successor (or a stutter), the property false at the
/// first position by the lasso semantics, and the fairness met on the
/// cycle.
fn verify_lasso(
    spec: &Spec,
    prop: &Temporal,
    trace: &Trace,
    cycle_at: usize,
    succ: &mut Gen,
) -> Result<(), String> {
    let strip = |s: &State| -> State {
        s.iter()
            .filter(|(k, _)| spec.var_set.contains(k.as_str()))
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
    let cycle: Vec<State> = states[cycle_at..].to_vec();
    match crate::fairness::examine(&spec.fairness, &cycle, |i, st| {
        enabled(succ, &spec.fairness[i], st)
    })? {
        crate::fairness::Verdict::Satisfied => Ok(()),
        crate::fairness::Verdict::Violated { why, .. } => {
            Err(format!("the lasso is not fair: {why}"))
        }
    }
}
