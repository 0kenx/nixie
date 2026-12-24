//! The search of a finite state graph for a behaviour that violates a temporal
//! property: the product of the graph with the property, its strongly connected
//! components, and the lasso put together. Whoever enumerated the graph – the
//! state search, or the solver – searches it here.

use std::cell::Cell;
use std::collections::{BTreeMap, HashMap, HashSet, VecDeque};
use std::rc::Rc;
use std::sync::Arc;

use nixie_tla::Value;
use nixie_tla::kera::{Kera, KeraRef, Temporal};

use crate::compact::{Bits, Rows};
use crate::fairness::Kind;
use crate::roles::SetupError;
use crate::trace::{State, Trace};

/// The variable a trace says it is in its loop by: the Apalache-reserved `__`
/// prefix is the ecosystem's convention for "mine, not yours", and the name is
/// Apalache's.
pub const IN_LOOP: &str = "__InLoop";

/// The most temporal nodes a proof's product graph is built for: the
/// product has `2^m` positions per state and as many edges per edge, and
/// the search is linear in its edges.
pub const MAX_TEMPORAL_NODES: usize = 10;

/// A reachable state: the specification's own variables, by name, in a
/// deterministic order (the key the graph is indexed by).
pub type Node = BTreeMap<String, Value>;

/// The constants' values, read once from the first model.
pub type Constants = nixie_tla::Env;

/// Why the proof stopped short of a verdict, or a set-up error to report as
/// the check's own failure.
pub enum Stop {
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

pub type Res<T> = Result<T, Stop>;

/// A graph's states, in discovery order. The solver enumeration's are
/// nodes. The explicit engine's are **collapsed**, as SPIN's COLLAPSE
/// compression keeps them: each variable's distinct values held once, a
/// state the row of its values' indices – a few bytes a state where a node
/// is a copy of every value – and a node or an environment is built from
/// a row when it is asked for.
#[derive(Debug)]
pub enum States {
    Nodes(Vec<Node>),
    Collapsed(Collapsed),
}

/// States as rows of indices into per-variable tables of values.
#[derive(Debug, Default)]
pub struct Collapsed {
    /// The variables, in row order.
    pub vars: Vec<nixie_tla::Name>,
    /// Per variable: its distinct values.
    pub tables: Vec<Vec<Value>>,
    /// Per state: the index of each variable's value in its table.
    pub rows: Rows,
}

impl Default for States {
    fn default() -> Self {
        Self::Nodes(Vec::new())
    }
}

impl States {
    pub fn is_empty(&self) -> bool {
        self.len() == 0
    }

    pub fn len(&self) -> usize {
        match self {
            Self::Nodes(v) => v.len(),
            Self::Collapsed(c) => c.rows.len(),
        }
    }

    /// State `i` as a node.
    pub fn node(&self, i: usize) -> Node {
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
    pub fn env(&self, consts: &Constants, i: usize) -> State {
        self.env_of_vars(consts, i, None)
    }

    /// State `i` with the constants, only the variables in `only` when it
    /// is given: the environment of a formula that reads no others.
    pub fn env_of_vars(
        &self,
        consts: &Constants,
        i: usize,
        only: Option<&[nixie_tla::Name]>,
    ) -> State {
        // The few names a property reads, found by a scan: a product builds
        // an environment for the target of every edge, and asks this of
        // each of its variables.
        let wanted = |k: &nixie_tla::Name| only.is_none_or(|o| o.contains(k));
        let mut env = consts.clone();
        match self {
            Self::Nodes(v) => env.extend(
                v[i].iter()
                    .filter(|(k, _)| wanted(&nixie_tla::Name::from(k.as_str())))
                    .map(|(k, x)| (nixie_tla::Name::from(k.as_str()), x.clone())),
            ),
            Self::Collapsed(c) => {
                for ((name, &ix), table) in c.vars.iter().zip(c.rows.row(i)).zip(&c.tables) {
                    if wanted(name) {
                        env.insert(name.clone(), Value::clone(&table[ix as usize]));
                    }
                }
            }
        }
        env
    }

    /// The state variables' names, read by an evaluation of a step's leaf.
    fn names(&self) -> Arc<nixie_tla::Set<nixie_tla::Name>> {
        let names: Vec<nixie_tla::Name> = match self {
            Self::Nodes(v) => v
                .first()
                .map(|node| {
                    node.keys()
                        .map(|k| nixie_tla::Name::from(k.as_str()))
                        .collect()
                })
                .unwrap_or_default(),
            Self::Collapsed(c) => c.vars.clone(),
        };
        Arc::new(names.into_iter().collect())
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
pub struct Envs<'g> {
    graph: &'g Graph,
    consts: &'g Constants,
    /// The variables to build, when not all of them.
    only: Option<Vec<nixie_tla::Name>>,
    kept: Vec<(usize, Rc<State>)>,
}

impl<'g> Envs<'g> {
    pub fn new(graph: &'g Graph, consts: &'g Constants) -> Self {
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
        let mut names: Vec<nixie_tla::Name> = Vec::new();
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
                                if !names.contains(n) {
                                    names.push(n.clone());
                                }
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

    pub fn get(&mut self, i: usize) -> Rc<State> {
        if let Some((_, e)) = self.kept.iter().find(|(j, _)| *j == i) {
            return Rc::clone(e);
        }
        let e = Rc::new(
            self.graph
                .states
                .env_of_vars(self.consts, i, self.only.as_deref()),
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
pub enum Out {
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
pub struct Graph {
    /// The states, in discovery order.
    pub states: States,
    /// Each state's index (`Value` has no `Hash`, so a tree map).
    pub index: BTreeMap<Node, usize>,
    /// The initial states, in discovery order.
    pub initial: Vec<usize>,
    /// The edges, in discovery order: `(from, to)`.
    pub edges: Vec<(u32, u32)>,
    /// For each state, the ids of its outgoing edges, in order.
    pub out: Out,
    /// Per edge that has any: the skolem witnesses' values on the step it was read from
    /// – "some member at the step the quantifier is evaluated", which the
    /// transition relation names and the evaluator must be told.
    pub edge_witness: BTreeMap<usize, Node>,
    /// Per initial state: the witnesses `Init` was read with.
    pub init_witness: BTreeMap<usize, Node>,
}

impl Graph {
    pub fn intern(&mut self, node: Node) -> usize {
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
    pub fn out(&self, s: usize) -> impl Iterator<Item = usize> + '_ {
        let (range, list): (std::ops::Range<usize>, &[u32]) = match &self.out {
            Out::Lists(out) => (0..0, &out[s]),
            Out::Ranges(at) => (at[s] as usize..at[s + 1] as usize, &[]),
        };
        range.chain(list.iter().map(|&e| e as usize))
    }

    /// Edge `e`: from, to.
    pub fn ends(&self, e: usize) -> (usize, usize) {
        let (s, t) = self.edges[e];
        (s as usize, t as usize)
    }

    /// The edge `from -> to`, its id, in a graph built an edge at a time.
    pub fn edge(&mut self, from: usize, to: usize) -> Res<usize> {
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
pub struct Facts {
    pub kind: Kind,
    /// Per state: whether the instance is assumed there (its guards).
    pub assumed: Bits,
    /// Per state: whether its step is enabled there (meaningful where
    /// assumed).
    pub enabled: Bits,
    /// Per edge: whether its step is taken (meaningful where the source
    /// state assumes the instance).
    pub taken: Bits,
}

/// A lasso as the search found it: the positions (state indices), the edge
/// taken out of each (the closing one included, out of the last position),
/// and where the cycle starts; the last position's successor is the
/// cycle's first.
pub struct Walk {
    pub positions: Vec<usize>,
    pub steps: Vec<usize>,
    pub cycle_at: usize,
}

/// The truth of a temporal tree at `pos` on the lasso `states` whose cycle
/// starts at `cycle_at` (the last state's successor is `cycle_at`): the
/// suffix semantics of `[]`/`<>` on an ultimately periodic word, computed
/// bottom-up with the evaluator on the leaves. Independent of the product
/// graph the search uses, which is what makes it a verification.
pub fn lasso_value(t: &Temporal, states: &[State], cycle_at: usize, pos: usize) -> Res<bool> {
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
    nixie_base::stack_guard!(Err(Stop::Unknown("stack budget exhausted".to_string())));
    let key = (t as *const Temporal, pos);
    if let Some(&v) = memo.get(&key) {
        return Ok(v);
    }
    let v = match t {
        Temporal::Node(k) => {
            let next = &states[if pos + 1 == n { cycle_at } else { pos + 1 }];
            let r = if crate::roles::mentions_prime(k) {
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

// ======== the product graph and the cycle search ========

/// The property's temporal nodes, in a deterministic (post-)order.
struct Temporals<'a> {
    /// The `[]`/`<>` nodes, by id.
    at: Vec<&'a Temporal>,
}

fn collect_temporals<'a>(t: &'a Temporal, out: &mut Vec<&'a Temporal>) {
    nixie_base::stack_guard!();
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
    nixie_base::stack_guard!(Err(Stop::Unknown("stack budget exhausted".to_string())));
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
/// from the prover as the checker's `Bmc::product_stats`.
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
/// The environments of the last eight states an edge touched, each the
/// state's variables with the constants: the graph's edges are grouped by
/// source, so the source's is reused, and the target's is built once for
/// the edges that reach it while it is kept. Lent to an evaluation, which
/// brings each back as it was.
struct Pair<'g> {
    graph: &'g Graph,
    consts: &'g Constants,
    only: Option<Vec<nixie_tla::Name>>,
    /// Which state each environment is of: a word a slot, read in one line.
    ids: [usize; 8],
    states: [Option<State>; 8],
    next: usize,
}

/// No state's slot.
const NO_STATE: usize = usize::MAX;

impl<'g> Pair<'g> {
    fn new(graph: &'g Graph, consts: &'g Constants, only: Option<Vec<nixie_tla::Name>>) -> Self {
        Self {
            graph,
            consts,
            only,
            ids: [NO_STATE; 8],
            states: std::array::from_fn(|_| None),
            next: 0,
        }
    }

    /// The slot of state `i`'s environment, built where it is not kept; an
    /// environment evicted for it is not the one in `keep`.
    fn slot(&mut self, i: usize, keep: Option<usize>) -> usize {
        if let Some(at) = self.ids.iter().position(|&j| j == i) {
            return at;
        }
        let at = self
            .ids
            .iter()
            .position(|&j| j == NO_STATE)
            .unwrap_or_else(|| {
                while self.next == keep.unwrap_or(usize::MAX) {
                    self.next = (self.next + 1) % self.ids.len();
                }
                let at = self.next;
                self.next = (self.next + 1) % self.ids.len();
                at
            });
        self.ids[at] = i;
        self.states[at] = Some(
            self.graph
                .states
                .env_of_vars(self.consts, i, self.only.as_deref()),
        );
        at
    }

    /// A leaf evaluated in slot `a`'s environment, on the step to slot
    /// `b`'s where the leaf is one of a step.
    fn eval_in(
        &mut self,
        ev: &mut nixie_tla::Evaluator,
        k: &KeraRef,
        a: usize,
        b: Option<usize>,
        vars: &Arc<nixie_tla::Set<nixie_tla::Name>>,
    ) -> std::result::Result<Value, nixie_tla::EvalErrorKind> {
        match b {
            Some(b) => {
                let (x, y) = self.two(a, b);
                ev.eval_in(k, x, Some(y), vars)
            }
            None => {
                let here = self.states[a].as_mut().expect("kept");
                ev.eval_in(k, here, None, vars)
            }
        }
    }

    /// The environments of slots `a` and `b`, two different ones.
    fn two(&mut self, a: usize, b: usize) -> (&mut State, &mut State) {
        let (l, r) = self.states.split_at_mut(a.max(b));
        let (s, t) = if a < b {
            (&mut l[a], &mut r[0])
        } else {
            (&mut r[0], &mut l[b])
        };
        let s = s.as_mut().expect("the source's environment");
        let t = t.as_mut().expect("the target's environment");
        (s, t)
    }
}

fn product(graph: &Graph, prop: &Temporal, tp: &Temporals, consts: &Constants) -> Res<Product> {
    let m = tp.at.len();
    let nb = 1u32 << m;
    let leaf_evals = Cell::new(0u64);
    let walks = Cell::new(0u64);
    let mut envs = Pair::new(graph, consts, Envs::for_property(graph, consts, prop).only);
    let vars = graph.states.names();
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
                    .or_insert_with(|| crate::roles::mentions_prime(k));
                // The environments are lent and come back as they were,
                // where a copy of each was made per leaf. A self-loop needs
                // the one twice, and copies it.
                let r = if s == t {
                    let a = envs.slot(s, None);
                    if step {
                        let mut copy = envs.states[a].as_ref().expect("kept").clone();
                        let here = envs.states[a].as_mut().expect("kept");
                        ev.eval_in(k, here, Some(&mut copy), &vars)
                    } else {
                        envs.eval_in(&mut ev, k, a, None, &vars)
                    }
                } else {
                    let a = envs.slot(s, None);
                    let b = envs.slot(t, Some(a));
                    if step {
                        envs.eval_in(&mut ev, k, a, Some(b), &vars)
                    } else {
                        envs.eval_in(&mut ev, k, a, None, &vars)
                    }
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

    /// What `at` was reached from, `None` within for an initial position;
    /// `None` where it was not reached.
    fn get(&self, at: (usize, u32)) -> Option<Option<(usize, u32)>> {
        let &from = self.from.get(&self.number(at))?;
        Some((from != NOWHERE).then(|| self.position(from)))
    }

    /// The temporal assignments a position is reachable at: a lasso is
    /// entered at one of them, and no other carries one.
    fn entered(&self, nb: u32) -> Vec<bool> {
        let mut entered = vec![false; nb as usize];
        for p in self.from.keys() {
            entered[self.position(*p).1 as usize] = true;
        }
        entered
    }
}

/// The strongly connected components of the states allowed by `allowed`,
/// under the edges valid at the constant bits `bits`: iterative Tarjan, its
/// buffers in `scratch`.
fn components(
    graph: &Graph,
    prod: &Product,
    allowed: &[bool],
    bits: u32,
    scratch: &mut Scratch,
) -> Vec<Vec<usize>> {
    let n = graph.states.len();
    // The allowed states' valid edges as an array of offsets and one of
    // their targets: two buffers where a list per state was n of them, and
    // the graph is walked once per restriction and per mask.
    let mut offsets = std::mem::take(&mut scratch.offsets);
    let mut targets = std::mem::take(&mut scratch.targets);
    offsets.clear();
    targets.clear();
    offsets.reserve(n + 1);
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
    let out = tarjan(&offsets, &targets, n, &|w| w, Some(allowed), scratch);
    scratch.offsets = offsets;
    scratch.targets = targets;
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
    let mut offsets = std::mem::take(&mut scratch.offsets);
    let mut targets = std::mem::take(&mut scratch.targets);
    offsets.clear();
    targets.clear();
    offsets.reserve(k + 1);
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
    let out = tarjan(&offsets, &targets, k, &|w| states[w], None, scratch);
    scratch.offsets = offsets;
    scratch.targets = targets;
    out
}

/// Tarjan's walk over the vertices of `0..k` that `member` allows (every
/// one where it is `None`), whose edges are `offsets` into `targets`, each
/// component as `name` gives its vertices, sorted. The vertices' index, low
/// and stack mark are the scratch's, by an epoch: none is cleared, where
/// the walk is made for every restriction and every mask.
#[allow(clippy::type_complexity)]
fn tarjan(
    offsets: &[usize],
    targets: &[u32],
    k: usize,
    name: &dyn Fn(usize) -> usize,
    member: Option<&[bool]>,
    scratch: &mut Scratch,
) -> Vec<Vec<usize>> {
    scratch.epoch = scratch.epoch.wrapping_add(1) | (1 << 31);
    let epoch = scratch.epoch as u64;
    // Visited: the index, with the epoch in its high half. The low is a
    // counter of the epoch alone, and read of the visited only.
    if scratch.low_of.len() < k {
        scratch.low_of.resize(k, 0);
        scratch.on.resize(k, 0);
    }
    let mut index_of = std::mem::take(&mut scratch.index_of);
    let mut low = std::mem::take(&mut scratch.low_of);
    let mut on = std::mem::take(&mut scratch.on);
    let mut stack = std::mem::take(&mut scratch.stack);
    let mut call = std::mem::take(&mut scratch.frames);
    index_of.resize(k, 0);
    stack.clear();
    call.clear();
    let mut next_index = 0u32;
    let mut out: Vec<Vec<usize>> = Vec::new();
    for start in 0..k {
        if index_of[start] >> 32 == epoch || member.is_some_and(|m| !m[start]) {
            continue;
        }
        call.push((start, offsets[start]));
        index_of[start] = epoch << 32;
        low[start] = 0;
        next_index += 1;
        stack.push(start);
        on[start] = scratch.epoch;
        while let Some(top) = call.last_mut() {
            let v = top.0;
            if top.1 < offsets[v + 1] {
                let w = targets[top.1] as usize;
                top.1 += 1;
                let index_w = index_of[w];
                if index_w >> 32 != epoch {
                    index_of[w] = epoch << 32 | u64::from(next_index);
                    low[w] = next_index;
                    next_index += 1;
                    stack.push(w);
                    on[w] = scratch.epoch;
                    call.push((w, offsets[w]));
                } else if on[w] == scratch.epoch {
                    low[v] = low[v].min((index_w & u32::MAX as u64) as u32);
                }
            } else {
                call.pop();
                if let Some(parent) = call.last() {
                    let pv = parent.0;
                    low[pv] = low[pv].min(low[v]);
                }
                if low[v] as u64 == index_of[v] & u32::MAX as u64 {
                    let mut comp: Vec<usize> = Vec::new();
                    while let Some(w) = stack.pop() {
                        on[w] = 0;
                        comp.push(name(w));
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
    scratch.index_of = index_of;
    scratch.low_of = low;
    scratch.on = on;
    scratch.stack = stack;
    scratch.frames = call;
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
/// from the prover as the checker's `Bmc::search_stats`.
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
    /// Tarjan's buffers ([`tarjan`]): the epoch of the last walk in the
    /// index and the stack mark, so that none is cleared between walks.
    epoch: u32,
    offsets: Vec<usize>,
    targets: Vec<u32>,
    index_of: Vec<u64>,
    low_of: Vec<u32>,
    on: Vec<u32>,
    stack: Vec<usize>,
    frames: Vec<(usize, usize)>,
}

impl Scratch {
    fn new(n: usize) -> Self {
        Self {
            stamp: vec![0; n],
            index: vec![0; n],
            now: 0,
            epoch: 0,
            offsets: Vec::new(),
            targets: Vec::new(),
            index_of: Vec::new(),
            low_of: Vec::new(),
            on: Vec::new(),
            stack: Vec::new(),
            frames: Vec::new(),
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
    let mut work: Vec<Vec<usize>> = components(graph, prod, &vec![true; n], bits, &mut scratch);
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
        .filter(|&s| reach.get((s, bits)).is_some())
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
pub fn search(
    graph: &Graph,
    facts: &[Facts],
    prop: &Temporal,
    consts: &Constants,
    stats: &mut Option<ProductStats>,
    search_stats: &mut Option<SearchStats>,
    memory: Option<&crate::memory::Memory>,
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
fn within_memory(memory: Option<&crate::memory::Memory>, when: &str) -> Res<()> {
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
    reach.entered(nb)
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
    // Per state, the instances it assumes and enables, by their bits.
    let enabling: Vec<usize> = (0..n)
        .map(|s| {
            strong
                .iter()
                .enumerate()
                .filter(|(_, i)| facts[**i].assumed[s] && facts[**i].enabled[s])
                .fold(0, |m, (k, _)| m | (1 << k))
        })
        .collect();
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
            // A state enables an instance of the mask when the bit of it is
            // in the state's mask of the instances it assumes and enables.
            let allowed: Vec<bool> = enabling
                .iter()
                .map(|&enables| enables & mask == 0)
                .collect();
            stats.scc_runs += 1;
            for comp in components(graph, prod, &allowed, bits, &mut scratch) {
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
pub fn explicit_trace(graph: &Graph, walk: &Walk, consts: &Constants) -> Trace {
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
            nixie_tla::Name::from(IN_LOOP),
            Value::Bool(i >= walk.cycle_at),
        );
        states.push(st);
    }
    Trace { states }
}

/// The cross-check behind issue #112: with the pruning's verdict set
/// aside, the restriction search over every assignment, and the lasso
/// it reports compared with the one found – `Unknown` names a
/// disagreement, so a harness sees it and a proof never rests on it.
pub fn cross_check(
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
