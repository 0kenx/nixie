//! Evaluating a ground kernel term to a [`Value`].
//!
//! # What this is for
//!
//! It is the semantic half of validation. Structural checks – SANY parity,
//! level parity, lowering coverage – cannot tell a correct lowering from a
//! well-formed wrong one. Evaluating a lowered term and comparing the answer
//! against TLC's can.
//!
//! # What it evaluates
//!
//! Ground, finite terms: no free variables, no `'`, and every set it has to
//! enumerate must be finite and small. Anything else returns an error naming
//! the reason rather than a value – an evaluator that guesses is worse than no
//! evaluator, because the differential would then be comparing two guesses.
//!
//! `CHOOSE` is deliberately **not** evaluated. TLA+ says only that it picks
//! *some* element satisfying the predicate; which one is unspecified. Any
//! answer here could differ from TLC's without either being wrong, so a
//! differential over `CHOOSE` would produce noise indistinguishable from real
//! failures.
//!
//! # Recursion
//!
//! The walk is recursive with an explicit depth guard, the same shape the
//! parser uses: an evaluator over a set-valued language re-enters its body
//! once per element, and threading that through a manual stack buys nothing
//! over a counter that turns deep input into a diagnostic. Deep input yields
//! [`EvalErrorKind::DepthLimit`], never a crash.

use crate::kera::{ArithOp, CmpOp, FoldOver, Kera, KeraRef, Name, SetOp};
use crate::value::{Fields, Value};
use smallvec::SmallVec;
use std::collections::BTreeMap;
use std::sync::Arc;

/// The hasher of the evaluator's maps and sets: foldhash, with a fixed
/// seed. SipHash was a sixth of an explicit-state run; Fx, cheaper still,
/// mixes too little for structured keys – node addresses, rows of small
/// indices – and its collisions cluster the table's probes. The seed is
/// fixed so a map iterates in one order on every run: a run, and the trace
/// it reports, must be reproducible.
pub type BuildHasher = foldhash::fast::FixedState;

/// The hash map the evaluator keeps its environments and tables in.
pub type Map<K, V> = std::collections::HashMap<K, V, BuildHasher>;
type HashMap<K, V> = Map<K, V>;

/// The hash set the evaluator's tables use, hashed as [`Map`].
pub type Set<T> = std::collections::HashSet<T, BuildHasher>;

/// An evaluation environment: names to values.
pub type Env = Map<Name, Value>;
use thiserror::Error;

/// Default maximum evaluation depth.
pub const DEFAULT_MAX_DEPTH: usize = 256;
/// Default cap on how many elements a single set may hold.
pub const DEFAULT_MAX_SET: usize = 4096;

/// Why a term could not be evaluated.
#[derive(Debug, Clone, PartialEq, Eq, Error)]
pub enum EvalErrorKind {
    /// A recursive walker was refused a level of the thread's stack
    /// budget (`nixie_base::stack`): the input nests too deeply for the
    /// stack this run has.
    #[error(
        "the stack budget was exhausted here: the input nests too deeply for this thread's stack"
    )]
    StackBudgetExhausted,
    /// A free name: the term is not ground.
    #[error("`{0}` is free, so the term is not ground")]
    FreeName(String),
    /// A construct this evaluator does not handle.
    #[error("{0} is not evaluated")]
    Unsupported(String),
    /// An operation applied to the wrong kind of value.
    #[error("expected {expected}, got {found}")]
    Type {
        /// What the operation needed.
        expected: String,
        /// What it was given.
        found: String,
    },
    /// A set grew past the configured cap.
    #[error("a set exceeded the limit of {limit} elements")]
    SetTooLarge {
        /// The configured cap.
        limit: usize,
    },
    /// Integer arithmetic that would overflow.
    ///
    /// TLA+ integers are unbounded; wrapping here would be exactly the silent
    /// truncation this codebase has shipped soundness bugs from before.
    #[error("integer overflow in {0}")]
    Overflow(String),
    /// A function or record applied outside its domain.
    #[error("{0} is outside the domain")]
    OutOfDomain(String),
    /// A primed state variable read before the action assigned it – the
    /// explicit-state engine's partial successor ([`Evaluator::eval_in`]).
    /// TLC refuses the same read: the successor is not yet determined.
    #[error("`{0}'` is read before the action determines it")]
    Unassigned(String),
    /// Nesting past the configured depth.
    #[error("evaluation nests deeper than the limit of {limit}")]
    DepthLimit {
        /// The configured limit.
        limit: usize,
    },
}

/// Result alias for evaluation.
pub type Result<T> = core::result::Result<T, EvalErrorKind>;

/// Evaluates ground kernel terms.
pub struct Evaluator {
    max_depth: usize,
    max_set: usize,
    depth: usize,
    /// The values the state variables take *after* the step, for `'`.
    ///
    /// `None` for an ordinary evaluation, which is what keeps a ground
    /// definition that mentions `'` an honest error rather than a value read
    /// out of an empty map: a state predicate has no next state.
    next: Option<Env>,
    /// Whether the term being evaluated sits under a `'`.
    primed: bool,
    /// The recursive operators a [`Kera::RecCall`] names, by name: the
    /// table of the lowerer that produced the terms
    /// ([`crate::lower::Lowerer::recursive_definitions`]).
    recursive: Option<std::sync::Arc<HashMap<String, crate::kera::RecDef>>>,
    /// The state variables, when the successor map may be partial
    /// ([`Self::eval_in`]): a primed one missing from it is
    /// [`EvalErrorKind::Unassigned`], never the current value.
    strict_next: Option<std::sync::Arc<Set<Name>>>,
    /// The values of recursive calls in the current state, when the owner
    /// asked for them to be kept ([`Self::set_call_memo`]): a call outside
    /// any `'`, of an operator whose body has none, is a function of its
    /// arguments and the current state.
    call_memo: Option<crate::reads::Calls>,
    /// What the recursive calls that go through a sequence came to, per
    /// prefix of it ([`Self::fold`]). Asked for with the calls' values, and
    /// kept from state to state: they read none.
    folds: crate::folds::Prefixes,
    /// Per recursive operator: whether its body mentions `'`.
    body_primed: HashMap<String, bool>,
    /// The [`Kera::Let`] bindings in scope whose values are not yet in the
    /// environment: forced on their first use.
    lets: HashMap<Name, LetEntry>,
    /// Per `LET` value: whether it mentions `'` (the node kept with it).
    let_primed: HashMap<*const Kera, (KeraRef, bool)>,
    /// What is read of the state variables, while that is asked for
    /// ([`Self::record`]).
    pub(crate) reads: crate::reads::Recorder,
    /// The terms evaluated so far ([`Self::work`]).
    work: u64,
    /// Per action asked for its enabledness while reads were recorded: the
    /// state variables it names (the node kept with them).
    named: HashMap<*const Kera, (KeraRef, std::sync::Arc<[Name]>)>,
}

/// A `LET` binding in scope, its value not yet forced.
#[derive(Clone)]
struct LetEntry {
    value: KeraRef,
    /// Whether the binding is under a `'`: its value is read as it is
    /// written there, wherever it is used.
    primed: bool,
    /// Whether the forced value may be kept in the environment. A binding
    /// the successor enumeration walks under ([`Evaluator::bind_lazy`]) is
    /// not, when it reads the successor: the enumeration assigns and takes
    /// back the variables as it branches, and a value kept from one branch
    /// would be stale in the next. A binding evaluated as a value is, whatever
    /// it reads: its scope is one evaluation, in which the successor is fixed.
    keep: bool,
}

/// Whether an action has a successor from a state: `(action, state
/// environment)` to the answer and how many terms were evaluated for it
/// ([`Evaluator::work`]), or why it could not be decided. It reads of the
/// environment nothing the action does not name.
pub type EnabledOracle =
    std::rc::Rc<dyn Fn(&KeraRef, &Env) -> core::result::Result<(bool, u64), String>>;

std::thread_local! {
    /// The `ENABLED` oracle in force ([`EnabledScope`]).
    static ENABLED_IN_FORCE: std::cell::RefCell<Option<std::rc::Rc<InForce>>> =
        const { std::cell::RefCell::new(None) };
}

/// An oracle in force, and what it was asked. An oracle may know a term by
/// its address: what is made for it here is kept while it is in force.
struct InForce {
    oracle: EnabledOracle,
    asked: std::cell::RefCell<HashMap<*const Kera, Asked>>,
}

/// An action asked for its enabledness ([`Evaluator::under_lets`]).
struct Asked {
    /// It, held so that its address is its own.
    _held: KeraRef,
    /// The names it mentions, and whether it primes variables of the state
    /// alone.
    names: Vec<Name>,
    plain: bool,
    /// It under the `LET`s it was asked under, by their definitions.
    under: Vec<(Vec<KeraRef>, KeraRef)>,
}

/// The oracle [`Kera::Enabled`] is evaluated by, on this thread, for as long
/// as the value lives. The explicit-state engine enters one: `ENABLED A`
/// is "some successor of `A` exists", which it answers by enumerating
/// them. Outside any scope the node is an error naming it.
pub struct EnabledScope {
    previous: Option<std::rc::Rc<InForce>>,
}

impl EnabledScope {
    /// Put `oracle` in force until the returned value is dropped.
    #[must_use]
    pub fn enter(oracle: EnabledOracle) -> Self {
        let oracle = std::rc::Rc::new(InForce {
            oracle,
            asked: std::cell::RefCell::default(),
        });
        let previous = ENABLED_IN_FORCE.with(|t| t.borrow_mut().replace(oracle));
        Self { previous }
    }
}

impl Drop for EnabledScope {
    fn drop(&mut self) {
        let previous = self.previous.take();
        ENABLED_IN_FORCE.with(|t| *t.borrow_mut() = previous);
    }
}

/// What a [`Folder`] knows of the nodes it has met: the free names of each,
/// which say whether it is **ground** – no free variable, no `'` below a
/// state variable, no recursive call, no `ENABLED` – and what it folded to.
///
/// Keyed by the node's address, read back off the node each entry holds: a
/// node freed meanwhile cannot have its address reused by another term while
/// the table keeps it. The names are interned ([`Name`]), sorted by index,
/// so that a child's are merged into its parent's and a binder's are removed
/// by a compare of indices; a node that reads the state whatever its
/// arguments has [`STATE`] free, and is never ground. A leaf
/// ([`is_leaf`]) folds to itself and has no entry, unless the folder is to
/// answer for it ([`Folder::answering`]).
///
/// A large specification has millions of nodes, so an entry is two words in
/// an array that grows by a chunk, and the hash table is of the entries'
/// indices: a table of the entries themselves is half empty, and holds two
/// of itself while it grows.
#[derive(Default)]
struct Nodes {
    /// The entries, by the address of the node.
    index: hashbrown::HashTable<u32>,
    entries: Vec<Vec<NodeFacts>>,
    /// The distinct lists of free names, and the index of each.
    lists: Vec<std::sync::Arc<[Name]>>,
    by_list: HashMap<std::sync::Arc<[Name]>, u32>,
    /// The nodes that stand for another than themselves.
    others: Vec<KeraRef>,
}

/// One node of a [`Folder`]'s.
struct NodeFacts {
    /// The node.
    node: KeraRef,
    /// Its free names, in [`Nodes::lists`] – the empty list when it is ground.
    names: u32,
    /// The node that stands for it folded, in [`Nodes::others`], or one of
    /// [`UNFOLDED`] and [`ITSELF`].
    folded: u32,
}

/// Not folded yet.
const UNFOLDED: u32 = u32::MAX;
/// Folded, and as it was.
const ITSELF: u32 = u32::MAX - 1;
/// Entries per chunk of [`Nodes::entries`].
const NODES_CHUNK: usize = 1 << 12;

impl Nodes {
    fn hash(at: *const Kera) -> u64 {
        use std::hash::BuildHasher as _;
        BuildHasher::default().hash_one(at)
    }

    fn entry(&self, i: u32) -> &NodeFacts {
        &self.entries[i as usize / NODES_CHUNK][i as usize % NODES_CHUNK]
    }

    /// The index of the entry of the node at `at`.
    fn find(&self, at: *const Kera) -> Option<u32> {
        self.index
            .find(Self::hash(at), |&i| {
                std::sync::Arc::as_ptr(&self.entry(i).node) == at
            })
            .copied()
    }

    fn contains(&self, at: *const Kera) -> bool {
        self.find(at).is_some()
    }

    /// The free names of the node at `at`, if it is in the table.
    fn names(&self, at: *const Kera) -> Option<&std::sync::Arc<[Name]>> {
        Some(&self.lists[self.entry(self.find(at)?).names as usize])
    }

    /// What the node at `at` folded to, if it was folded.
    fn folded(&self, at: *const Kera) -> Option<&KeraRef> {
        let f = self.entry(self.find(at)?);
        match f.folded {
            UNFOLDED => None,
            ITSELF => Some(&f.node),
            i => Some(&self.others[i as usize]),
        }
    }

    /// Record the free names of a node not in the table.
    fn insert(&mut self, node: &KeraRef, names: std::sync::Arc<[Name]>) {
        let names = match self.by_list.get(&names) {
            Some(&i) => i,
            None => {
                let i = index(self.lists.len());
                self.lists.push(std::sync::Arc::clone(&names));
                self.by_list.insert(names, i);
                i
            }
        };
        if self.entries.last().is_none_or(|c| c.len() == NODES_CHUNK) {
            self.entries.push(Vec::with_capacity(NODES_CHUNK));
        }
        let mut at = (self.entries.len() - 1) * NODES_CHUNK;
        if let Some(chunk) = self.entries.last_mut() {
            at += chunk.len();
            chunk.push(NodeFacts {
                node: std::sync::Arc::clone(node),
                names,
                folded: UNFOLDED,
            });
        }
        let entries = &self.entries;
        self.index
            .insert_unique(Self::hash(std::sync::Arc::as_ptr(node)), index(at), |&i| {
                let f = &entries[i as usize / NODES_CHUNK][i as usize % NODES_CHUNK];
                Self::hash(std::sync::Arc::as_ptr(&f.node))
            });
    }

    /// Record what a node of the table folded to.
    fn fold(&mut self, at: *const Kera, to: KeraRef) {
        let Some(i) = self.find(at) else { return };
        let folded = if std::sync::Arc::as_ptr(&to) == at {
            ITSELF
        } else {
            self.others.push(to);
            index(self.others.len() - 1)
        };
        self.entries[i as usize / NODES_CHUNK][i as usize % NODES_CHUNK].folded = folded;
    }
}

/// An index of a table of nodes, of which four billion do not fit in memory.
fn index(i: usize) -> u32 {
    debug_assert!(i < ITSELF as usize, "more nodes than a `u32` indexes");
    i as u32
}

/// The name a node that reads the state whatever its arguments – a
/// recursive call, `ENABLED` – has free.
static STATE: std::sync::LazyLock<Name> = std::sync::LazyLock::new(|| Name::new("\u{0}state"));

std::thread_local! {
    /// No free names, shared: a node whose children have none takes a
    /// count of this one, not an allocation of its own.
    static NO_NAMES: std::sync::Arc<[Name]> = std::sync::Arc::from(Vec::new());
}

/// No free names ([`is_ground`], and the memo planner's facts).
pub(crate) fn no_names() -> std::sync::Arc<[Name]> {
    NO_NAMES.with(std::sync::Arc::clone)
}

/// Whether `t` is a name or a literal: what a pass over a term knows of it
/// is read off the node, and a table of the nodes needs no entry for it –
/// half the nodes of a lowered term and more.
pub(crate) fn is_leaf(t: &Kera) -> bool {
    matches!(
        t,
        Kera::Bool(_) | Kera::Int(_) | Kera::Str(_) | Kera::Var(_) | Kera::Value(_)
    )
}

/// Two lists of names, each sorted by [`Name`]'s order and without a
/// repeat, as one such list: the free names of a node whose children's are
/// known, without a re-sort. One of the two itself where it holds the
/// other's names already – most nodes read what their widest child reads –
/// so a list is kept once, not once per node.
pub(crate) fn merged(
    a: &std::sync::Arc<[Name]>,
    b: &std::sync::Arc<[Name]>,
) -> std::sync::Arc<[Name]> {
    if std::sync::Arc::ptr_eq(a, b) {
        return std::sync::Arc::clone(a);
    }
    let mut out: Vec<Name> = Vec::with_capacity(a.len() + b.len());
    let (mut i, mut j) = (0, 0);
    while i < a.len() && j < b.len() {
        match a[i].cmp(&b[j]) {
            std::cmp::Ordering::Less => {
                out.push(a[i].clone());
                i += 1;
            }
            std::cmp::Ordering::Greater => {
                out.push(b[j].clone());
                j += 1;
            }
            std::cmp::Ordering::Equal => {
                out.push(a[i].clone());
                i += 1;
                j += 1;
            }
        }
    }
    out.extend(a[i..].iter().chain(b[j..].iter()).cloned());
    if out.len() == a.len() {
        std::sync::Arc::clone(a)
    } else if out.len() == b.len() {
        std::sync::Arc::clone(b)
    } else {
        out.into()
    }
}

/// `names` and `n`: the list itself where it holds the name already.
pub(crate) fn with_name(names: std::sync::Arc<[Name]>, n: &Name) -> std::sync::Arc<[Name]> {
    match names.binary_search(n) {
        Ok(_) => names,
        Err(at) => names[..at]
            .iter()
            .chain(std::iter::once(n))
            .chain(&names[at..])
            .cloned()
            .collect(),
    }
}

/// `names` without those a node binds: the list itself where it holds none
/// of them.
pub(crate) fn without(names: std::sync::Arc<[Name]>, bound: &[&Name]) -> std::sync::Arc<[Name]> {
    if names.iter().any(|n| bound.contains(&n)) {
        names
            .iter()
            .filter(|n| !bound.contains(n))
            .cloned()
            .collect()
    } else {
        names
    }
}

/// Whether `term` is ground, by the table's memo: post-order over the
/// nodes not yet known, with an explicit stack. A node's free names are its
/// children's minus the names it binds (binders are unique, so the
/// difference is exact), plus its own if it is a name; a recursive call
/// and `ENABLED` read the state whatever their arguments. Every node of
/// `term` that is no leaf is in the table afterwards.
fn is_ground(nodes: &mut Nodes, term: &KeraRef) -> bool {
    let of = |t: &KeraRef| std::sync::Arc::as_ptr(t);
    if is_leaf(term) {
        return !matches!(term.as_ref(), Kera::Var(_));
    }
    if let Some(names) = nodes.names(of(term)) {
        return names.is_empty();
    }
    let mut ground = false;
    let mut stack: Vec<(&KeraRef, bool)> = vec![(term, false)];
    while let Some((t, expanded)) = stack.pop() {
        if nodes.contains(of(t)) {
            continue;
        }
        let kids = t.as_ref().children();
        if !expanded {
            stack.push((t, true));
            for c in kids {
                if !is_leaf(c) {
                    stack.push((c, false));
                }
            }
            continue;
        }
        // Post-order: every child is in the table by now, expanded before
        // the parent however many parents share it.
        // A node's names are its children's and its own minus the names it
        // binds, each list sorted; a list is built where two sources meet
        // or a binder removes a name, and one source alone is its list.
        let mut names: std::sync::Arc<[Name]> = match t.as_ref() {
            Kera::RecCall { .. } | Kera::Enabled(_) => vec![STATE.clone()].into(),
            _ => no_names(),
        };
        for c in kids {
            if let Kera::Var(n) = c.as_ref() {
                names = with_name(names, n);
            } else if let Some(its) = nodes.names(of(c))
                && !its.is_empty()
            {
                names = if names.is_empty() {
                    std::sync::Arc::clone(its)
                } else {
                    merged(&names, its)
                };
            }
        }
        let bound = t.as_ref().binders();
        if !bound.is_empty() {
            names = without(names, &bound);
        }
        // The root is the last node popped.
        ground = names.is_empty();
        nodes.insert(t, names);
    }
    ground
}

/// Ground subterms folded to their values, once: each subterm with no free
/// name, no state variable, no recursive call and no `ENABLED` evaluated
/// ahead of time and replaced by its value ([`Kera::Value`]; a Boolean by
/// [`Kera::Bool`], so structural readers still see `TRUE`/`FALSE`). A
/// constant definition is inlined at every use, and evaluating it at every
/// use, in every state; a cache consulted at every node cost more than it
/// saved.
///
/// A subterm whose evaluation fails is kept as it is: its failure is the
/// run's to meet, if the run ever evaluates it (a `CHOOSE` over an empty set
/// in a branch never taken must not fail). Shared subterms are folded once.
#[derive(Default)]
pub struct Folder {
    nodes: Nodes,
    /// The nodes [`Self::rewritten`] is to answer for even where they are
    /// leaves.
    asked: Set<*const Kera>,
}

impl Folder {
    /// A folder with nothing folded yet.
    #[must_use]
    pub fn new() -> Self {
        Self::default()
    }

    /// A folder that answers [`Self::rewritten`] for every node of `asked`
    /// it meets: of the other nodes, not for a name or a literal, which
    /// stands for itself.
    #[must_use]
    pub fn answering(asked: Set<*const Kera>) -> Self {
        Self {
            asked,
            ..Self::default()
        }
    }

    /// `term` with its ground subterms folded.
    pub fn fold(&mut self, term: &KeraRef) -> KeraRef {
        let of = |t: &KeraRef| std::sync::Arc::as_ptr(t);
        let mut ev = Evaluator::new();
        let mut stack: Vec<(&KeraRef, bool)> = vec![(term, false)];
        while let Some((t, expanded)) = stack.pop() {
            let key = of(t);
            if self.nodes.folded(key).is_some() {
                continue;
            }
            if is_leaf(t) {
                if self.asked.contains(&key) {
                    self.nodes.insert(t, no_names());
                    self.nodes.fold(key, std::sync::Arc::clone(t));
                }
                continue;
            }
            if !expanded {
                if is_ground(&mut self.nodes, t)
                    && let Ok(v) = ev.eval(t)
                {
                    let lit = match v {
                        Value::Bool(b) => Kera::Bool(b),
                        other => Kera::Value(Box::new(other)),
                    }
                    .rc();
                    self.nodes.fold(key, lit);
                    continue;
                }
                stack.push((t, true));
                // A child already folded – one built below this node was –
                // is not walked again.
                for c in t.as_ref().children() {
                    if self.nodes.folded(of(c)).is_none() {
                        stack.push((c, false));
                    }
                }
                continue;
            }
            // The children are folded, post-order. Whether any of them
            // stands for another node than itself: the node is rebuilt only
            // then, and the list of its children is built only then – most
            // nodes have nothing folded below them.
            let changed = t.children().clone().any(|c| {
                self.nodes
                    .folded(of(c))
                    .is_some_and(|f| !std::sync::Arc::ptr_eq(f, c))
            });
            let out = if !changed {
                std::sync::Arc::clone(t)
            } else {
                let kids: Vec<KeraRef> = t
                    .children()
                    .map(|c| std::sync::Arc::clone(self.nodes.folded(of(c)).unwrap_or(c)))
                    .collect();
                crate::lower::rebuild(t, true, &kids)
            };
            self.nodes.fold(key, out);
        }
        std::sync::Arc::clone(self.nodes.folded(of(term)).unwrap_or(term))
    }

    /// The node that stands, in the folded terms, for the one whose identity
    /// was `at`: itself when nothing at or below it was folded. A consumer
    /// that keyed something by a node's identity before folding reads it back
    /// through this; `None` for a node this folder never folded, and for a
    /// name or a literal it was not to answer for ([`Self::answering`]).
    #[must_use]
    pub fn rewritten(&self, at: *const Kera) -> Option<KeraRef> {
        self.nodes.folded(at).map(std::sync::Arc::clone)
    }
}

std::thread_local! {
    /// The recursive operators in force for evaluators that were given none
    /// ([`RecursiveScope`]).
    static IN_FORCE: std::cell::RefCell<Option<std::sync::Arc<HashMap<String, crate::kera::RecDef>>>> =
        const { std::cell::RefCell::new(None) };
}

/// The recursive operators' definitions in force, on this thread, for as
/// long as the value lives: every [`Evaluator`] that was not given a table
/// of its own ([`Evaluator::with_recursive`]) runs a [`Kera::RecCall`]
/// against these.
///
/// A consumer that lowered its terms
/// [`with_recursive_calls`](crate::lower::Lowerer::with_recursive_calls)
/// enters one for the length of its run, so that the evaluators the
/// checker's shared machinery creates – the fairness facts, the liveness
/// search – read the calls its terms carry. Outside any scope a call is an
/// error naming it, as before.
pub struct RecursiveScope {
    previous: Option<std::sync::Arc<HashMap<String, crate::kera::RecDef>>>,
}

impl RecursiveScope {
    /// Put `defs` in force until the returned value is dropped.
    #[must_use]
    pub fn enter(defs: std::sync::Arc<HashMap<String, crate::kera::RecDef>>) -> Self {
        let previous = IN_FORCE.with(|t| t.borrow_mut().replace(defs));
        Self { previous }
    }
}

impl Drop for RecursiveScope {
    fn drop(&mut self) {
        let previous = self.previous.take();
        IN_FORCE.with(|t| *t.borrow_mut() = previous);
    }
}

impl Default for Evaluator {
    fn default() -> Self {
        Self::new()
    }
}

impl Evaluator {
    /// An evaluator with the default limits.
    #[must_use]
    pub fn new() -> Self {
        Self {
            max_depth: DEFAULT_MAX_DEPTH,
            max_set: DEFAULT_MAX_SET,
            depth: 0,
            next: None,
            primed: false,
            recursive: IN_FORCE.with(|t| t.borrow().clone()),
            strict_next: None,
            call_memo: None,
            folds: crate::folds::Prefixes::default(),
            body_primed: HashMap::default(),
            lets: HashMap::default(),
            let_primed: HashMap::default(),
            reads: crate::reads::Recorder::default(),
            work: 0,
            named: HashMap::default(),
        }
    }

    /// Put the `LET` binding `var == value` in scope for what is evaluated
    /// next in `env`, its value forced on first use – for a consumer that
    /// walks a `LET`'s body itself (the successor enumeration) rather than
    /// evaluating it. Entering it again starts it afresh. `stable`: whether
    /// the names its value may read stay put while it is in scope – not
    /// when the consumer assigns state variables in `env` and takes them
    /// back as it branches (an `Init`); then the value is never kept.
    pub fn bind_lazy(&mut self, var: &Name, value: &KeraRef, env: &mut Env, stable: bool) {
        env.remove(var);
        self.reads.bind(var, None);
        let keep = stable && !self.let_mentions_prime(value);
        self.lets.insert(
            var.clone(),
            LetEntry {
                value: std::sync::Arc::clone(value),
                primed: false,
                keep,
            },
        );
    }

    fn let_mentions_prime(&mut self, value: &KeraRef) -> bool {
        if let Some((_, b)) = self.let_primed.get(&std::sync::Arc::as_ptr(value)) {
            return *b;
        }
        let b = mentions_prime(value);
        self.let_primed.insert(
            std::sync::Arc::as_ptr(value),
            (std::sync::Arc::clone(value), b),
        );
        b
    }

    /// The `LET` binding `n` is, read under a `'` that it was declared
    /// outside of. A name by height is never one: no binder over a `'` has
    /// such a name ([`crate::lower::Canonical`]), so what reads it is under a
    /// binder that is itself under the `'`, and an entry of that name is
    /// another binder's – a guard's before, or one around the read of a
    /// binding whose value has the `'`.
    fn declared_outside(&self, n: &Name) -> Option<&LetEntry> {
        self.lets.get(n).filter(|e| !e.primed && !n.is_by_height())
    }

    /// The value of a `LET` binding not yet in the environment: evaluated
    /// as it is written – primed or not – and kept there when it may be.
    fn force_let(&mut self, n: &Name, env: &mut Env) -> Result<Option<Handed>> {
        let Some(entry) = self.lets.get(n).cloned() else {
            return Ok(None);
        };
        let saved = core::mem::replace(&mut self.primed, entry.primed);
        let v = self.go_unread(&entry.value, env);
        self.primed = saved;
        let (v, of) = v?;
        if entry.keep {
            env.insert(n.clone(), v.clone());
            self.reads.bind(n, of.clone());
        }
        Ok(Some((v, of)))
    }

    /// A memoised subterm ([`crate::memo`]): its kept value for the
    /// identities of the inputs, or evaluated and kept. Evaluated afresh
    /// when the inputs cannot key it – under `'`, where a state variable
    /// reads the successor; an input not yet in the environment (a `LET`
    /// not forced, which forcing here could fail where the term would not);
    /// an input with no identity.
    fn memo(
        &mut self,
        vars: &[Name],
        body: &KeraRef,
        node: crate::memo::MemoId,
        env: &mut Env,
        unread: bool,
    ) -> Result<Handed> {
        if self.primed {
            return Ok((self.go(body, env)?, None));
        }
        let Some(key) = crate::memo::Key::of(node, vars, env) else {
            return self.go_as(body, env, unread);
        };
        // Handed a value that is unread, what it reads of it is of a place
        // in this walk's state, which its identity does not tell.
        // One handed none, and that reads no variable, has none to hand on.
        if self.reads.tracks()
            && vars
                .iter()
                .any(|n| self.reads.names.contains_key(n) || (unread && self.is_state(n)))
        {
            let (at, ids) = key.parts();
            if !self.reads.reads_whole(at) {
                let near = (at, None, ids.to_vec(), unread);
                let inputs = vars
                    .iter()
                    .filter_map(|n| Some((env.get(n)?.clone(), self.reads.names.get(n).cloned())))
                    .collect();
                return self.near(near, inputs, |e| {
                    let out = e.go_as(body, env, unread)?;
                    e.reads.judge(at, vars, out.1.is_some());
                    Ok(out)
                });
            }
            // It would read them whole: they are read here, and from then on
            // are no one's place, so that what it comes to is any walk's.
            for n in vars {
                if let Some(of) = self.reads.bind(n, None) {
                    self.reads.settle(&of);
                }
            }
        }
        let recording = self.reads.on();
        if let Some((v, log)) = crate::memo::get(&key, recording) {
            if recording {
                self.reads.replay(&log);
            }
            return Ok((v, None));
        }
        let outer = self.reads.enter();
        let v = self.go(body, env);
        let log = self.reads.leave(outer);
        let v = v?;
        crate::memo::put(&key, crate::memo::entry(vars, env, &v), log);
        Ok((v, None))
    }

    /// A call of a recursive operator.
    fn call(
        &mut self,
        name: &str,
        args: &[KeraRef],
        env: &mut Env,
        unread: bool,
    ) -> Result<Handed> {
        let defs = self.recursive.clone();
        let Some(def) = defs.as_ref().and_then(|t| t.get(name)) else {
            return Err(EvalErrorKind::Unsupported(format!(
                "a call of the recursive operator `{name}` with no definition to run"
            )));
        };
        if def.params.len() != args.len() {
            return Err(EvalErrorKind::Unsupported(format!(
                "`{name}` takes {} argument(s), given {}",
                def.params.len(),
                args.len()
            )));
        }
        let mut vals = Vec::with_capacity(args.len());
        // Empty where nothing is handed on unread.
        let mut ofs = Vec::new();
        let tracks = self.reads.tracks() && !self.primed;
        for a in args {
            if tracks {
                let (v, of) = self.go_unread(a, env)?;
                vals.push(v);
                ofs.push(of);
            } else {
                vals.push(self.go(a, env)?);
            }
        }
        if let Some(shape) = self.as_fold(def, &vals)
            && ofs
                .iter()
                .enumerate()
                .all(|(i, of)| i == shape.seq || of.is_none())
        {
            // The sequence is read whole.
            if let Some(of) = ofs.get(shape.seq).and_then(Option::as_ref)
                && self.reads.tracks()
            {
                self.reads.settle(of);
            }
            return Ok((self.fold(def, &shape, vals, env)?, None));
        }
        let handed = tracks && self.reads.tracks() && ofs.iter().any(Option::is_some);
        let memo = self.call_memo.is_some() && !self.primed && def.closed && {
            let primed = match self.body_primed.get(name) {
                Some(&b) => b,
                None => {
                    let b = mentions_prime(&def.body);
                    self.body_primed.insert(name.to_string(), b);
                    b
                }
            };
            !primed
        };
        let ids: Option<Vec<_>> = (memo && handed)
            .then(|| vals.iter().map(crate::memo::Ident::of).collect())
            .flatten();
        if let Some(ids) = ids {
            let at = (0, Some(name.to_string()), ids, unread);
            let inputs = vals.iter().cloned().zip(ofs.iter().cloned()).collect();
            return self.near(at, inputs, |e| e.run(def, vals, ofs, env, unread));
        }
        if handed {
            return self.run(def, vals, ofs, env, unread);
        }
        let key = memo.then(|| (name.to_string(), vals.clone()));
        let recording = self.reads.on();
        if let Some(k) = &key
            && let Some((v, log)) = self.call_memo.as_ref().and_then(|m| m.get(k))
            && !(recording && matches!(log, crate::reads::Log::Unknown))
        {
            if recording {
                self.reads.replay(log);
            }
            return Ok((v.clone(), None));
        }
        let outer = key.is_some().then(|| self.reads.enter());
        let out = self.run(def, vals, ofs, env, unread);
        let log = outer.map(|o| self.reads.leave(o)).unwrap_or_default();
        if let (Some(k), Ok((v, _))) = (key, &out)
            && let Some(m) = self.call_memo.as_mut()
        {
            m.insert(k, (v.clone(), log));
        }
        out
    }

    /// `def` as a fold over the sequence it is called on, where it is one, the
    /// sequence is long enough, and the owner asked for calls to be kept.
    fn as_fold(
        &mut self,
        def: &crate::kera::RecDef,
        vals: &[Value],
    ) -> Option<std::sync::Arc<crate::folds::Shape>> {
        let long = |v: &Value| matches!(v, Value::Tuple(xs) if xs.len() >= crate::folds::LEAST);
        // What the state's variables are is known from `strict_next`.
        if self.call_memo.is_none() || self.strict_next.is_none() || !vals.iter().any(long) {
            return None;
        }
        let shape = match self.folds.shapes.get(&def.name) {
            Some(shape) => shape.clone()?,
            None => {
                let shape = self
                    .recursive
                    .as_ref()
                    .and_then(|defs| crate::folds::shape(def, defs, |n| self.is_state(n)))
                    .map(std::sync::Arc::new);
                self.folds.shapes.insert(def.name.clone(), shape.clone());
                shape?
            }
        };
        // A `LET` around the call that has no value yet is not in the
        // environment, for a prefix to be kept by.
        (long(&vals[shape.seq]) && !self.lets.keys().any(|n| shape.names(n))).then_some(shape)
    }

    /// The call of `def` with these arguments, a loop over the elements of
    /// its sequence from the longest prefix whose outcome is kept.
    fn fold(
        &mut self,
        def: &crate::kera::RecDef,
        shape: &crate::folds::Shape,
        mut vals: Vec<Value>,
        env: &mut Env,
    ) -> Result<Value> {
        use crate::folds::{From, Prefixes};
        let Value::Tuple(xs) = vals.remove(shape.seq) else {
            return Err(EvalErrorKind::Type {
                expected: "a sequence".into(),
                found: "something else".into(),
            });
        };
        let from = std::sync::Arc::new(From {
            op: def.name.clone(),
            at_first: vals,
            others: shape.others(env),
        });
        let hashes = Prefixes::hashes(&from, &xs);
        let (done, mut now) = match self.folds.longest(&from, &xs, &hashes) {
            Some((n, after)) => (n, after),
            None => (0, from.at_first.as_slice().into()),
        };
        let q = &def.params[shape.seq];
        let rest: Vec<&Name> = def.params.iter().filter(|p| *p != q).collect();
        // The body reads no state, and the arguments are recorded: nothing
        // the parameters are bound to is unread.
        let saved: Vec<_> = def
            .params
            .iter()
            .map(|p| (p, env.remove(p), self.reads.bind(p, None)))
            .collect();
        let bind = |env: &mut Env, now: &[Value], left: Value| {
            for (p, v) in rest.iter().zip(now) {
                env.insert((*p).clone(), v.clone());
            }
            env.insert(q.clone(), left);
        };
        let mut out = Ok(());
        for (i, x) in xs.iter().enumerate().skip(done) {
            // A step reads of what is left its head alone.
            bind(env, &now, Value::tuple(vec![x.clone()]));
            let next: Result<std::sync::Arc<[Value]>> = shape
                .step
                .iter()
                .enumerate()
                .filter(|(at, _)| *at != shape.seq)
                .map(|(_, e)| self.go(e, env))
                .collect();
            match next {
                Ok(next) => now = next,
                Err(e) => {
                    out = Err(e);
                    break;
                }
            }
            if let Some(&hash) = hashes.get(i + 1) {
                self.folds
                    .keep(&from, &xs, i + 1, hash, std::sync::Arc::clone(&now));
            }
        }
        let out = out.and_then(|()| {
            bind(env, &now, Value::tuple(Vec::new()));
            self.go(&shape.base, env)
        });
        for (p, prev, of) in saved.into_iter().rev() {
            match prev {
                Some(v) => env.insert(p.clone(), v),
                None => env.remove(p),
            };
            self.reads.bind(p, of);
        }
        out
    }

    /// The body of `def`, its parameters bound.
    fn run(
        &mut self,
        def: &crate::kera::RecDef,
        vals: Vec<Value>,
        ofs: Vec<Option<std::sync::Arc<crate::reads::Of>>>,
        env: &mut Env,
        unread: bool,
    ) -> Result<Handed> {
        let mut saved = Vec::with_capacity(vals.len());
        let mut ofs = ofs.into_iter();
        for (p, v) in def.params.iter().zip(vals) {
            let of = ofs.next().flatten();
            saved.push((p, env.insert(p.clone(), v), self.reads.bind(p, of)));
        }
        let out = self.go_as(&def.body, env, unread);
        for (p, prev, of) in saved.into_iter().rev() {
            match prev {
                Some(v) => env.insert(p.clone(), v),
                None => env.remove(p),
            };
            self.reads.bind(p, of);
        }
        out
    }

    fn go_let(
        &mut self,
        var: &Name,
        value: &KeraRef,
        body: &KeraRef,
        env: &mut Env,
        unread: bool,
    ) -> Result<Handed> {
        let entry = LetEntry {
            value: std::sync::Arc::clone(value),
            primed: self.primed,
            keep: true,
        };
        let prev_entry = self.lets.insert(var.clone(), entry);
        let prev_value = env.remove(var);
        let prev_of = self.reads.bind(var, None);
        let out = self.go_as(body, env, unread);
        env.remove(var);
        if let Some(v) = prev_value {
            env.insert(var.clone(), v);
        }
        self.reads.bind(var, prev_of);
        match prev_entry {
            Some(e) => {
                self.lets.insert(var.clone(), e);
            }
            None => {
                self.lets.remove(var);
            }
        }
        out
    }

    /// `make`, once a walk for the same `inputs`.
    fn near(
        &mut self,
        at: crate::reads::Near,
        inputs: Vec<(Value, Option<std::sync::Arc<crate::reads::Of>>)>,
        make: impl FnOnce(&mut Self) -> Result<Handed>,
    ) -> Result<Handed> {
        if let Some(k) = self.reads.near.get(&at)
            && k.inputs
                .iter()
                .map(|(_, of)| of)
                .eq(inputs.iter().map(|(_, of)| of))
        {
            let (out, log) = ((k.value.clone(), k.of.clone()), k.log.clone());
            self.reads.replay(&log);
            return Ok(out);
        }
        let outer = self.reads.enter();
        let out = make(self);
        let log = self.reads.leave(outer);
        let (value, of) = out?;
        let kept = crate::reads::Kept {
            value: value.clone(),
            of: of.clone(),
            log,
            inputs,
        };
        self.reads.near.insert(at, kept);
        Ok((value, of))
    }

    /// [`Self::go_unread`] for one who can take it, [`Self::go`] otherwise.
    fn go_as(&mut self, term: &KeraRef, env: &mut Env, unread: bool) -> Result<Handed> {
        if unread {
            self.go_unread(term, env)
        } else {
            Ok((self.go(term, env)?, None))
        }
    }

    /// [`Self::go`], for one who hands the value on, updates it or goes into
    /// it: a part of the state may be given with its reads not recorded, and
    /// where it came from ([`crate::reads::Of`]). Whoever uses it otherwise
    /// records them.
    fn go_unread(&mut self, term: &KeraRef, env: &mut Env) -> Result<Handed> {
        if self.primed || !self.reads.tracks() {
            return Ok((self.go(term, env)?, None));
        }
        nixie_base::stack_guard!(Err(EvalErrorKind::StackBudgetExhausted));
        self.depth += 1;
        self.work += 1;
        if self.depth > self.max_depth {
            self.depth -= 1;
            return Err(EvalErrorKind::DepthLimit {
                limit: self.max_depth,
            });
        }
        let out = self.go_unread_inner(term, env);
        self.depth -= 1;
        out
    }

    #[inline(never)]
    fn go_unread_inner(&mut self, term: &KeraRef, env: &mut Env) -> Result<Handed> {
        use crate::reads::{Of, Recorder};
        use std::sync::Arc;
        match term.as_ref() {
            Kera::Var(_) | Kera::FunApp(..) => {
                let mut indices: SmallVec<[&KeraRef; 4]> = SmallVec::new();
                let mut head = term;
                while let Kera::FunApp(f, a) = head.as_ref() {
                    indices.push(a);
                    head = f;
                }
                let Kera::Var(n) = head.as_ref() else {
                    return Ok((self.go(term, env)?, None));
                };
                let mut args: SmallVec<[Value; 3]> = SmallVec::new();
                for a in indices.iter().rev() {
                    args.push(self.go(a, env)?);
                }
                if self.is_state(n)
                    && let Some(mut at) = env.get(n)
                {
                    for a in &args {
                        match apply_ref(at, a) {
                            Ok(v) => at = v,
                            Err(e) => {
                                // Nothing there: the value's shape says so.
                                self.reads.whole(n, false, &[]);
                                return Err(e);
                            }
                        }
                    }
                    if !Recorder::has_parts(at) {
                        self.reads.whole(n, false, &args);
                        return Ok((at.clone(), None));
                    }
                    let of = Of::State(n.clone(), args.into_vec());
                    return Ok((at.clone(), Some(Arc::new(of))));
                }
                let (whole, of) = match env.get(n) {
                    Some(v) => (v.clone(), self.reads.names.get(n).cloned()),
                    None => self
                        .force_let(n, env)?
                        .ok_or_else(|| EvalErrorKind::FreeName(n.to_string()))?,
                };
                let mut at = &whole;
                for a in &args {
                    match apply_ref(at, a) {
                        Ok(v) => at = v,
                        Err(e) => {
                            // Nothing there: the value's shape says so.
                            if let Some(of) = of {
                                self.reads.settle(&of);
                            }
                            return Err(e);
                        }
                    }
                }
                let of = of.and_then(|of| Recorder::at(&of, &args));
                let of = of.and_then(|of| self.reads.unread(at, of));
                Ok((at.clone(), of))
            }
            Kera::Except { fun, index, value } => {
                let (base, of) = self.go_unread(fun, env)?;
                let at = self.go(index, env)?;
                let (to, to_of) = self.go_unread(value, env)?;
                let Some(of) = of else {
                    if let Some(of) = to_of {
                        self.reads.settle(&of);
                    }
                    return Ok((update(base, at, to)?, None));
                };
                // Whether there is an entry to replace.
                if !Recorder::has_key(&of, &at) {
                    self.reads.domain_of(&of);
                }
                match update(base, at.clone(), to.clone()) {
                    Ok(out) => Ok((out, Some(Arc::new(Of::Over(of, at, to, to_of))))),
                    Err(e) => {
                        self.reads.settle(&of);
                        Err(e)
                    }
                }
            }
            Kera::Ite(c, t, e) => {
                if self.boolean(c, env)? {
                    self.go_unread(t, env)
                } else {
                    self.go_unread(e, env)
                }
            }
            Kera::Let { var, value, body } => self.go_let(var, value, body, env, true),
            Kera::Memo { vars, body, node } => self.memo(vars, body, *node, env, true),
            Kera::RecCall { name, args } => self.call(name.as_str(), args, env, true),
            _ => Ok((self.go(term, env)?, None)),
        }
    }

    /// Where the value of `n` came from, if that is not recorded: of a name
    /// that is not the state's, or of a variable the walk has assigned.
    #[inline]
    fn unread(&self, n: &Name, primed: bool) -> Option<std::sync::Arc<crate::reads::Of>> {
        if !self.reads.tracks() {
            return None;
        }
        if !self.is_state(n) {
            self.reads.names.get(n).cloned()
        } else if primed && !self.reads.left(n) {
            self.reads.assigned.get(n).cloned()
        } else {
            None
        }
    }

    /// Keep (or stop keeping) the values of recursive calls. The owner
    /// must [`Self::forget_calls`] whenever the state the evaluations read
    /// changes: a call's value is a function of its arguments **and the
    /// current state**.
    pub fn set_call_memo(&mut self, on: bool) {
        self.call_memo = on.then(HashMap::default);
    }

    /// Forget the kept call values: the state is about to change.
    pub fn forget_calls(&mut self) {
        if let Some(m) = self.call_memo.as_mut() {
            m.clear();
        }
    }

    /// Evaluate `term` in an environment the caller owns – the state's
    /// variables and whatever binders are in scope – and, for an action, a
    /// successor that may be **partial**: a primed state variable of
    /// `state_vars` missing from `next` is [`EvalErrorKind::Unassigned`].
    ///
    /// The explicit-state engine's guard: it evaluates the conjuncts of an
    /// action as it assigns the successor, and a conjunct that reads what
    /// is not yet assigned must say so rather than read the current state.
    ///
    /// # Errors
    ///
    /// Returns the reason the term could not be evaluated. Never guesses.
    pub fn eval_in(
        &mut self,
        term: &KeraRef,
        env: &mut Env,
        next: Option<&mut Env>,
        state_vars: &std::sync::Arc<Set<Name>>,
    ) -> Result<Value> {
        self.set_up(next, state_vars, |e| e.go(term, env))
    }

    /// [`Self::eval_in`], of a value to be assigned to the variable `n` whole:
    /// of a walk that is recorded, its reads may be left unrecorded, for
    /// [`Self::updates`] to ask.
    ///
    /// # Errors
    ///
    /// As [`Self::eval_in`].
    pub fn eval_to_assign(
        &mut self,
        n: &Name,
        term: &KeraRef,
        env: &mut Env,
        next: Option<&mut Env>,
        state_vars: &std::sync::Arc<Set<Name>>,
    ) -> Result<Value> {
        if !self.reads.tracks() {
            return self.eval_in(term, env, next, state_vars);
        }
        let (v, of) = self.set_up(next, state_vars, |e| e.go_unread(term, env))?;
        if let Some(of) = of {
            self.reads.assigned.insert(n.clone(), of);
        }
        Ok(v)
    }

    /// `go`, as [`Self::eval_in`] has the evaluator set up for it.
    fn set_up<T>(
        &mut self,
        next: Option<&mut Env>,
        state_vars: &std::sync::Arc<Set<Name>>,
        go: impl FnOnce(&mut Self) -> Result<T>,
    ) -> Result<T> {
        self.depth = 0;
        self.primed = false;
        self.strict_next = Some(std::sync::Arc::clone(state_vars));
        // The successor is lent, not copied: moved in for the evaluation and
        // back out after it, whatever its outcome. A copy per conjunct was
        // the engine's largest cost – the successor holds whole functions.
        let out = match next {
            Some(n) => {
                self.next = Some(std::mem::take(n));
                let out = go(self);
                if let Some(back) = self.next.take() {
                    *n = back;
                }
                out
            }
            None => {
                self.next = None;
                go(self)
            }
        };
        self.strict_next = None;
        out
    }

    /// Evaluate the calls of recursive operators ([`Kera::RecCall`]) with
    /// these definitions. Without them a call is an error naming it.
    #[must_use]
    pub fn with_recursive(
        mut self,
        defs: std::sync::Arc<HashMap<String, crate::kera::RecDef>>,
    ) -> Self {
        self.recursive = Some(defs);
        self
    }

    /// Override the nesting limit. A recursive operator nests once per call,
    /// so a deep recursion needs more than the default.
    #[must_use]
    pub fn with_max_depth(mut self, n: usize) -> Self {
        self.max_depth = n;
        self
    }

    /// Override the maximum set size.
    #[must_use]
    pub fn with_max_set(mut self, n: usize) -> Self {
        self.max_set = n;
        self
    }

    /// Evaluate a ground term.
    ///
    /// # Errors
    ///
    /// Returns the reason the term could not be evaluated. Never guesses.
    pub fn eval(&mut self, term: &KeraRef) -> Result<Value> {
        let mut env: Env = HashMap::default();
        self.depth = 0;
        self.next = None;
        self.primed = false;
        self.go(term, &mut env)
    }

    /// Evaluate a **state predicate** with the state variables bound.
    ///
    /// `Init` and an invariant are of this shape. `'` is still refused: there
    /// is no next state to read it from, and answering from the current one
    /// would silently check a different formula.
    ///
    /// # Errors
    ///
    /// Returns the reason the term could not be evaluated. Never guesses.
    pub fn eval_state(&mut self, term: &KeraRef, state: &Env) -> Result<Value> {
        let mut env = state.clone();
        self.depth = 0;
        self.next = None;
        self.primed = false;
        self.go(term, &mut env)
    }

    /// Evaluate an **action** between two states.
    ///
    /// `Next` is of this shape. An unprimed name reads `state`, and a name
    /// under a `'` reads `next` – which is what `'` means in TLA+: not a
    /// different variable, but the *same* expression evaluated in the
    /// successor state.
    ///
    /// # Errors
    ///
    /// Returns the reason the term could not be evaluated. Never guesses.
    pub fn eval_action(&mut self, term: &KeraRef, state: &Env, next: &Env) -> Result<Value> {
        let mut env = state.clone();
        self.depth = 0;
        self.next = Some(next.clone());
        self.primed = false;
        let out = self.go(term, &mut env);
        self.next = None;
        out
    }

    /// How many terms this evaluator has evaluated: what an evaluation cost,
    /// as the difference across it.
    #[must_use]
    pub fn work(&self) -> u64 {
        self.work
    }

    /// Variable `n` was read, primed or not, at `path`: recorded when it is
    /// the state's. What another name is bound to is a function of what was
    /// read before it.
    fn saw(&mut self, n: &Name, primed: bool, path: &[Value]) {
        if self.reads.on() && self.is_state(n) {
            self.reads.whole(n, primed, path);
        }
    }

    /// The value of `n` was read whole.
    #[inline]
    fn took(&mut self, n: &Name, primed: bool) {
        if self.reads.on() {
            self.took_recorded(n, primed);
        }
    }

    #[inline(never)]
    fn took_recorded(&mut self, n: &Name, primed: bool) {
        if let Some(of) = self.unread(n, primed) {
            self.reads.settle(&of);
        }
        self.saw(n, primed, &[]);
    }

    /// `n` is bound to a value that is nobody's but its own, by a consumer
    /// that enters the binder itself; what to hand [`Self::unshadow`] when it
    /// is bound again to what it was.
    #[inline]
    pub fn shadow(&mut self, n: &Name) -> crate::reads::Shadowed {
        crate::reads::Shadowed(self.reads.bind(n, None))
    }

    /// `n` is bound again to what it was before [`Self::shadow`].
    #[inline]
    pub fn unshadow(&mut self, n: &Name, of: crate::reads::Shadowed) {
        self.reads.bind(n, of.0);
    }

    /// What the value assigned to `n` in the walk being recorded changes of
    /// `n`'s: `None` where it is no update of it.
    pub fn updates(&mut self, n: &Name) -> Option<crate::reads::Updates> {
        self.reads.updates(n)
    }

    fn is_state(&self, n: &Name) -> bool {
        self.strict_next.as_ref().is_some_and(|v| v.contains(n))
    }

    /// The action of an `ENABLED a`, for one who knows the values of the
    /// names around it but not what they are: under the `LET`s in scope that
    /// it mentions, where it may prime one – `p'` is `p`'s definition read in
    /// the successor, not `p`'s value – or one has no value yet.
    fn under_lets(&self, a: &KeraRef, env: &Env, to: &InForce) -> Result<KeraRef> {
        if self.lets.is_empty() {
            return Ok(std::sync::Arc::clone(a));
        }
        let mut asked = to.asked.borrow_mut();
        let asked = asked
            .entry(std::sync::Arc::as_ptr(a))
            .or_insert_with(|| Asked {
                _held: std::sync::Arc::clone(a),
                names: names_in(a),
                plain: self.primes_variables_alone(a),
                under: Vec::new(),
            });
        // No binder over an `ENABLED` has a name by height, which is another
        // binder's too.
        let is_let = |n: &&Name| !n.is_by_height() && self.lets.contains_key(*n);
        let mut lets = asked.names.iter().filter(is_let).peekable();
        if lets.peek().is_none() {
            return Ok(std::sync::Arc::clone(a));
        }
        let mut todo: Vec<Name> = lets.cloned().collect();
        if asked.plain && todo.iter().all(|n| env.contains_key(n)) {
            return Ok(std::sync::Arc::clone(a));
        }
        // With the `LET`s their definitions mention.
        let mut lets: Vec<(Name, KeraRef, Vec<Name>)> = Vec::new();
        while let Some(n) = todo.pop() {
            if lets.iter().any(|(m, ..)| *m == n) {
                continue;
            }
            let Some(entry) = self.lets.get(&n) else {
                continue;
            };
            let mut names = names_in(&entry.value);
            names.retain(|n| is_let(&n));
            todo.extend(names.iter().cloned());
            lets.push((n, std::sync::Arc::clone(&entry.value), names));
        }
        let same = |of: &[KeraRef]| {
            of.len() == lets.len()
                && of
                    .iter()
                    .zip(&lets)
                    .all(|(v, (_, w, _))| std::sync::Arc::ptr_eq(v, w))
        };
        if let Some((_, term)) = asked.under.iter().find(|(of, _)| same(of)) {
            return Ok(std::sync::Arc::clone(term));
        }
        let of = lets
            .iter()
            .map(|(_, v, _)| std::sync::Arc::clone(v))
            .collect();
        // Innermost first: one that no other left mentions.
        let mut term = std::sync::Arc::clone(a);
        while !lets.is_empty() {
            let Some(i) = (0..lets.len())
                .find(|&i| !lets.iter().any(|(_, _, names)| names.contains(&lets[i].0)))
            else {
                return Err(EvalErrorKind::Unsupported(
                    "`ENABLED` under a `LET` defined by itself".into(),
                ));
            };
            let (var, value, _) = lets.swap_remove(i);
            term = Kera::Let {
                var,
                value,
                body: term,
            }
            .rc();
        }
        asked.under.push((of, std::sync::Arc::clone(&term)));
        Ok(term)
    }

    /// Whether `t` primes variables of the state alone: a name around it then
    /// stands for its value wherever it is in it.
    fn primes_variables_alone(&self, t: &KeraRef) -> bool {
        let mut seen: Set<*const Kera> = Set::default();
        let mut stack = vec![t];
        while let Some(t) = stack.pop() {
            if !seen.insert(std::sync::Arc::as_ptr(t)) {
                continue;
            }
            match t.as_ref() {
                Kera::Prime(x) if matches!(x.as_ref(), Kera::Var(n) if self.is_state(n)) => {}
                Kera::Prime(_) => return false,
                _ => stack.extend(t.children()),
            }
        }
        true
    }

    /// The state variables `t` names, those of the recursive operators it
    /// calls included, in the order of their names: kept by the term.
    fn state_names(&mut self, t: &KeraRef) -> std::sync::Arc<[Name]> {
        let at = std::sync::Arc::as_ptr(t);
        if let Some((_, names)) = self.named.get(&at) {
            return std::sync::Arc::clone(names);
        }
        let mut names: Vec<Name> = Vec::new();
        let mut called: Set<&str> = Set::default();
        let mut seen: Set<*const Kera> = Set::default();
        let mut stack = vec![t];
        while let Some(t) = stack.pop() {
            if !seen.insert(std::sync::Arc::as_ptr(t)) {
                continue;
            }
            match t.as_ref() {
                Kera::Var(n) if self.is_state(n) => names.push(n.clone()),
                // One with no definition is an error whatever the state.
                Kera::RecCall { name, .. } if called.insert(name.as_str()) => stack.extend(
                    self.recursive
                        .as_ref()
                        .and_then(|defs| defs.get(name.as_str()))
                        .map(|def| &def.body),
                ),
                _ => {}
            }
            stack.extend(t.children());
        }
        names.sort();
        names.dedup();
        let names: std::sync::Arc<[Name]> = names.into();
        self.named.insert(
            at,
            (std::sync::Arc::clone(t), std::sync::Arc::clone(&names)),
        );
        names
    }

    /// `x' = x` of a state variable, the way `UNCHANGED x` is lowered: one
    /// question of the step, whatever `x` is. `None` for any other two terms.
    fn unchanged(&mut self, a: &KeraRef, b: &KeraRef, env: &Env) -> Option<bool> {
        let (Kera::Prime(a), Kera::Var(n)) = (a.as_ref(), b.as_ref()) else {
            return None;
        };
        if self.primed || !matches!(a.as_ref(), Kera::Var(m) if m == n) || !self.is_state(n) {
            return None;
        }
        let same = self.next.as_ref()?.get(n)? == env.get(n)?;
        if self.reads.on() {
            if let Some(of) = self.unread(n, true) {
                self.reads.settle(&of);
            }
            self.reads.same(n);
        }
        Some(same)
    }

    fn go(&mut self, term: &KeraRef, env: &mut Env) -> Result<Value> {
        self.depth += 1;
        self.work += 1;
        if self.depth > self.max_depth {
            self.depth -= 1;
            return Err(EvalErrorKind::DepthLimit {
                limit: self.max_depth,
            });
        }
        let out = self.go_inner(term, env);
        self.depth -= 1;
        out
    }

    fn go_inner(&mut self, term: &KeraRef, env: &mut Env) -> Result<Value> {
        // The stack budget, every eighth level rather than every step: a
        // level's frames between two of these are a few kilobytes, and the
        // budget's reserve is 128 KiB, so seven levels past the budget's
        // mark cannot overrun the stack before the next check refuses –
        // and this is the hottest statement of the search. `go` is the one
        // caller, and it counts the level.
        if self.depth & 0b111 == 0 {
            nixie_base::stack_guard!(Err(EvalErrorKind::StackBudgetExhausted));
        }
        match term.as_ref() {
            Kera::Bool(b) => Ok(Value::Bool(*b)),
            Kera::Str(s) => Ok(Value::Str(s.clone())),
            // One digit, as most are.
            Kera::Int(d) if d.len() == 1 && d.as_bytes()[0].is_ascii_digit() => {
                Ok(Value::Int(i128::from(d.as_bytes()[0] - b'0')))
            }
            Kera::Int(d) => d
                .parse::<i128>()
                .map(Value::Int)
                .map_err(|_| EvalErrorKind::Overflow(format!("the literal {d}"))),
            // Under a `'`, a *state variable* takes its successor value. The
            // successor map is consulted first and the ordinary environment
            // second, which is the only order that can be right: a state
            // variable is in both, and reading `env` first would hand back the
            // value before the step.
            //
            // A binder's variable is not in the successor map, so it falls
            // through – and cannot collide with a state variable's name
            // either, because lowering renames every binder uniquely. A
            // `CONSTANT` falls through for the same reason and is unchanged by
            // the step, which is what a constant is.
            Kera::Var(n) => {
                if self.primed
                    && let Some(next) = self.next.as_ref()
                {
                    if let Some(v) = next.get(n) {
                        let v = v.clone();
                        self.took(n, true);
                        return Ok(v);
                    }
                    if self
                        .strict_next
                        .as_ref()
                        .is_some_and(|vars| vars.contains(n))
                    {
                        return Err(EvalErrorKind::Unassigned(n.to_string()));
                    }
                }
                // A `LET` binding declared outside a `'` and read under one is
                // its definition read in the successor (`LET s == f(x) IN s'`
                // is `f(x')`), never the value forced and kept for an
                // unprimed read. One declared under the `'` is forced there,
                // and what it keeps is already the successor's.
                if self.primed
                    && let Some(entry) = self.declared_outside(n).cloned()
                {
                    return self.go(&entry.value, env);
                }
                if let Some(v) = env.get(n) {
                    let v = v.clone();
                    self.took(n, false);
                    return Ok(v);
                }
                let (v, of) = self
                    .force_let(n, env)?
                    .ok_or_else(|| EvalErrorKind::FreeName(n.to_string()))?;
                if let Some(of) = of {
                    self.reads.settle(&of);
                }
                Ok(v)
            }
            Kera::Prime(a) => {
                if self.next.is_none() {
                    return Err(EvalErrorKind::Unsupported(
                        "`'` outside an action (there is no next state to read)".into(),
                    ));
                }
                // TLA+ has no `x''`: priming is not an operator that composes,
                // it selects the successor state, and there is only one.
                if self.primed {
                    return Err(EvalErrorKind::Unsupported(
                        "`''` (TLA+ has no double prime)".into(),
                    ));
                }
                self.primed = true;
                let out = self.go(a, env);
                self.primed = false;
                out
            }
            Kera::Opaque(n, args) if n.as_str() == "FunAsSeq" && args.len() == 2 => {
                // The cast, as the replay oracle reads it: the function's
                // `1..len` prefix as a sequence value. `len` beyond the
                // function's domain reads an undefined position – refused,
                // not defaulted, the same honesty the encoding applies.
                let func = self.go(&args[0], env)?;
                let len = self.go(&args[1], env)?;
                let Value::Int(n) = len else {
                    return Err(EvalErrorKind::Type {
                        expected: "an integer length".into(),
                        found: len.kind().into(),
                    });
                };
                let n = usize::try_from(n).map_err(|_| {
                    EvalErrorKind::Unsupported("a `FunAsSeq` length below zero".into())
                })?;
                let mut out = Vec::with_capacity(n);
                for i in 1..=n {
                    let v = apply(&func, &Value::Int(i as i128))?;
                    out.push(v);
                }
                Ok(Value::tuple(out))
            }
            // `Guess(S)`: in the replay, the smallest member of `S` – the
            // reading `CHOOSE x \in S : TRUE` has here, and one of the picks
            // Apalache's rule allows; of an empty `S`, Apalache's default
            // value of the element type is the only one, and only the scalar
            // defaults can be named here (`0`, `FALSE`, the empty set). A
            // trace whose replay hinges on another pick fails replay honestly.
            Kera::Opaque(n, args) if n.as_str() == "Guess" && args.len() == 1 => {
                let set = self.set_of(&args[0], env)?;
                set.iter()
                    .next()
                    .cloned()
                    .or_else(|| {
                        // An empty set of sets has the empty set for its default;
                        // any other empty set, `0` – the integer default. A
                        // Boolean guess of the empty set has no name here.
                        match self.go(&args[0], env) {
                            Ok(Value::Set(members))
                                if members.iter().all(|v| matches!(v, Value::Set(_)))
                                    && !members.is_empty() =>
                            {
                                Some(Value::Set(Default::default()))
                            }
                            _ => Some(Value::Int(0)),
                        }
                    })
                    .ok_or_else(|| {
                        EvalErrorKind::Unsupported(
                            "`Guess` of the empty set (its default value is not one to name)"
                                .into(),
                        )
                    })
            }
            // A recursive operator's call: the arguments in the caller's
            // environment, then the body with the parameters bound to them –
            // in the same mode, so a call under `'` reads its body in the
            // successor state, which is what `F(a)'` means. Each binding is
            // restored on the way out: a recursive call rebinds the
            // parameters (and the body's binders) of the call it is inside.
            Kera::RecCall { name, args } => Ok(self.call(name.as_str(), args, env, false)?.0),
            // `LET var == value IN body`: the binding in scope for the body,
            // forced on its first use and kept – a call inside the body
            // that enters the same `LET` again shadows it, and is undone.
            // Kept whatever it reads: the binding is evaluated here as a
            // value, its scope is this one evaluation, and the successor is
            // fixed for that (the enumeration, which changes it as it
            // branches, walks a conjunct-level `LET` by `bind_lazy`).
            Kera::Let { var, value, body } => Ok(self.go_let(var, value, body, env, false)?.0),
            Kera::Value(v) => Ok(Value::clone(v)),
            // `ENABLED A`: a state predicate – read in the current state,
            // never under a `'` – answered by the oracle in force.
            Kera::Enabled(a) => {
                if self.primed {
                    return Err(EvalErrorKind::Unsupported("`ENABLED` under a `'`".into()));
                }
                let Some(to) = ENABLED_IN_FORCE.with(|t| t.borrow().clone()) else {
                    return Err(EvalErrorKind::Unsupported(
                        "`ENABLED` with no successor enumeration to answer it".into(),
                    ));
                };
                let a = self.under_lets(a, env, &to)?;
                // The oracle evaluates with evaluators of its own: it may
                // have read any variable the action names.
                if self.reads.on() {
                    self.reads.settle_all();
                    for n in self.state_names(&a).iter() {
                        self.reads.whole(n, false, &[]);
                    }
                }
                let (enabled, work) = (to.oracle)(&a, env).map_err(EvalErrorKind::Unsupported)?;
                self.work += work;
                Ok(Value::Bool(enabled))
            }
            Kera::Opaque(n, args) => {
                let mut vals = Vec::with_capacity(args.len());
                for a in args {
                    vals.push(self.go(a, env)?);
                }
                standard_operator(n.as_str(), &vals)
            }
            // `CHOOSE x \\in S : P` – deterministic here, as the *replay*
            // oracle needs it to be. TLA+ leaves the element unspecified but
            // fixed; this evaluator fixes it as the smallest member of the
            // filter in `Value`'s order, which is one legitimate reading and
            // is stable across runs (a hash-ordered choice would make the
            // differential corpus nondeterministic). The encoding is free to
            // pick a different member – congruence only forces *equal filters
            // to equal values* – so a trace whose replay hinges on which
            // member was picked still fails replay honestly.
            Kera::Choose { var, set, body } => {
                let all: Vec<Value> = self.set_of(set, env)?.iter().cloned().collect();
                let mut candidates = Vec::new();
                for v in all {
                    let keep = self
                        .with_bound(var, v.clone(), env, |e, en| e.boolean(body, en))
                        .unwrap_or(false);
                    if keep {
                        candidates.push(v);
                    }
                }
                candidates.into_iter().next().ok_or_else(|| {
                    EvalErrorKind::Unsupported(
                        "`CHOOSE` over an empty filter (TLA+ leaves the value unspecified)".into(),
                    )
                })
            }
            // The fresh-value idiom, `CHOOSE x : x \\notin S`: a value
            // outside `S`, fixed. For a finite integer set the smallest
            // non-negative non-member is one such value; anything else has
            // no value this evaluator can name.
            Kera::ChooseUnbounded { var, body } => {
                if let Kera::Not(inner) = body.as_ref()
                    && let Kera::In(x, s) = inner.as_ref()
                    && matches!(x.as_ref(), Kera::Var(n) if n == var)
                {
                    let members = self.set_of(s, env)?;
                    let mut candidate: i128 = 0;
                    loop {
                        let v = Value::Int(candidate);
                        if !members.contains(&v) {
                            return Ok(v);
                        }
                        candidate = candidate.saturating_add(1);
                    }
                }
                Err(EvalErrorKind::Unsupported(
                    "an unbounded `CHOOSE` whose predicate is not the fresh-value idiom".into(),
                ))
            }

            Kera::Not(a) => Ok(Value::Bool(!self.boolean(a, env)?)),
            Kera::And(xs) => {
                for x in xs {
                    if !self.boolean(x, env)? {
                        return Ok(Value::Bool(false));
                    }
                }
                Ok(Value::Bool(true))
            }
            Kera::Or(xs) => {
                for x in xs {
                    if self.boolean(x, env)? {
                        return Ok(Value::Bool(true));
                    }
                }
                Ok(Value::Bool(false))
            }
            Kera::Ite(c, t, e) => {
                if self.boolean(c, env)? {
                    self.go(t, env)
                } else {
                    self.go(e, env)
                }
            }

            // `v = Gen(n)` (and `Gen(n) = v`): Apalache's generator denotes
            // *some* value of its type, and the concrete `v` a candidate
            // trace carries is one, so the equality holds for it – the replay
            // asks whether a behaviour exists, and here it does. The other
            // uses of a generator (`Gen(2) + 1`) name no one value and stay
            // unevaluated: a trace whose replay hinges on one is `Unknown`,
            // not confirmed.
            Kera::Eq(a, b)
                if matches!(a.as_ref(), Kera::Opaque(n, _) if n.as_str() == "Gen")
                    || matches!(b.as_ref(), Kera::Opaque(n, _) if n.as_str() == "Gen") =>
            {
                let other = if matches!(a.as_ref(), Kera::Opaque(n, _) if n.as_str() == "Gen") {
                    b
                } else {
                    a
                };
                self.go(other, env)?;
                Ok(Value::Bool(true))
            }
            // The left side first, as written – but a string or a Boolean
            // has nothing to fail, and the other side is read in place.
            Kera::Eq(a, b) => Ok(Value::Bool(match (a.as_ref(), b.as_ref()) {
                (_, Kera::Str(n)) => {
                    self.with_value(a, env, |v| matches!(v, Value::Str(x) if x == n))?
                }
                (_, Kera::Bool(n)) => {
                    self.with_value(a, env, |v| matches!(v, Value::Bool(x) if x == n))?
                }
                (_, Kera::Value(w)) => self.with_value(a, env, |v| *v == **w)?,
                _ => {
                    if let Some(same) = self.unchanged(a, b, env) {
                        same
                    } else {
                        let x = self.go(a, env)?;
                        self.with_value(b, env, |y| x == *y)?
                    }
                }
            })),
            // `x \in Nat` is decidable even though `Nat` is not a value this
            // evaluator can build. The standard infinite sets have no finite
            // extension, so they are answered by the *kind* of the value
            // rather than by membership in a set – which is the only thing
            // they are ever used for in a state predicate, and the whole
            // reason a specification may say `x \in Nat` at all.
            //
            // They stay unavailable everywhere else: `Nat` as a value, or as
            // the range of a quantifier, is still refused rather than
            // approximated by some finite prefix.
            Kera::In(a, b) if standard_infinite_set(b).is_some() => {
                let x = self.go(a, env)?;
                let Some(which) = standard_infinite_set(b) else {
                    return Err(EvalErrorKind::Unsupported("a standard set".into()));
                };
                Ok(Value::Bool(match (which, &x) {
                    ("Nat", Value::Int(i)) => *i >= 0,
                    ("Int", Value::Int(_)) => true,
                    // TLA+'s `Real` contains every integer. A genuine real is
                    // not a value this evaluator has, so the answer is exact
                    // for everything it can be asked about.
                    ("Real", Value::Int(_)) => true,
                    ("STRING", Value::Str(_)) => true,
                    _ => false,
                }))
            }
            // `f \in [S -> T]` is answered structurally – the domain is `S`
            // and every value on it is in `T` – because the function set
            // itself is not a value this evaluator can build, and enumerating
            // one would be both impossible and unnecessary. This mirrors the
            // encoder's `FunSet` membership arm exactly, which is the point:
            // the encoder and the replay must agree on what the predicate
            // *says*, or every trace through one reads as a counterexample to
            // the other.
            // `s \in Seq(S)`, pointwise – the mirror of the encoder's arm,
            // so a trace the encoder found replays. `Seq` is not a value
            // this evaluator can build either; the elements are the whole
            // question, and a literal tuple's elements are right there.
            Kera::In(a, s) if matches!(s.as_ref(), Kera::Opaque(n, xs) if n.as_str() == "Seq" && xs.len() == 1) =>
            {
                let Kera::Opaque(_, xs) = s.as_ref() else {
                    return Err(EvalErrorKind::Unsupported("Seq".into()));
                };
                let inner = std::sync::Arc::clone(&xs[0]);
                let v = self.go(a, env)?;
                let Value::Tuple(parts) = &v else {
                    return Err(EvalErrorKind::Type {
                        expected: "a sequence".into(),
                        found: v.kind().into(),
                    });
                };
                for p in parts.iter() {
                    if !value_in_set(self, p.clone(), &inner, env)? {
                        return Ok(Value::Bool(false));
                    }
                }
                Ok(Value::Bool(true))
            }
            // Membership in a variable's set (or in an entry of a
            // variable's function), by reference.
            Kera::In(a, b)
                if matches!(b.as_ref(), Kera::Var(_) | Kera::Prime(_) | Kera::FunApp(..))
                    && standard_infinite_set(b).is_none() =>
            {
                let x = self.go(a, env)?;
                let found = self.path_with(b, env, Some(&x), &|at| match at {
                    Value::Set(m) => Ok(m.contains(&x)),
                    other => Err(EvalErrorKind::Type {
                        expected: "a set".into(),
                        found: other.kind().into(),
                    }),
                })?;
                match found {
                    Some(answer) => Ok(Value::Bool(answer?)),
                    None => Ok(Value::Bool(value_in_set(self, x, b, env)?)),
                }
            }
            Kera::In(a, b) => {
                let x = self.go(a, env)?;
                Ok(Value::Bool(value_in_set(self, x, b, env)?))
            }

            Kera::Forall { var, set, body } => {
                let set = self.set_of(set, env)?;
                Ok(Value::Bool(!self.any_member(var, &set, body, false, env)?))
            }
            Kera::Exists { var, set, body } => {
                let set = self.set_of(set, env)?;
                Ok(Value::Bool(self.any_member(var, &set, body, true, env)?))
            }

            Kera::SetEnum(xs) => {
                let mut out = Vec::with_capacity(xs.len());
                for x in xs {
                    out.push(self.go(x, env)?);
                }
                let out = crate::value::Members::from_vec(out);
                self.check_set(&out)?;
                Ok(Value::set_of_members(out))
            }
            Kera::Filter { var, set, pred } => {
                // A filter over a **standard infinite set** has a finite
                // value exactly when its predicate bounds the binder by
                // ground literals – `{v \in Int : v >= 0 /\ v <= 50}`,
                // Apalache's `Range` idiom. That ground range is enumerated
                // and every element is still tested by the predicate, so a
                // bound read wrongly could only ever offer a non-member
                // (which the test then drops), never lose one. Without a
                // two-sided bound the base really is infinite, and the
                // refusal stands.
                let members: Vec<Value> = if let Some(which) = standard_infinite_set(set) {
                    let Some((lo, hi)) = crate::kera::bounded_int_range(var, pred, which == "Nat")
                    else {
                        return Err(EvalErrorKind::Unsupported(
                            "a filter over an infinite set without two-sided ground bounds".into(),
                        ));
                    };
                    if hi - lo > self.max_set as i128 {
                        return Err(EvalErrorKind::SetTooLarge {
                            limit: self.max_set,
                        });
                    }
                    (lo..=hi).map(Value::Int).collect()
                } else {
                    self.set_of(set, env)?.iter().cloned().collect()
                };
                // Members in order, a subsequence of them kept: sorted already.
                let mut out = Vec::new();
                for v in members {
                    if self.with_bound(var, v.clone(), env, |e, en| e.boolean(pred, en))? {
                        out.push(v);
                    }
                }
                let out = crate::value::Members::from_vec(out);
                self.check_set(&out)?;
                Ok(Value::set_of_members(out))
            }
            Kera::Map { var, set, expr } => {
                let members = self.set_of(set, env)?;
                let mut out = Vec::with_capacity(members.len());
                for v in members.iter().cloned() {
                    out.push(self.with_bound(var, v, env, |e, en| e.go(expr, en))?);
                }
                let out = crate::value::Members::from_vec(out);
                self.check_set(&out)?;
                Ok(Value::set_of_members(out))
            }
            // A fold, the one standard operator that takes an operator.
            //
            // TLA+ leaves the *order* of a fold over a set unspecified, so the
            // result is only well defined when the operator is associative and
            // commutative. Apalache does not check that and neither does this;
            // what this does guarantee is that the order is **deterministic**,
            // because `Value` is ordered and the members come out of a
            // `BTreeSet`. An evaluator whose answer depended on hash order
            // would be useless as a differential oracle against TLC.
            Kera::Fold(it) => {
                let crate::kera::Fold {
                    over,
                    acc,
                    elem,
                    base,
                    collection,
                    body,
                } = &**it;
                let items: Vec<Value> = match over {
                    FoldOver::Set => self.set_of(collection, env)?.iter().cloned().collect(),
                    FoldOver::SeqLeft => match self.go(collection, env)? {
                        Value::Tuple(items) => Arc::unwrap_or_clone(items),
                        other => {
                            return Err(EvalErrorKind::Type {
                                expected: "a sequence".into(),
                                found: other.kind().into(),
                            });
                        }
                    },
                };
                let mut a = self.go(base, env)?;
                for item in items {
                    a = self.with_bound(acc, a, env, |e, en| {
                        e.with_bound(elem, item, en, |e2, en2| e2.go(body, en2))
                    })?;
                }
                Ok(a)
            }
            // `f[x \in S] == … f[…] …`, evaluated by **repeated refinement**
            // rather than by recursion: start with the function undefined
            // everywhere and keep re-evaluating every point until nothing
            // changes. A point whose body needs a value not worked out yet
            // simply fails that round and is retried in the next one, so the
            // order the definition depends on does not have to be guessed.
            //
            // It terminates because each round either defines a new point or
            // stops, and there are finitely many points. A definition that is
            // not well founded – `f[x] == f[x] + 1` – defines nothing, and is
            // reported rather than looped on.
            Kera::RecFun(it) => {
                let crate::kera::RecFun {
                    name,
                    var,
                    set,
                    body,
                } = &**it;
                let domain: Vec<Value> = self.set_of(set, env)?.iter().cloned().collect();
                let mut known: BTreeMap<Value, Value> = BTreeMap::new();
                loop {
                    let mut progress = false;
                    for k in &domain {
                        if known.contains_key(k) {
                            continue;
                        }
                        let partial = Value::fun(known.clone());
                        let got = self.with_bound(name, partial, env, |e, en| {
                            e.with_bound(var, k.clone(), en, |e2, en2| e2.go(body, en2))
                        });
                        if let Ok(v) = got {
                            known.insert(k.clone(), v);
                            progress = true;
                        }
                    }
                    if known.len() == domain.len() {
                        break;
                    }
                    if !progress {
                        return Err(EvalErrorKind::Unsupported(
                            "a recursive function that is not well founded".into(),
                        ));
                    }
                }
                Ok(Value::fun(known))
            }
            Kera::SetBin(op, a, b) => {
                let x = self.set_of(a, env)?;
                let y = self.set_of(b, env)?;
                let out = match op {
                    SetOp::Union => x.union(&y),
                    SetOp::Intersect => x.intersection(&y),
                    SetOp::Difference => x.difference(&y),
                };
                self.check_set(&out)?;
                Ok(Value::set_of_members(out))
            }
            Kera::Powerset(a) => {
                let base: Vec<Value> = self.set_of(a, env)?.iter().cloned().collect();
                if base.len() > 16 {
                    return Err(EvalErrorKind::SetTooLarge {
                        limit: self.max_set,
                    });
                }
                let mut out = Vec::with_capacity(1 << base.len());
                for mask in 0u32..(1u32 << base.len()) {
                    // A subsequence of sorted members: sorted.
                    let subset: Vec<Value> = base
                        .iter()
                        .enumerate()
                        .filter(|(i, _)| mask & (1 << i) != 0)
                        .map(|(_, v)| v.clone())
                        .collect();
                    out.push(Value::set_of_members(crate::value::Members::from_vec(
                        subset,
                    )));
                }
                Ok(Value::set_of_members(crate::value::Members::from_vec(out)))
            }
            Kera::BigUnion(a) => {
                let outer = self.set_of(a, env)?;
                let mut out = Vec::new();
                for s in outer.iter() {
                    let Value::Set(inner) = s else {
                        return Err(EvalErrorKind::Type {
                            expected: "a set of sets".into(),
                            found: s.kind().into(),
                        });
                    };
                    out.extend(inner.iter().cloned());
                }
                let out = crate::value::Members::from_vec(out);
                self.check_set(&out)?;
                Ok(Value::set_of_members(out))
            }
            Kera::Range(a, b) => {
                let lo = self.integer(a, env)?;
                let hi = self.integer(b, env)?;
                if hi < lo {
                    return Ok(Value::set([]));
                }
                let n = hi
                    .checked_sub(lo)
                    .ok_or_else(|| EvalErrorKind::Overflow("a range".into()))?;
                if n >= self.max_set as i128 {
                    return Err(EvalErrorKind::SetTooLarge {
                        limit: self.max_set,
                    });
                }
                Ok(Value::set_of_members(crate::value::Members::interval(
                    lo, hi,
                )))
            }
            Kera::Times(parts) => {
                let sets: Vec<Vec<Value>> = parts
                    .iter()
                    .map(|p| self.set_of(p, env).map(|s| s.iter().cloned().collect()))
                    .collect::<Result<_>>()?;
                let mut acc: Vec<Vec<Value>> = vec![Vec::new()];
                for s in &sets {
                    let mut next = Vec::new();
                    for prefix in &acc {
                        for v in s {
                            let mut p = prefix.clone();
                            p.push(v.clone());
                            next.push(p);
                        }
                    }
                    if next.len() > self.max_set {
                        return Err(EvalErrorKind::SetTooLarge {
                            limit: self.max_set,
                        });
                    }
                    acc = next;
                }
                Ok(Value::set(acc.into_iter().map(Value::tuple)))
            }

            Kera::Tuple(xs) => {
                let mut out = Vec::with_capacity(xs.len());
                for x in xs {
                    out.push(self.go(x, env)?);
                }
                Ok(Value::tuple(out))
            }
            Kera::Record(fs) => {
                let mut out = crate::value::Fields::new();
                for (k, v) in fs {
                    out.insert(k.clone(), self.go(v, env)?);
                }
                Ok(Value::record(out))
            }
            Kera::Variant { tag, value } => Ok(Value::Variant(
                tag.as_str().to_string(),
                Box::new(self.go(value, env)?),
            )),
            Kera::VariantTag(v) => match self.go(v, env)? {
                Value::Variant(tag, _) => Ok(Value::str(tag)),
                other => Err(EvalErrorKind::Type {
                    expected: "a variant".into(),
                    found: other.kind().into(),
                }),
            },
            Kera::VariantGet {
                tag,
                value,
                or_else,
            } => match self.go(value, env)? {
                Value::Variant(t, payload) => {
                    if t == tag.as_str() {
                        Ok(*payload)
                    } else if let Some(e) = or_else {
                        self.go(e, env)
                    } else {
                        // The unsafe read on the wrong tag: TLA+ leaves the
                        // value unspecified and Apalache returns "some value"
                        // of the payload type. The evaluator refuses rather
                        // than inventing one – a replay that hinges on an
                        // invented value is not a replay.
                        Err(EvalErrorKind::Unsupported(
                            "`VariantGetUnsafe` on the wrong tag (the value is unspecified)".into(),
                        ))
                    }
                }
                other => Err(EvalErrorKind::Type {
                    expected: "a variant".into(),
                    found: other.kind().into(),
                }),
            },
            Kera::VariantFilter { tag, set } => {
                let members = self.set_of(set, env)?;
                let mut out = Vec::new();
                for m in members.iter().cloned() {
                    if let Value::Variant(t, payload) = m
                        && t == tag.as_str()
                    {
                        out.push(*payload);
                    }
                }
                Ok(Value::set_of_members(crate::value::Members::from_vec(out)))
            }
            Kera::RecordSet(fs) => {
                let mut acc: Vec<crate::value::Fields> = vec![crate::value::Fields::new()];
                for (k, v) in fs {
                    let choices = self.set_of(v, env)?;
                    let mut next = Vec::new();
                    for prefix in &acc {
                        for c in choices.iter() {
                            let mut p = prefix.clone();
                            p.insert(k.clone(), c.clone());
                            next.push(p);
                        }
                    }
                    if next.len() > self.max_set {
                        return Err(EvalErrorKind::SetTooLarge {
                            limit: self.max_set,
                        });
                    }
                    acc = next;
                }
                Ok(Value::set(acc.into_iter().map(Value::record)))
            }

            Kera::FunDef { var, set, body } => {
                let mut out = BTreeMap::new();
                for v in self.set_of(set, env)?.iter().cloned() {
                    let r = self.with_bound(var, v.clone(), env, |e, en| e.go(body, en))?;
                    out.insert(v, r);
                    if out.len() > self.max_set {
                        return Err(EvalErrorKind::SetTooLarge {
                            limit: self.max_set,
                        });
                    }
                }
                Ok(Value::fun(out))
            }
            Kera::FunApp(f, a) => {
                // `v[a]…[k]` (a record field is the same): the indices
                // evaluated, then a walk by reference into the variable's
                // value, cloning only what the path reaches. Reading the
                // whole function to take one entry of it made every
                // `cap[c].rights` a copy of `cap`.
                if let Some(out) = self.path_with(term, env, None, &Value::clone)? {
                    return Ok(out);
                }
                let func = self.go(f, env)?;
                let arg = self.go(a, env)?;
                apply(&func, &arg)
            }
            Kera::Domain(f) if self.root_of(f).is_some() => {
                if self.reads.on()
                    && let Some((n, primed)) = self.root_of(f)
                    && self.is_state(n)
                {
                    self.reads.domain(n, primed);
                }
                let forced;
                let v = if self.reads.tracks()
                    && let Kera::Var(n) = f.as_ref()
                    && !self.primed
                    && !self.is_state(n)
                {
                    let (v, of) = self.go_unread(f, env)?;
                    if let Some(of) = of {
                        self.reads.domain_of(&of);
                    }
                    forced = v;
                    &forced
                } else if let Some((n, true)) = self.root_of(f)
                    && let Some(of) = self.unread(n, true)
                    && let Some(v) = self.var_ref(f, env)?.cloned()
                {
                    self.reads.domain_of(&of);
                    forced = v;
                    &forced
                } else if let Some(v) = self.var_ref(f, env)? {
                    v
                } else {
                    forced = self.go(f, env)?;
                    &forced
                };
                Ok(match v {
                    Value::Fun(m) => Value::set(m.keys().cloned()),
                    Value::Tuple(xs) => Value::set((1..=xs.len() as i128).map(Value::Int)),
                    Value::Record(fs) => Value::set(fs.keys().map(|k| Value::Str(k.clone()))),
                    other => {
                        return Err(EvalErrorKind::Type {
                            expected: "a function".into(),
                            found: other.kind().into(),
                        });
                    }
                })
            }
            Kera::Domain(f) => match self.go(f, env)? {
                Value::Fun(m) => Ok(Value::set(m.keys().cloned())),
                Value::Tuple(xs) => Ok(Value::set((1..=xs.len() as i128).map(Value::Int))),
                Value::Record(fs) => Ok(Value::set(fs.keys().map(|k| Value::Str(k.clone())))),
                other => Err(EvalErrorKind::Type {
                    expected: "a function".into(),
                    found: other.kind().into(),
                }),
            },
            Kera::Memo { vars, body, node } => Ok(self.memo(vars, body, *node, env, false)?.0),
            Kera::Except { fun, index, value } => {
                let base = self.go(fun, env)?;
                let at = self.go(index, env)?;
                let to = self.go(value, env)?;
                update(base, at, to)
            }
            Kera::FunSet { set, cod } => {
                let dom: Vec<Value> = self.set_of(set, env)?.iter().cloned().collect();
                let range: Vec<Value> = self.set_of(cod, env)?.iter().cloned().collect();
                let total = range.len().checked_pow(dom.len() as u32);
                if total.is_none_or(|t| t > self.max_set) {
                    return Err(EvalErrorKind::SetTooLarge {
                        limit: self.max_set,
                    });
                }
                let mut acc: Vec<BTreeMap<Value, Value>> = vec![BTreeMap::new()];
                for d in &dom {
                    let mut next = Vec::new();
                    for prefix in &acc {
                        for r in &range {
                            let mut p = prefix.clone();
                            p.insert(d.clone(), r.clone());
                            next.push(p);
                        }
                    }
                    acc = next;
                }
                // `Value::fun`, not the bare variant: a member on `1..n` is a
                // tuple, as every other function on `1..n` is, or it is not
                // equal to one.
                Ok(Value::set(acc.into_iter().map(Value::fun)))
            }

            Kera::Neg(a) => {
                Ok(Value::Int(self.integer(a, env)?.checked_neg().ok_or_else(
                    || EvalErrorKind::Overflow("negation".into()),
                )?))
            }
            Kera::Arith(op, a, b) => {
                let x = self.integer(a, env)?;
                let y = self.integer(b, env)?;
                arith(*op, x, y)
            }
            Kera::Cmp(op, a, b) => {
                let x = self.integer(a, env)?;
                let y = self.integer(b, env)?;
                Ok(Value::Bool(match op {
                    CmpOp::Lt => x < y,
                    CmpOp::Le => x <= y,
                    CmpOp::Gt => x > y,
                    CmpOp::Ge => x >= y,
                }))
            }
        }
    }

    /// The variable a term reads, primed or not: `x`, `x'`, under the mode
    /// in force.
    fn root_of<'t>(&self, t: &'t KeraRef) -> Option<(&'t Name, bool)> {
        match t.as_ref() {
            Kera::Var(n) => Some((n, self.primed)),
            Kera::Prime(inner) if self.next.is_some() && !self.primed => match inner.as_ref() {
                Kera::Var(n) => Some((n, true)),
                _ => None,
            },
            _ => None,
        }
    }

    /// A reference to the value a variable term reads: the successor's for
    /// a primed state variable, the environment's otherwise – the lookup
    /// [`Kera::Var`] makes, without the copy. `None` when `t` is not a
    /// variable term.
    fn var_ref<'e>(&'e self, t: &KeraRef, env: &'e Env) -> Result<Option<&'e Value>> {
        let Some((n, primed)) = self.root_of(t) else {
            return Ok(None);
        };
        if primed && let Some(next) = self.next.as_ref() {
            if let Some(v) = next.get(n) {
                return Ok(Some(v));
            }
            if self
                .strict_next
                .as_ref()
                .is_some_and(|vars| vars.contains(n))
            {
                return Err(EvalErrorKind::Unassigned(n.to_string()));
            }
            // A `LET` binding declared outside a `'`, read primed: its
            // definition in the successor, which the general path
            // evaluates; what the environment keeps is its unprimed value.
            if self.declared_outside(n).is_some() {
                return Ok(None);
            }
        }
        match env.get(n) {
            Some(v) => Ok(Some(v)),
            // A `LET` binding not yet forced: the general path forces it.
            None if self.lets.contains_key(n) => Ok(None),
            None => Err(EvalErrorKind::FreeName(n.to_string())),
        }
    }

    /// `read` of the value `v[a]…[k]`, rooted at a variable term, by
    /// reference: `None` when the chain is not rooted at one. A variable
    /// term alone is a chain of none. `member`: what alone `read` asks of
    /// the value, where that is whether it is a set with this member.
    fn path_with<T>(
        &mut self,
        term: &KeraRef,
        env: &mut Env,
        member: Option<&Value>,
        read: &impl Fn(&Value) -> T,
    ) -> Result<Option<T>> {
        let mut indices: SmallVec<[&KeraRef; 4]> = SmallVec::new();
        let mut head = term;
        while let Kera::FunApp(f, a) = head.as_ref() {
            indices.push(a);
            head = f;
        }
        if self.root_of(head).is_none() {
            return Ok(None);
        }
        // Innermost first, as the general path evaluates them.
        let mut args: SmallVec<[Value; 3]> = SmallVec::new();
        for a in indices.iter().rev() {
            args.push(match a.as_ref() {
                Kera::Str(s) => Value::Str(s.clone()),
                _ => self.go(a, env)?,
            });
        }
        // A `LET` binding not yet forced is forced here, as the general path
        // would, and kept: the head is then read from the environment, by
        // reference, as a variable's value is. (An operator's argument that
        // is a term is bound as one; `r.f` through it is a path like any
        // other.) One the enumeration walks under is kept or not by its own
        // rule (`bind_lazy`); not kept, it is left to the general path, which
        // forces it once.
        let mut head_value = self.var_ref(head, env)?;
        if head_value.is_none()
            && let Kera::Var(n) = head.as_ref()
            && self.lets.get(n).is_some_and(|e| e.keep)
        {
            self.force_let(n, env)?;
            head_value = self.var_ref(head, env)?;
        }
        let Some(mut at) = head_value else {
            return Ok(None);
        };
        let mut failed = None;
        for a in &args {
            match apply_ref(at, a) {
                Ok(v) => at = v,
                Err(e) => {
                    failed = Some(e);
                    break;
                }
            }
        }
        let out = match failed {
            // Nothing there: which a `CHOOSE` takes for an answer, and the
            // variable's value is what gave it.
            Some(e) => {
                args.clear();
                Err(e)
            }
            None => Ok((read(at), matches!(at, Value::Set(_)))),
        };
        if self.reads.on()
            && let Some((n, primed)) = self.root_of(head)
        {
            let member = member.filter(|_| matches!(out, Ok((_, true))));
            // The value of a name that is not the state's, or of a variable
            // the walk has assigned, may be unread.
            if let Some(of) = self.unread(n, primed) {
                self.reads.read_at(&of, &args, member);
            } else if self.is_state(n) {
                match member {
                    Some(x) => self.reads.has(n, primed, &args, x),
                    None => self.reads.whole(n, primed, &args),
                }
            }
        }
        out.map(|(v, _)| Some(v))
    }

    /// `read` of `term`'s value: by reference where the term is a path into
    /// a variable's value ([`Self::path_with`]) or a value itself, so that
    /// comparing an entry with something does not count a reference to it,
    /// an atomic operation each way.
    fn with_value<T>(
        &mut self,
        term: &KeraRef,
        env: &mut Env,
        read: impl Fn(&Value) -> T,
    ) -> Result<T> {
        match term.as_ref() {
            Kera::Value(v) => return Ok(read(v)),
            Kera::FunApp(..) | Kera::Var(_) => {
                if let Some(out) = self.path_with(term, env, None, &read)? {
                    return Ok(out);
                }
            }
            _ => {}
        }
        Ok(read(&self.go(term, env)?))
    }

    /// Whether `body` is `wanted` of some member of `set`, in order, up to
    /// the first. The binder keeps its place in the environment from one
    /// member to the next, where a binding apiece was an insertion and a
    /// removal for each.
    fn any_member(
        &mut self,
        var: &Name,
        set: &crate::value::Members,
        body: &KeraRef,
        wanted: bool,
        env: &mut Env,
    ) -> Result<bool> {
        let mut members = set.iter().cloned();
        let Some(first) = members.next() else {
            return Ok(false);
        };
        let previous = env.insert(var.clone(), first);
        let of = self.shadow(var);
        let mut out = self.boolean(body, env).map(|b| b == wanted);
        while matches!(out, Ok(false)) {
            let Some(v) = members.next() else { break };
            env.insert(var.clone(), v);
            out = self.boolean(body, env).map(|b| b == wanted);
        }
        match previous {
            Some(p) => env.insert(var.clone(), p),
            None => env.remove(var),
        };
        self.unshadow(var, of);
        out
    }

    fn with_bound<T>(
        &mut self,
        var: &Name,
        v: Value,
        env: &mut Env,
        f: impl FnOnce(&mut Self, &mut Env) -> Result<T>,
    ) -> Result<T> {
        // Lowering renames every binder to a unique name, so a binding can
        // never shadow one that is still live; restoring the previous value is
        // belt and braces.
        let prev = env.insert(var.clone(), v);
        let of = self.shadow(var);
        let out = f(self, env);
        self.unshadow(var, of);
        match prev {
            Some(p) => env.insert(var.clone(), p),
            None => env.remove(var),
        };
        out
    }

    fn boolean(&mut self, t: &KeraRef, env: &mut Env) -> Result<bool> {
        if matches!(t.as_ref(), Kera::FunApp(..)) {
            return self.with_value(t, env, truth)?;
        }
        truth(&self.go(t, env)?)
    }

    fn integer(&mut self, t: &KeraRef, env: &mut Env) -> Result<i128> {
        self.with_value(t, env, |v| match v {
            Value::Int(i) => Ok(*i),
            other => Err(EvalErrorKind::Type {
                expected: "an integer".into(),
                found: other.kind().into(),
            }),
        })?
    }

    fn set_of(
        &mut self,
        t: &KeraRef,
        env: &mut Env,
    ) -> Result<std::sync::Arc<crate::value::Members>> {
        match self.go(t, env)? {
            Value::Set(s) => Ok(s),
            other => Err(EvalErrorKind::Type {
                expected: "a set".into(),
                found: other.kind().into(),
            }),
        }
    }

    fn check_set(&self, s: &crate::value::Members) -> Result<()> {
        if s.len() > self.max_set {
            return Err(EvalErrorKind::SetTooLarge {
                limit: self.max_set,
            });
        }
        Ok(())
    }
}

/// Operators the standard modules define, which lowering carries through by
/// name because the kernel has no node for them.
///
/// Implementing them here is what lets the TLC differential cover sequence and
/// finite-set code rather than declining it. Anything not listed still returns
/// an error naming the operator: an evaluator that guesses would make the
/// differential compare two guesses.
fn standard_operator(name: &str, args: &[Value]) -> Result<Value> {
    let arg = |i: usize| -> Result<&Value> {
        args.get(i).ok_or_else(|| EvalErrorKind::Type {
            expected: format!("{} argument(s) to `{name}`", i + 1),
            found: format!("{}", args.len()),
        })
    };
    /// A sequence is a function on `1..n`; TLC prints one as a tuple, and both
    /// spellings reach here.
    fn as_seq(v: &Value) -> Result<std::borrow::Cow<'_, [Value]>> {
        match v {
            Value::Tuple(xs) => Ok(std::borrow::Cow::Borrowed(xs)),
            Value::Fun(m) => {
                let mut out = Vec::with_capacity(m.len());
                for i in 1..=m.len() {
                    let k = Value::Int(i as i128);
                    match m.get(&k) {
                        Some(v) => out.push(v.clone()),
                        None => {
                            return Err(EvalErrorKind::Type {
                                expected: "a sequence (a function on 1..n)".into(),
                                found: "a function with a gap in its domain".into(),
                            });
                        }
                    }
                }
                Ok(out.into())
            }
            other => Err(EvalErrorKind::Type {
                expected: "a sequence".into(),
                found: other.kind().into(),
            }),
        }
    }

    match (name, args.len()) {
        // ======== Sequences ========
        // Apalache's sequence capacity is the length here (the lowerer's
        // reading of `__ApalacheSeqCapacity`).
        ("Len", 1) | ("__ApalacheSeqCapacity", 1) => Ok(Value::Int(as_seq(arg(0)?)?.len() as i128)),
        ("Head", 1) => as_seq(arg(0)?)?
            .first()
            .cloned()
            .ok_or_else(|| EvalErrorKind::OutOfDomain("`Head` of the empty sequence".into())),
        ("Tail", 1) => {
            let s = as_seq(arg(0)?)?;
            if s.is_empty() {
                return Err(EvalErrorKind::OutOfDomain(
                    "`Tail` of the empty sequence".into(),
                ));
            }
            Ok(Value::tuple(s[1..].to_vec()))
        }
        ("Append", 2) => {
            let s = as_seq(arg(0)?)?;
            let mut out = Vec::with_capacity(s.len() + 1);
            out.extend_from_slice(&s);
            out.push(arg(1)?.clone());
            Ok(Value::tuple(out))
        }
        // TLC's strings are sequences of characters: `\o` joins two.
        ("\\o", 2) if matches!(arg(0)?, Value::Str(_)) => match (arg(0)?, arg(1)?) {
            (Value::Str(a), Value::Str(b)) => Ok(Value::str(format!("{a}{b}"))),
            _ => Err(EvalErrorKind::Type {
                expected: "a string on both sides of `\\o`".into(),
                found: "a string and something else".into(),
            }),
        },
        ("ToString", 1) => match arg(0)? {
            Value::Int(i) => Ok(Value::str(i.to_string())),
            Value::Bool(b) => Ok(Value::Str(if *b { "TRUE" } else { "FALSE" }.into())),
            Value::Str(s) => Ok(Value::str(format!("\"{s}\""))),
            _ => Err(EvalErrorKind::Unsupported(
                "`ToString` of a value that is not an integer, a Boolean or a string".into(),
            )),
        },
        ("\\o", 2) => {
            let (a, b) = (as_seq(arg(0)?)?, as_seq(arg(1)?)?);
            Ok(Value::tuple([a, b].concat()))
        }
        ("SubSeq", 3) => {
            let s = as_seq(arg(0)?)?;
            let (Value::Int(m), Value::Int(n)) = (arg(1)?, arg(2)?) else {
                return Err(EvalErrorKind::Type {
                    expected: "integer bounds".into(),
                    found: "something else".into(),
                });
            };
            if *n < *m {
                return Ok(Value::tuple(Vec::new()));
            }
            let lo = usize::try_from(*m).ok().filter(|i| *i >= 1);
            let hi = usize::try_from(*n).ok();
            match (lo, hi) {
                (Some(lo), Some(hi)) if hi <= s.len() => Ok(Value::tuple(s[lo - 1..hi].to_vec())),
                _ => Err(EvalErrorKind::OutOfDomain(format!("SubSeq {m}..{n}"))),
            }
        }

        // ======== FiniteSets ========
        ("Cardinality", 1) => match arg(0)? {
            Value::Set(s) => Ok(Value::Int(s.len() as i128)),
            other => Err(EvalErrorKind::Type {
                expected: "a set".into(),
                found: other.kind().into(),
            }),
        },
        ("IsFiniteSet", 1) => Ok(Value::Bool(matches!(arg(0)?, Value::Set(_)))),

        // ======== Bags ========
        // The standard module's own representation is normative here: a bag
        // IS a function whose range is the positive naturals (`Bags.tla`),
        // so every operator below is the module's definition evaluated over
        // `Value`'s function shapes (`Fun`, and the tuple/record functions).
        // Nothing introduces a separate bag value – two equal functions are
        // the same bag, and the probe comparison against TLC depends on
        // exactly that.
        ("IsABag", 1) => Ok(Value::Bool(match arg(0)? {
            f @ (Value::Fun(_) | Value::Tuple(_) | Value::Record(_)) => Value::function_entries(f)
                .is_some_and(|entries| {
                    entries
                        .into_iter()
                        .all(|(_, v)| matches!(v, Value::Int(n) if n > 0))
                }),
            _ => false,
        })),
        ("BagToSet", 1) => {
            let f = arg(0)?;
            let Some(entries) = Value::function_entries(f) else {
                return Err(EvalErrorKind::Type {
                    expected: "a function (a bag)".into(),
                    found: f.kind().into(),
                });
            };
            // `BagToSet(B) == DOMAIN B` – the domain, exactly; a non-bag
            // function's zero-valued entries are in its domain too.
            Ok(Value::set(entries.into_iter().map(|(k, _)| k)))
        }
        ("SetToBag", 1) => match arg(0)? {
            Value::Set(s) => Ok(Value::fun(
                s.iter().map(|e| (e.clone(), Value::Int(1))).collect(),
            )),
            other => Err(EvalErrorKind::Type {
                expected: "a set".into(),
                found: other.kind().into(),
            }),
        },
        ("EmptyBag", 0) => Ok(Value::fun(BTreeMap::new())),
        ("BagIn", 2) => {
            let f = arg(1)?;
            let Some(entries) = Value::function_entries(f) else {
                return Err(EvalErrorKind::Type {
                    expected: "a function (a bag)".into(),
                    found: f.kind().into(),
                });
            };
            let needle = arg(0)?.clone();
            Ok(Value::Bool(entries.into_iter().any(|(k, _)| k == needle)))
        }
        ("CopiesIn", 2) => {
            let f = arg(1)?;
            let Some(entries) = Value::function_entries(f) else {
                return Err(EvalErrorKind::Type {
                    expected: "a function (a bag)".into(),
                    found: f.kind().into(),
                });
            };
            let needle = arg(0)?.clone();
            Ok(entries
                .into_iter()
                .find(|(k, _)| *k == needle)
                .map(|(_, v)| v)
                .unwrap_or(Value::Int(0)))
        }
        // `B1 (+) B2`: domain is the union, value the sum with 0 defaults.
        // For genuine bags the result has no zero entries; a non-bag
        // function's zeros are carried exactly as the definition writes
        // them (the entry stays in the domain).
        ("\\oplus", 2) => {
            let (a, b) = (arg(0)?, arg(1)?);
            let (Some(ea), Some(eb)) = (Value::function_entries(a), Value::function_entries(b))
            else {
                return Err(EvalErrorKind::Type {
                    expected: "functions (bags)".into(),
                    found: "a non-function".into(),
                });
            };
            let mut merged: BTreeMap<Value, Value> = ea.into_iter().collect();
            for (k, v) in eb {
                let add = |x: &Value, y: &Value| -> Value {
                    match (x, y) {
                        (Value::Int(m), Value::Int(n)) => Value::Int(m + n),
                        _ => Value::Int(0),
                    }
                };
                let entry = match merged.remove(&k) {
                    Some(v0) => add(&v0, &v),
                    None => add(&Value::Int(0), &v),
                };
                merged.insert(k, entry);
            }
            Ok(Value::fun(merged))
        }
        // `B1 (-) B2`: subtract per element, then keep only the positive
        // entries – the definition's `{d \in DOMAIN B : B[d] > 0}` filter.
        ("\\ominus", 2) => {
            let (a, b) = (arg(0)?, arg(1)?);
            let (Some(ea), Some(eb)) = (Value::function_entries(a), Value::function_entries(b))
            else {
                return Err(EvalErrorKind::Type {
                    expected: "functions (bags)".into(),
                    found: "a non-function".into(),
                });
            };
            let eb_map: BTreeMap<Value, Value> = eb.into_iter().collect();
            let mut out = BTreeMap::new();
            for (k, v) in ea {
                let sub = match eb_map.get(&k) {
                    Some(Value::Int(n)) => match v {
                        Value::Int(m) => Value::Int(m - n),
                        other => other,
                    },
                    _ => v,
                };
                if let Value::Int(n) = sub
                    && n > 0
                {
                    out.insert(k, sub);
                }
            }
            Ok(Value::fun(out))
        }
        // `B1 \sqsubseteq B2`: domains order and pointwise values order.
        ("\\sqsubseteq", 2) => {
            let (a, b) = (arg(0)?, arg(1)?);
            let (Some(ea), Some(eb)) = (Value::function_entries(a), Value::function_entries(b))
            else {
                return Err(EvalErrorKind::Type {
                    expected: "functions (bags)".into(),
                    found: "a non-function".into(),
                });
            };
            let eb_map: BTreeMap<Value, Value> = eb.into_iter().collect();
            let ea: BTreeMap<Value, Value> = ea.into_iter().collect();
            let ok = ea.iter().all(|(k, v)| {
                eb_map.get(k).is_some_and(|w| match (v, w) {
                    (Value::Int(m), Value::Int(n)) => *m <= *n,
                    _ => false,
                })
            });
            Ok(Value::Bool(ok))
        }
        // `BagUnion(S)`: the bag union of a SET of bags.
        ("BagUnion", 1) => match arg(0)? {
            Value::Set(bags) => {
                let mut acc = BTreeMap::new();
                for bag in bags.iter() {
                    let Some(entries) = Value::function_entries(bag) else {
                        return Err(EvalErrorKind::Type {
                            expected: "a set of bags".into(),
                            found: "a non-function element".into(),
                        });
                    };
                    for (k, v) in entries {
                        let merged = match (acc.remove(&k), v) {
                            (Some(Value::Int(m)), Value::Int(n)) => Value::Int(m + n),
                            (None, Value::Int(n)) => Value::Int(n),
                            (other, v) => {
                                let _ = other;
                                v
                            }
                        };
                        acc.insert(k, merged);
                    }
                }
                Ok(Value::fun(acc))
            }
            other => Err(EvalErrorKind::Type {
                expected: "a set of bags".into(),
                found: other.kind().into(),
            }),
        },
        // `BagCardinality(B) == Sum(B)`: the total number of copies.
        ("BagCardinality", 1) => {
            let f = arg(0)?;
            let Some(entries) = Value::function_entries(f) else {
                return Err(EvalErrorKind::Type {
                    expected: "a function (a bag)".into(),
                    found: f.kind().into(),
                });
            };
            let mut total: i128 = 0;
            for (_, v) in entries {
                let Value::Int(n) = v else {
                    return Err(EvalErrorKind::Type {
                        expected: "a Nat-valued bag".into(),
                        found: v.kind().into(),
                    });
                };
                total += n;
            }
            Ok(Value::Int(total))
        }
        // `SubBag(B)`: the set of all subbags – every choice of a positive
        // multiplicity per element of every subset of the domain. The
        // product is bounded by the evaluator's set-size limit like any
        // other enumeration.
        ("SubBag", 1) => {
            let f = arg(0)?;
            let Some(entries) = Value::function_entries(f) else {
                return Err(EvalErrorKind::Type {
                    expected: "a function (a bag)".into(),
                    found: f.kind().into(),
                });
            };
            let mut bags: Vec<Value> = vec![Value::fun(BTreeMap::new())];
            for (k, v) in entries {
                let Value::Int(n) = v else {
                    return Err(EvalErrorKind::Type {
                        expected: "a Nat-valued bag".into(),
                        found: v.kind().into(),
                    });
                };
                let copies = usize::try_from(n).unwrap_or(0).min(i128::MAX as usize);
                let mut next = Vec::with_capacity(bags.len() * (copies + 1));
                for bag in &bags {
                    // The accumulator's spelling may be the tuple function –
                    // read it through the function view and rebuild through
                    // the normalising constructor, like every other arm.
                    let m: BTreeMap<Value, Value> = Value::function_entries(bag)
                        .map(|entries| entries.into_iter().collect())
                        .unwrap_or_default();
                    for i in 1..=copies {
                        let mut m2 = m.clone();
                        m2.insert(k.clone(), Value::Int(i as i128));
                        next.push(Value::fun(m2));
                    }
                    next.push(bag.clone());
                }
                bags = next;
            }
            Ok(Value::set(bags))
        }

        // ======== TLC ========
        // `d :> e` is the one-element function, `f @@ g` merges two with the
        // left winning on a shared key.
        (":>", 2) => {
            let mut m = BTreeMap::new();
            m.insert(arg(0)?.clone(), arg(1)?.clone());
            Ok(Value::fun(m))
        }
        ("@@", 2) => {
            let as_fun = |v: &Value| -> Result<BTreeMap<Value, Value>> {
                match v {
                    Value::Fun(m) => Ok(m.to_map()),
                    Value::Tuple(xs) => Ok(xs
                        .iter()
                        .enumerate()
                        .map(|(i, x)| (Value::Int(i as i128 + 1), x.clone()))
                        .collect()),
                    Value::Record(fs) => Ok(fs
                        .iter()
                        .map(|(k, v)| (Value::Str(k.clone()), v.clone()))
                        .collect()),
                    other => Err(EvalErrorKind::Type {
                        expected: "a function".into(),
                        found: other.kind().into(),
                    }),
                }
            };
            let left = as_fun(arg(0)?)?;
            let mut out = as_fun(arg(1)?)?;
            // `@@` keeps the left operand's value on a shared key.
            for (k, v) in left {
                out.insert(k, v);
            }
            Ok(Value::fun(out))
        }

        // `Print` and `PrintT` are TLC's tracing operators: they return their
        // value (respectively `TRUE`) and exist for their side effect, which
        // this evaluator has no business reproducing.
        ("Print", 2) => Ok(arg(1)?.clone()),
        ("PrintT", 1) => Ok(Value::Bool(true)),
        // `Assert(cond, out)` is `TRUE` when `cond` holds and an error
        // otherwise -- the error is the point of it.
        ("Assert", 2) => match arg(0)? {
            Value::Bool(true) => Ok(Value::Bool(true)),
            Value::Bool(false) => Err(EvalErrorKind::Unsupported(format!(
                "a failing `Assert`: {}",
                arg(1)?
            ))),
            other => Err(EvalErrorKind::Type {
                expected: "a boolean condition".into(),
                found: other.kind().into(),
            }),
        },

        _ => Err(EvalErrorKind::Unsupported(format!("`{name}`"))),
    }
}

fn arith(op: ArithOp, x: i128, y: i128) -> Result<Value> {
    let v = match op {
        ArithOp::Add => x.checked_add(y),
        ArithOp::Sub => x.checked_sub(y),
        ArithOp::Mul => x.checked_mul(y),
        // TLA+ defines `\div` and `%` only for a *positive* divisor: `a % b`
        // is required to lie in `0 .. b-1`, which says nothing when `b < 0`.
        // Rust's `/` and `%` truncate towards zero, which is not the TLA+
        // answer even when `b > 0`, so `div_euclid` / `rem_euclid` are used –
        // and a non-positive divisor is declined rather than guessed at.
        ArithOp::Div => {
            if y <= 0 {
                return Err(EvalErrorKind::Unsupported(
                    "`\\div` by a non-positive divisor (TLA+ leaves it undefined)".into(),
                ));
            }
            Some(x.div_euclid(y))
        }
        ArithOp::Mod => {
            if y <= 0 {
                return Err(EvalErrorKind::Unsupported(
                    "`%` by a non-positive divisor (TLA+ leaves it undefined)".into(),
                ));
            }
            Some(x.rem_euclid(y))
        }
        ArithOp::Exp => {
            if y < 0 {
                return Err(EvalErrorKind::Unsupported("a negative exponent".into()));
            }
            u32::try_from(y).ok().and_then(|e| x.checked_pow(e))
        }
    };
    v.map(Value::Int)
        .ok_or_else(|| EvalErrorKind::Overflow(format!("`{}`", op.as_str())))
}

/// [`apply`], by reference.
fn truth(v: &Value) -> Result<bool> {
    match v {
        Value::Bool(b) => Ok(*b),
        other => Err(EvalErrorKind::Type {
            expected: "a boolean".into(),
            found: other.kind().into(),
        }),
    }
}

pub(crate) fn apply_ref<'v>(func: &'v Value, arg: &Value) -> Result<&'v Value> {
    // A string or an integer key, read by name or by number.
    match (func, arg) {
        (Value::Fun(m), Value::Str(k)) => {
            return m
                .get_str(k)
                .ok_or_else(|| EvalErrorKind::OutOfDomain(format!("{arg}")));
        }
        (Value::Fun(m), Value::Int(i)) => {
            return m
                .get_int(*i)
                .ok_or_else(|| EvalErrorKind::OutOfDomain(format!("{arg}")));
        }
        _ => {}
    }
    match func {
        Value::Fun(m) => m
            .get(arg)
            .ok_or_else(|| EvalErrorKind::OutOfDomain(format!("{arg}"))),
        Value::Tuple(xs) => {
            let Value::Int(i) = arg else {
                return Err(EvalErrorKind::Type {
                    expected: "an integer index".into(),
                    found: arg.kind().into(),
                });
            };
            usize::try_from(*i)
                .ok()
                .filter(|i| *i >= 1)
                .and_then(|i| xs.get(i - 1))
                .ok_or_else(|| EvalErrorKind::OutOfDomain(format!("{arg}")))
        }
        Value::Record(fs) => {
            let Value::Str(k) = arg else {
                return Err(EvalErrorKind::Type {
                    expected: "a field name".into(),
                    found: arg.kind().into(),
                });
            };
            fs.get(k)
                .ok_or_else(|| EvalErrorKind::OutOfDomain(format!("{arg}")))
        }
        other => Err(EvalErrorKind::Type {
            expected: "a function".into(),
            found: other.kind().into(),
        }),
    }
}

/// The names `term` mentions, its binders' own included.
fn names_in(term: &KeraRef) -> Vec<Name> {
    let mut names = Vec::new();
    let mut seen: Set<*const Kera> = Set::default();
    let mut stack = vec![term];
    while let Some(t) = stack.pop() {
        if !seen.insert(std::sync::Arc::as_ptr(t)) {
            continue;
        }
        if let Kera::Var(n) = t.as_ref() {
            names.push(n.clone());
        }
        stack.extend(t.as_ref().children());
    }
    names.sort();
    names.dedup();
    names
}

/// Whether a term mentions `'` anywhere: explicit stack, shared nodes once.
fn mentions_prime(term: &KeraRef) -> bool {
    let mut seen: Set<*const Kera> = Set::default();
    let mut stack = vec![term];
    while let Some(t) = stack.pop() {
        if !seen.insert(std::sync::Arc::as_ptr(t)) {
            continue;
        }
        if matches!(t.as_ref(), Kera::Prime(_)) {
            return true;
        }
        stack.extend(t.as_ref().children());
    }
    false
}

fn apply(func: &Value, arg: &Value) -> Result<Value> {
    match func {
        Value::Fun(m) => m
            .get(arg)
            .cloned()
            .ok_or_else(|| EvalErrorKind::OutOfDomain(format!("{arg}"))),
        Value::Tuple(xs) => {
            let Value::Int(i) = arg else {
                return Err(EvalErrorKind::Type {
                    expected: "an integer index".into(),
                    found: arg.kind().into(),
                });
            };
            usize::try_from(*i)
                .ok()
                .filter(|i| *i >= 1)
                .and_then(|i| xs.get(i - 1))
                .cloned()
                .ok_or_else(|| EvalErrorKind::OutOfDomain(format!("{arg}")))
        }
        Value::Record(fs) => {
            let Value::Str(k) = arg else {
                return Err(EvalErrorKind::Type {
                    expected: "a field name".into(),
                    found: arg.kind().into(),
                });
            };
            fs.get(k)
                .cloned()
                .ok_or_else(|| EvalErrorKind::OutOfDomain(format!("{arg}")))
        }
        other => Err(EvalErrorKind::Type {
            expected: "a function".into(),
            found: other.kind().into(),
        }),
    }
}

/// `v` with its entry at `path` replaced.
///
/// # Errors
///
/// Where there is nothing at the path.
pub fn update_at(v: &mut Value, path: &[Value], mut to: Value) -> Result<()> {
    let Some((mut at, above)) = path.split_last() else {
        *v = to;
        return Ok(());
    };
    let mut inners: Vec<Value> = Vec::with_capacity(above.len());
    for at in above {
        let inner = apply_ref(inners.last().unwrap_or(v), at)?.clone();
        inners.push(inner);
    }
    while let Some(inner) = inners.pop() {
        to = update(inner, at.clone(), to)?;
        at = &above[inners.len()];
    }
    let base = std::mem::replace(v, Value::Bool(false));
    *v = update(base, at.clone(), to)?;
    Ok(())
}

/// A value, and where it came from if its reads are not recorded.
type Handed = (Value, Option<std::sync::Arc<crate::reads::Of>>);

fn update(base: Value, at: Value, to: Value) -> Result<Value> {
    match base {
        Value::Fun(mut m) => {
            if !m.contains_key(&at) {
                return Err(EvalErrorKind::OutOfDomain(format!("{at}")));
            }
            Arc::make_mut(&mut m).insert(at, to);
            Ok(Value::Fun(m))
        }
        Value::Tuple(mut xs) => {
            let Value::Int(i) = at else {
                return Err(EvalErrorKind::Type {
                    expected: "an integer index".into(),
                    found: at.kind().into(),
                });
            };
            let idx = usize::try_from(i)
                .ok()
                .filter(|i| *i >= 1 && *i <= xs.len())
                .ok_or_else(|| EvalErrorKind::OutOfDomain(format!("{i}")))?;
            Arc::make_mut(&mut xs)[idx - 1] = to;
            Ok(Value::Tuple(xs))
        }
        Value::Record(mut fs) => {
            let Value::Str(k) = at else {
                return Err(EvalErrorKind::Type {
                    expected: "a field name".into(),
                    found: at.kind().into(),
                });
            };
            if !fs.contains_key(&k) {
                return Err(EvalErrorKind::OutOfDomain(k.to_string()));
            }
            // Unique, the record is changed in place; shared, it is kept
            // and the one change laid over it (`Fields::over`).
            match Arc::get_mut(&mut fs) {
                Some(fields) => {
                    fields.insert(k, to);
                    Ok(Value::Record(fs))
                }
                None => Ok(Value::Record(Arc::new(Fields::over(&fs, k, to)))),
            }
        }
        other => Err(EvalErrorKind::Type {
            expected: "a function".into(),
            found: other.kind().into(),
        }),
    }
}

/// The standard *infinite* set a term names, if it is one.
///
/// `BOOLEAN` is not here: lowering expands it to `{FALSE, TRUE}`, which is a
/// finite set and needs no special case.
/// Whether a **value** is in a set term, without building the set as a
/// `Value::Set`.
///
/// The standard infinite sets are answered by the value's kind (exactly as
/// the `\in` arm above does); everything else by the ordinary set-of walk.
/// This exists so a structural rewrite – `f \in [S -> T]`'s pointwise half –
/// can test a *value* it already holds rather than re-wrapping it in a term.
fn value_in_set(this: &mut Evaluator, v: Value, set: &KeraRef, env: &mut Env) -> Result<bool> {
    // The stack budget where the reading recurses down the set's own term:
    // these kinds read their parts by this function again. Every other kind
    // is read by `set_of`, whose evaluation `go_inner` checks – and a set
    // the lowering folded to a value, asked of thousands of values a step,
    // is read by a search of its members, with no recursion to guard.
    if matches!(
        set.as_ref(),
        Kera::SetBin(..)
            | Kera::FunSet { .. }
            | Kera::Powerset(_)
            | Kera::RecordSet(_)
            | Kera::Times(_)
            | Kera::Opaque(..)
            | Kera::Filter { .. }
    ) {
        nixie_base::stack_guard!(Err(EvalErrorKind::StackBudgetExhausted));
    }
    if let Some(which) = standard_infinite_set(set) {
        return Ok(match (which, &v) {
            ("Nat", Value::Int(i)) => *i >= 0,
            ("Int", Value::Int(_)) => true,
            ("Real", Value::Int(_)) => true,
            ("STRING", Value::Str(_)) => true,
            _ => false,
        });
    }
    // A set operation with a standard infinite set on one side – `Nat \
    // {0}`, the idiom `FoldExcept.tla` bounds a delay with – is read
    // structurally too, as the encoder reads it: the infinite side by the
    // value's kind, the other as the finite set it is. A skolem witness's
    // `d \in Nat \ {0}` is evaluated here at replay; materialising the
    // set instead refused `Nat` as a free name, and a correct counterexample
    // came back `Unknown`.
    if let Kera::SetBin(op, l, r) = set.as_ref() {
        let sides = match (standard_infinite_set(l), standard_infinite_set(r)) {
            (Some(_), _) => Some((l, r, true)),
            (None, Some(_)) => Some((r, l, false)),
            (None, None) => None,
        };
        if let Some((std, other, std_first)) = sides {
            let in_std = value_in_set(this, v.clone(), std, env)?;
            let in_other = value_in_set(this, v, other, env)?;
            return Ok(match op {
                SetOp::Union => in_std || in_other,
                SetOp::Intersect => in_std && in_other,
                SetOp::Difference => {
                    if std_first {
                        in_std && !in_other
                    } else {
                        in_other && !in_std
                    }
                }
            });
        }
    }
    // `x \in a..b` is a comparison, never a materialised set: `Counter.tla`
    // ranges over `3000..1000000`, and a replay that built the set refused
    // it at the element limit – a correct counterexample came back
    // `Unknown`. The encoder reads the same membership as two comparisons.
    if let Kera::Range(lo, hi) = set.as_ref()
        && let Value::Int(i) = &v
    {
        let lo = this.integer(lo, env)?;
        let hi = this.integer(hi, env)?;
        return Ok(lo <= *i && *i <= hi);
    }
    // The set constructors a type invariant is written in are read
    // **structurally**, as TLC reads them: `f \in [S -> [a : SUBSET T]]`
    // asks about `f`'s entries, never for the set of every such function –
    // which past a handful of elements is beyond any limit, and over `Nat`
    // has no members to list.
    match set.as_ref() {
        // A function – a tuple and a record are functions too – on exactly
        // `S`, each value in `T`.
        Kera::FunSet { set: dom, cod } => {
            let Some(entries) = Value::function_entries(&v) else {
                return Ok(false);
            };
            let want = this.set_of(dom, env)?;
            if entries.len() != want.len() || entries.iter().any(|(k, _)| !want.contains(k)) {
                return Ok(false);
            }
            for (_, x) in entries {
                if !value_in_set(this, x, cod, env)? {
                    return Ok(false);
                }
            }
            return Ok(true);
        }
        Kera::Powerset(base) => {
            let Value::Set(xs) = v else {
                return Ok(false);
            };
            for x in xs.iter().cloned() {
                if !value_in_set(this, x, base, env)? {
                    return Ok(false);
                }
            }
            return Ok(true);
        }
        Kera::RecordSet(fields) => {
            let Some(entries) = Value::function_entries(&v) else {
                return Ok(false);
            };
            if entries.len() != fields.len() {
                return Ok(false);
            }
            for (k, x) in entries {
                let Value::Str(name) = &k else {
                    return Ok(false);
                };
                let Some((_, fs)) = fields.iter().find(|(f, _)| f == name) else {
                    return Ok(false);
                };
                if !value_in_set(this, x, fs, env)? {
                    return Ok(false);
                }
            }
            return Ok(true);
        }
        Kera::Times(parts) => {
            let Value::Tuple(xs) = v else {
                return Ok(false);
            };
            if xs.len() != parts.len() {
                return Ok(false);
            }
            for (x, part) in xs.iter().cloned().zip(parts) {
                if !value_in_set(this, x, part, env)? {
                    return Ok(false);
                }
            }
            return Ok(true);
        }
        Kera::Opaque(n, args) if n.as_str() == "Seq" && args.len() == 1 => {
            let Value::Tuple(xs) = v else {
                return Ok(false);
            };
            for x in xs.iter().cloned() {
                if !value_in_set(this, x, &args[0], env)? {
                    return Ok(false);
                }
            }
            return Ok(true);
        }
        Kera::SetBin(op, l, r) => {
            let in_l = value_in_set(this, v.clone(), l, env)?;
            return Ok(match op {
                SetOp::Union => in_l || value_in_set(this, v, r, env)?,
                SetOp::Intersect => in_l && value_in_set(this, v, r, env)?,
                SetOp::Difference => in_l && !value_in_set(this, v, r, env)?,
            });
        }
        Kera::Filter {
            var,
            set: base,
            pred,
        } => {
            if !value_in_set(this, v.clone(), base, env)? {
                return Ok(false);
            }
            return this.with_bound(var, v, env, |e, en| e.boolean(pred, en));
        }
        _ => {}
    }
    Ok(this.set_of(set, env)?.contains(&v))
}

fn standard_infinite_set(term: &KeraRef) -> Option<&'static str> {
    let name = match term.as_ref() {
        Kera::Var(n) => n.as_str(),
        Kera::Opaque(n, args) if args.is_empty() => n.as_str(),
        _ => return None,
    };
    match name {
        "Nat" | "Int" | "Real" | "STRING" => Some(match name {
            "Nat" => "Nat",
            "Int" => "Int",
            "Real" => "Real",
            _ => "STRING",
        }),
        _ => None,
    }
}

#[cfg(test)]
mod folder_tests {
    use super::{Folder, Name};
    use crate::kera::{ArithOp, Kera, KeraRef};
    use crate::value::Value;
    use std::sync::Arc;

    fn var(n: &str) -> KeraRef {
        Kera::Var(Name::from(n)).rc()
    }

    fn sum(a: KeraRef, b: KeraRef) -> KeraRef {
        Kera::Arith(ArithOp::Add, a, b).rc()
    }

    /// A ground subterm is its value, one that names something is not, and
    /// a binder's own name is bound: `{1 + v : v \in {3}}` is ground, and
    /// `{(1 + 2) + x : v \in {3}}` keeps its `x`.
    #[test]
    fn what_names_nothing_is_folded() {
        let int = |n: i64| Kera::Int(n.to_string()).rc();
        let mut folder = Folder::new();
        let map = |body: KeraRef| {
            Kera::Map {
                var: Name::from("v"),
                set: Kera::SetEnum(vec![int(3)]).rc(),
                expr: body,
            }
            .rc()
        };
        let ground = folder.fold(&map(sum(int(1), var("v"))));
        assert!(matches!(ground.as_ref(), Kera::Value(v) if **v == Value::set([Value::Int(4)])));
        let open = folder.fold(&map(sum(sum(int(1), int(2)), var("x"))));
        let Kera::Map { set, expr, .. } = open.as_ref() else {
            panic!("folded away: {open:?}");
        };
        assert!(matches!(set.as_ref(), Kera::Value(_)));
        let Kera::Arith(_, a, b) = expr.as_ref() else {
            panic!("not the sum");
        };
        assert!(matches!(a.as_ref(), Kera::Value(v) if **v == Value::Int(3)));
        assert!(matches!(b.as_ref(), Kera::Var(_)));
    }

    /// A leaf stands for itself, and is answered for only where asked.
    #[test]
    fn a_leaf_is_answered_for_where_asked() {
        let (x, y) = (var("x"), var("y"));
        let term = sum(Arc::clone(&x), Arc::clone(&y));
        let mut folder = Folder::answering([Arc::as_ptr(&x)].into_iter().collect());
        let folded = folder.fold(&term);
        assert!(Arc::ptr_eq(&folded, &term));
        assert!(
            folder
                .rewritten(Arc::as_ptr(&x))
                .is_some_and(|f| Arc::ptr_eq(&f, &x))
        );
        assert!(folder.rewritten(Arc::as_ptr(&y)).is_none());
        assert!(folder.rewritten(Arc::as_ptr(&term)).is_some());
        // A leaf folded alone.
        assert!(Arc::ptr_eq(&folder.fold(&y), &y));
    }
}
