//! Loop-invariant subterms, evaluated once per distinct input.
//!
//! `\A r1, r2 \in S : \A p1 \in P(r1), p2 \in P(r2) : F(r1, p1) = F(r2, p2)`
//! evaluates `F(r1, p1)` again for every `r2` and `p2`, though it reads
//! neither: an interpreter that walks the term as written does the work of
//! the innermost loop at every level of it. A compiler hoists such a
//! *loop-invariant* expression out of the loops that do not change it; an
//! interpreter of a term shared across contexts does better to **memoise**
//! it, by the values it does read. [`plan`] finds those subterms – costly,
//! inside a loop body, independent of that loop's variable – and wraps
//! each in [`Kera::Memo`], whose evaluation keeps its value per input.
//!
//! An input is keyed by **identity**, not by value: an integer or a Boolean
//! by itself, any other value by its allocation, so a key is built without
//! hashing a record or comparing a set. Equal identities mean equal values,
//! so a hit is sound; equal values in two allocations miss, which costs
//! only the evaluation the memo did not save. The values of a kept key are
//! kept with it, so an address cannot be reused while its entry stands.
//!
//! The key names every free name of the subterm – state variables
//! included – so an entry never goes stale: a state with other values is
//! other keys. What is never memoised: a subterm under `'` or `ENABLED`
//! (it reads the successor), one with a recursive call (the definition's
//! body may read what its arguments do not show), and the set operand of a
//! membership test, which the evaluator answers without building the set.

use std::cell::RefCell;
use std::sync::atomic::{AtomicU64, Ordering};
use std::sync::{Arc, Mutex};

use crate::eval::Map;
use crate::kera::{Kera, KeraRef, Name};
use crate::reads::Log;
use crate::value::Value;

/// The most free names a memoised subterm may read: the key is an array of
/// this many identities, built without allocating.
pub const MAX_INPUTS: usize = 6;

/// A value's identity: equal identities are equal values, while the
/// value lives.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum Ident {
    /// An unused slot.
    None,
    /// A Boolean, by itself.
    Bool(bool),
    /// An integer, by itself.
    Int(i128),
    /// A string, by its interned name's index: one no other name takes
    /// while the process runs.
    Name(u32),
    /// The address of a shared value: a set, a tuple, a record, a
    /// function.
    At(usize),
}
impl Ident {
    /// The identity of `v`; `None` for a value with no identity to key by
    /// (a variant, which is not shared).
    #[must_use]
    pub fn of(v: &Value) -> Option<Self> {
        Some(match v {
            Value::Bool(b) => Self::Bool(*b),
            Value::Int(i) => Self::Int(*i),
            Value::Str(n) => Self::Name(n.index()),
            Value::Set(s) => Self::At(std::sync::Arc::as_ptr(s).cast::<u8>() as usize),
            Value::Tuple(t) => Self::At(std::sync::Arc::as_ptr(t).cast::<u8>() as usize),
            Value::Record(r) => Self::At(std::sync::Arc::as_ptr(r).cast::<u8>() as usize),
            Value::Fun(f) => Self::At(std::sync::Arc::as_ptr(f).cast::<u8>() as usize),
            Value::Variant(..) => return None,
        })
    }

    /// A hash of it, its bits spread over both ends: one multiplication, as
    /// the search asks it of every variable of every successor.
    #[inline]
    #[must_use]
    pub fn hash64(&self) -> u64 {
        // The odd number nearest 2^64 over the golden ratio.
        const K: u128 = 0x9e37_79b9_7f4a_7c15;
        let x = match self {
            Self::At(at) => *at as u64,
            Self::None => 1,
            Self::Bool(b) => 3 + 2 * u64::from(*b),
            Self::Int(i) => (*i as u64 ^ (*i >> 64) as u64).rotate_left(32) ^ 7,
            Self::Name(n) => u64::from(*n) << 32 | 9,
        };
        let m = u128::from(x) * K;
        m as u64 ^ (m >> 64) as u64
    }
}

/// A memo key: the node, the identities of its inputs in its order, and the
/// hash they are found by, taken once for both tables that are asked.
pub(crate) struct Key {
    node: u64,
    ids: [Ident; MAX_INPUTS],
    /// How many of `ids` the node has.
    n: usize,
    hash: u64,
}

impl Key {
    /// What tells the evaluation apart.
    pub(crate) fn parts(&self) -> (u64, &[Ident]) {
        (self.node, &self.ids[..self.n])
    }

    /// The key of a node that reads `vars`, in `env`; `None` where an input
    /// is not there or has no identity.
    pub(crate) fn of(node: MemoId, vars: &[Name], env: &crate::eval::Env) -> Option<Self> {
        let mut ids = [Ident::None; MAX_INPUTS];
        for (slot, n) in ids.iter_mut().zip(vars) {
            *slot = env.get(n).and_then(Ident::of)?;
        }
        Some(Self::new(node, ids, vars.len().min(MAX_INPUTS)))
    }

    fn new(node: MemoId, ids: [Ident; MAX_INPUTS], n: usize) -> Self {
        // Each in its place: an input is not to be taken for another.
        let mut h = node.0;
        for id in &ids[..n] {
            h = (h.rotate_left(23) ^ id.hash64()).wrapping_mul(0x9e37_79b9_7f4a_7c15);
        }
        // Spread to the low bits, which pick the set.
        Self {
            node: node.0,
            ids,
            n,
            hash: (h ^ (h >> 32)).wrapping_mul(0x9e37_79b9_7f4a_7c15) >> 16,
        }
    }
}

/// One kept evaluation, in one allocation: the inputs in the node's order –
/// kept alive, so that their addresses stay theirs – and the value last.
///
/// The key is not kept beside them: it is the inputs' identities, read
/// back off the inputs where a lookup's hash matches. A thread's own table
/// and the shared one hold the same entry, not one each.
pub(crate) type Entry = std::sync::Arc<[Value]>;

/// The entry of a node that reads `vars`, evaluated to `value` in `env`.
pub(crate) fn entry(vars: &[Name], env: &crate::eval::Env, value: &Value) -> Entry {
    // Every input is there: its identity was the key's. Spelled so that the
    // length is known ahead and the entry is allocated once.
    vars.iter()
        .map(|n| env.get(n).cloned().unwrap_or(Value::Bool(false)))
        .chain(std::iter::once(value.clone()))
        .collect()
}

/// Entries a set of a table holds.
const WAYS: usize = 4;

/// One kept entry, by its node and its hash.
#[derive(Default)]
struct Kept {
    node: u64,
    hash: u64,
    entry: Option<Entry>,
    /// What the evaluation read.
    log: Log,
}

/// The entries one hash may be among, the last asked for first.
#[derive(Default)]
struct Ways([Kept; WAYS]);

impl Ways {
    /// The entry of `key`, and with `logged` what its evaluation read: only
    /// one of which that is known.
    fn get(&mut self, key: &Key, logged: bool) -> Option<(Entry, Log)> {
        let at = self.0.iter().position(|k| {
            k.hash == key.hash
                && !(logged && matches!(k.log, Log::Unknown))
                && k.node == key.node
                && k.entry.as_ref().is_some_and(|e| {
                    e.len() == key.n + 1
                        && e.iter()
                            .zip(&key.ids[..key.n])
                            .all(|(v, id)| Ident::of(v).as_ref() == Some(id))
                })
        })?;
        self.0[..=at].rotate_right(1);
        let first = &self.0[0];
        let log = if logged {
            first.log.clone()
        } else {
            Log::Unknown
        };
        Some((first.entry.clone()?, log))
    }

    /// Keep `entry` in the place of the one asked for longest ago, which is
    /// handed back: a value can be large to drop, and a lock may be held.
    fn put(&mut self, key: &Key, entry: Entry, log: Log) -> (Option<Entry>, Log) {
        self.0.rotate_right(1);
        let first = &mut self.0[0];
        first.node = key.node;
        first.hash = key.hash;
        (
            first.entry.replace(entry),
            std::mem::replace(&mut first.log, log),
        )
    }
}

/// Sets of a thread's own table, and of the one a search's threads share: a
/// power of two each.
///
/// Measured on a model of 37,484 states, on eight threads, and on six small
/// ones on one (`agent/memory/studies/2026-12-22-explicit-memory.md`): a
/// shared table four times this size saves 2 % of the large run's
/// instructions and doubles what the small ones hold.
const OWN_SETS: usize = 1 << 7;
const SHARED_SETS: usize = 1 << 13;

/// The table a search's threads ask when their own misses.
///
/// # One table for every node
///
/// It is a decision-diagram package's *computed table*: of a fixed size,
/// for every operation at once, and an entry that finds no room takes the
/// place of another. What it forgets is evaluated again, so its size is a
/// choice of speed and never of a verdict. A table in every node, however
/// small, had no bound that a model's size did not move: eighteen thousand
/// nodes, each with a table per thread, held three quarters of a long run.
///
/// A key means the same to every thread – the identities of the state's
/// values, which the search's tables hand to every thread alike – so one
/// thread's miss is often another's hit.
pub struct SharedMemo(Box<[Mutex<Ways>]>);

impl Default for SharedMemo {
    fn default() -> Self {
        Self((0..SHARED_SETS).map(|_| Mutex::default()).collect())
    }
}

impl std::fmt::Debug for SharedMemo {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "SharedMemo({} sets)", self.0.len())
    }
}

impl SharedMemo {
    #[allow(clippy::cast_possible_truncation)]
    fn ways(&self, key: &Key) -> std::sync::MutexGuard<'_, Ways> {
        self.0[key.hash as usize & (self.0.len() - 1)]
            .lock()
            .unwrap_or_else(|e| e.into_inner())
    }
}

/// What this thread keeps: a table no other thread touches, made when
/// something is first kept, and the search's while it is in one.
#[derive(Default)]
struct Mine {
    own: Vec<Ways>,
    shared: Option<Arc<SharedMemo>>,
}

thread_local! {
    static MINE: RefCell<Mine> = RefCell::default();
}

/// While it lives, this thread asks a search's table when its own misses,
/// and keeps there what it evaluates.
#[derive(Debug)]
pub struct MemoScope(Option<Arc<SharedMemo>>);

impl MemoScope {
    /// Enter `shared`.
    #[must_use]
    pub fn enter(shared: Arc<SharedMemo>) -> Self {
        Self(MINE.with(|m| m.borrow_mut().shared.replace(shared)))
    }
}

impl Drop for MemoScope {
    fn drop(&mut self) {
        let left = MINE.with(|m| std::mem::replace(&mut m.borrow_mut().shared, self.0.take()));
        drop(left);
    }
}

impl Mine {
    #[allow(clippy::cast_possible_truncation)]
    fn keep(&mut self, key: &Key, entry: Entry, log: Log) {
        if self.own.is_empty() {
            self.own.resize_with(OWN_SETS, Ways::default);
        }
        let at = key.hash as usize & (self.own.len() - 1);
        self.own[at].put(key, entry, log);
    }
}

/// The value kept for `key`; with `logged`, one whose reads are known, and
/// they with it.
#[allow(clippy::cast_possible_truncation)]
pub(crate) fn get(key: &Key, logged: bool) -> Option<(Value, Log)> {
    MINE.with(|m| {
        let m = &mut *m.borrow_mut();
        if !m.own.is_empty() {
            let at = key.hash as usize & (m.own.len() - 1);
            if let Some((e, log)) = m.own[at].get(key, logged) {
                return Some((e.last().cloned()?, log));
            }
        }
        let (e, log) = m.shared.as_ref()?.ways(key).get(key, logged)?;
        let value = e.last().cloned()?;
        m.keep(key, e, log.clone());
        Some((value, log))
    })
}

/// Keep `entry`, whose evaluation read `log`, which was not kept when it was asked for. Another thread
/// may have kept its own since: the first one found answers, and the two
/// are equal.
pub(crate) fn put(key: &Key, entry: Entry, log: Log) {
    MINE.with(|m| {
        let m = &mut *m.borrow_mut();
        if let Some(s) = &m.shared {
            let gone = s.ways(key).put(key, Arc::clone(&entry), log.clone());
            drop(gone);
        }
        m.keep(key, entry, log);
    });
}

/// Which memo node a kept value is of: one number per node made, never one
/// of another's, so that the tables need not know when a node goes.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub struct MemoId(u64);

impl MemoId {
    /// A number no other node has.
    #[must_use]
    pub fn fresh() -> Self {
        static NEXT: AtomicU64 = AtomicU64::new(1);
        Self(NEXT.fetch_add(1, Ordering::Relaxed))
    }
}

/// What the plan knows of a node.
#[derive(Clone, Copy)]
struct Facts<'a> {
    /// Free names, sorted.
    free: &'a Arc<[Name]>,
    /// Reads the successor, or a recursive definition: never memoised.
    impure: bool,
    /// Builds or iterates: worth a lookup.
    heavy: bool,
}

/// The [`Facts`] of every node of a term, by its address: an index into the
/// distinct lists of free names, of which a term of a million nodes has a
/// few thousand, and the two answers in its low bits. A count of the list in
/// every entry made the table twice this, on top of the terms it is of – the
/// most a run on a large model held at once.
#[derive(Default)]
struct FactTable {
    nodes: Map<*const Kera, u32>,
    lists: Vec<Arc<[Name]>>,
    by_list: Map<Arc<[Name]>, u32>,
}

impl FactTable {
    const IMPURE: u32 = 1;
    const HEAVY: u32 = 2;

    fn get(&self, t: &KeraRef) -> Option<Facts<'_>> {
        let bits = *self.nodes.get(&Arc::as_ptr(t))?;
        Some(Facts {
            free: &self.lists[(bits >> 2) as usize],
            impure: bits & Self::IMPURE != 0,
            heavy: bits & Self::HEAVY != 0,
        })
    }

    #[allow(clippy::cast_possible_truncation)]
    fn insert(&mut self, t: &KeraRef, free: Arc<[Name]>, impure: bool, heavy: bool) {
        let lists = &mut self.lists;
        let list = *self.by_list.entry(free).or_insert_with_key(|free| {
            debug_assert!(lists.len() < 1 << 30, "more lists than an entry indexes");
            lists.push(Arc::clone(free));
            lists.len() as u32 - 1
        });
        let bits =
            list << 2 | if impure { Self::IMPURE } else { 0 } | if heavy { Self::HEAVY } else { 0 };
        self.nodes.insert(Arc::as_ptr(t), bits);
    }
}

/// `term` with its loop-invariant subterms wrapped in [`Kera::Memo`].
///
/// For an action, an invariant, a constraint: not an initial predicate,
/// whose conjuncts assign the state variables they name and must stay
/// visible to the enumerator as written.
#[must_use]
pub fn plan(term: &KeraRef) -> KeraRef {
    plan_mapped(term).0
}

/// As [`plan`], with where every node of `term` went: a consumer that keyed
/// something by the identity of a node as it was lowered reads it back
/// through [`Rewrites::get`], the way it does through a [`crate::Folder`]'s
/// ([`crate::Folder::rewritten`]).
#[must_use]
pub fn plan_mapped(term: &KeraRef) -> (KeraRef, Rewrites) {
    let facts = facts(term, None);
    let mut marked = Marked::default();
    // Each loop: the subterms of its body that do not read its variables.
    let mut seen: crate::eval::Set<*const Kera> = crate::eval::Set::default();
    let mut stack = vec![term];
    while let Some(t) = stack.pop() {
        if !seen.insert(Arc::as_ptr(t)) {
            continue;
        }
        if let Some((vars, body)) = loop_body(t) {
            search(body, &vars, &facts, &mut marked);
        }
        stack.extend(t.children());
    }
    if marked.is_empty() {
        return (Arc::clone(term), Rewrites::default());
    }
    drop((facts, seen));
    wrap(term, &marked)
}

/// Where each node of a term went through [`plan_mapped`]: the node that
/// stands for it afterwards. A node not in the table went nowhere: it stands
/// for itself.
#[derive(Debug, Default)]
pub struct Rewrites(Map<*const Kera, KeraRef>);

impl Rewrites {
    /// The node that stands for the one whose identity was `at`, if the plan
    /// rebuilt anything at or below it.
    #[must_use]
    pub fn get(&self, at: *const Kera) -> Option<KeraRef> {
        self.0.get(&at).cloned()
    }
}

/// `term` with its heavy subterms that read the current state alone wrapped
/// in [`Kera::Memo`], wherever they stand – not only inside a loop.
///
/// For a term read again and again from one state: a fairness step, read
/// on every edge out of the state and in the probe of its enabledness.
/// Its LET-bound sums and comprehensions are a function of the state
/// alone, and are evaluated once per distinct state, not once per edge.
///
/// A recursive call is read here where [`plan`] leaves it: a call's node
/// has as its free names those its arguments show **and** those its
/// definition's body reads beyond its parameters – `Sum(f, S) == LET
/// RECURSIVE Add(_) Add(T) == … f[x] … IN Add(S)` reads `f` – so the
/// key holds every name the value depends on. `recursive` are the
/// definitions in scope; a call of one that is not there stays untaken.
///
/// Nothing is wrapped under a `'` or `ENABLED`, nor the set operand of a
/// membership test, for the reasons [`plan`] gives.
#[must_use]
pub fn plan_state(term: &KeraRef, recursive: &Map<String, crate::kera::RecDef>) -> KeraRef {
    let reads = reads_of(recursive);
    let facts = facts(term, Some(&reads));
    let mut marked = Marked::default();
    // Every node that can be memoised, the outermost first: what is marked
    // is not descended into.
    let mut seen: crate::eval::Set<*const Kera> = crate::eval::Set::default();
    let mut stack = vec![term];
    while let Some(t) = stack.pop() {
        if !seen.insert(Arc::as_ptr(t)) {
            continue;
        }
        let Some(f) = facts.get(t) else {
            continue;
        };
        if f.heavy
            && !f.impure
            && !f.free.is_empty()
            && f.free.len() <= MAX_INPUTS
            && !structural(t)
            && !matches!(t.as_ref(), Kera::In(..))
        {
            marked.insert(Arc::as_ptr(t), Arc::clone(f.free));
            continue;
        }
        if let Kera::In(x, _) = t.as_ref() {
            stack.push(x);
            continue;
        }
        stack.extend(t.children());
    }
    if marked.is_empty() {
        return Arc::clone(term);
    }
    drop((facts, seen));
    wrap(term, &marked).0
}

/// Per recursive operator: the names its body reads that its parameters do
/// not bind, and those of every operator it calls – to a fixed point, as
/// two operators may call one another.
fn reads_of(recursive: &Map<String, crate::kera::RecDef>) -> Map<String, Arc<[Name]>> {
    let mut reads: Map<String, Arc<[Name]>> = recursive
        .keys()
        .map(|k| (k.clone(), Arc::<[Name]>::from(vec![])))
        .collect();
    loop {
        let mut changed = false;
        for (name, def) in recursive {
            let facts = facts(&def.body, Some(&reads));
            let mut extra: Vec<Name> = facts
                .get(&def.body)
                .map(|f| f.free.to_vec())
                .unwrap_or_default()
                .into_iter()
                .filter(|n| !def.params.contains(n))
                .collect();
            extra.sort();
            extra.dedup();
            if reads.get(name).is_none_or(|old| old[..] != extra[..]) {
                reads.insert(name.clone(), Arc::from(extra));
                changed = true;
            }
        }
        if !changed {
            return reads;
        }
    }
}

/// A loop: the variables it binds afresh per element, and the body it
/// evaluates per element.
fn loop_body(t: &KeraRef) -> Option<(Vec<&Name>, &KeraRef)> {
    match t.as_ref() {
        Kera::Forall { var, body, .. }
        | Kera::Exists { var, body, .. }
        | Kera::Choose { var, body, .. }
        | Kera::ChooseUnbounded { var, body }
        | Kera::FunDef { var, body, .. }
        | Kera::Filter {
            var, pred: body, ..
        }
        | Kera::Map {
            var, expr: body, ..
        } => Some((vec![var], body)),
        Kera::RecFun(it) => {
            let crate::kera::RecFun {
                name, var, body, ..
            } = &**it;
            Some((vec![name, var], body))
        }
        Kera::Fold(it) => {
            let crate::kera::Fold {
                acc, elem, body, ..
            } = &**it;
            Some((vec![acc, elem], body))
        }
        _ => None,
    }
}

/// The nodes to wrap, each with its free names, the inputs its values are
/// kept by.
type Marked = Map<*const Kera, Arc<[Name]>>;

/// Mark the maximal subterms of a loop body that read none of `vars` and
/// are worth memoising.
fn search(body: &KeraRef, vars: &[&Name], facts: &FactTable, marked: &mut Marked) {
    let mut seen: crate::eval::Set<*const Kera> = crate::eval::Set::default();
    let mut stack = vec![body];
    while let Some(t) = stack.pop() {
        if !seen.insert(Arc::as_ptr(t)) {
            continue;
        }
        let Some(f) = facts.get(t) else {
            continue;
        };
        if !f.heavy {
            continue;
        }
        match t.as_ref() {
            // Evaluated against the successor.
            Kera::Prime(_) | Kera::Enabled(_) => continue,
            // The set is answered structurally, not built: only the element
            // may be memoised.
            Kera::In(x, _) => {
                stack.push(x);
                continue;
            }
            _ => {}
        }
        let invariant = !f.free.iter().any(|n| vars.contains(&n));
        if invariant
            && !f.impure
            && !f.free.is_empty()
            && f.free.len() <= MAX_INPUTS
            && !structural(t)
        {
            marked.insert(Arc::as_ptr(t), Arc::clone(f.free));
            continue;
        }
        stack.extend(t.children());
    }
}

/// A set the evaluator may answer membership in without building it:
/// memoising it would build it.
fn structural(t: &KeraRef) -> bool {
    matches!(
        t.as_ref(),
        Kera::Powerset(_)
            | Kera::FunSet { .. }
            | Kera::RecordSet(_)
            | Kera::Times(_)
            | Kera::Opaque(..)
    )
}

/// Free names, purity and weight of every node, bottom-up. A leaf below
/// `term` has no entry: it is neither impure nor heavy, and its parent reads
/// its name off it.
///
/// With `reads`, a recursive call is pure and reads what its definition's
/// body reads beyond its parameters; without it, a call is impure: its
/// reads are not known here, and nothing containing it is memoised.
fn facts(term: &KeraRef, reads: Option<&Map<String, Arc<[Name]>>>) -> FactTable {
    let mut out = FactTable::default();
    let mut stack: Vec<(&KeraRef, bool)> = vec![(term, false)];
    while let Some((t, expanded)) = stack.pop() {
        let key = Arc::as_ptr(t);
        if out.nodes.contains_key(&key) {
            continue;
        }
        let kids = t.children();
        if !expanded {
            stack.push((t, true));
            stack.extend(
                kids.into_iter()
                    .filter(|c| !crate::eval::is_leaf(c))
                    .map(|c| (c, false)),
            );
            continue;
        }
        let mut free: Arc<[Name]> = match t.as_ref() {
            Kera::Var(n) => vec![n.clone()].into(),
            _ => crate::eval::no_names(),
        };
        let call_reads = match t.as_ref() {
            Kera::RecCall { name, .. } => reads.and_then(|r| r.get(name.as_str())),
            _ => None,
        };
        let mut impure = matches!(t.as_ref(), Kera::Prime(_) | Kera::Enabled(_))
            || matches!(t.as_ref(), Kera::RecCall { .. }) && call_reads.is_none();
        let mut heavy = matches!(
            t.as_ref(),
            Kera::Except { .. }
                | Kera::Record(_)
                | Kera::SetEnum(_)
                | Kera::Tuple(_)
                | Kera::Filter { .. }
                | Kera::Map { .. }
                | Kera::FunDef { .. }
                | Kera::RecFun(..)
                | Kera::Forall { .. }
                | Kera::Exists { .. }
                | Kera::Choose { .. }
                | Kera::ChooseUnbounded { .. }
                | Kera::SetBin(..)
                | Kera::BigUnion(_)
                | Kera::Domain(_)
                | Kera::Fold(..)
                | Kera::Let { .. }
                | Kera::RecCall { .. }
                | Kera::Opaque(..)
        );
        // A node's names are its children's and its own minus the names it
        // binds. A list is built where two sources meet or a binder removes
        // a name; one source alone is its list, shared.
        for c in kids.clone() {
            if let Kera::Var(n) = c.as_ref() {
                free = crate::eval::with_name(free, n);
            } else if let Some(f) = out.get(c) {
                impure |= f.impure;
                heavy |= f.heavy;
                if !f.free.is_empty() {
                    free = if free.is_empty() {
                        Arc::clone(f.free)
                    } else {
                        crate::eval::merged(&free, f.free)
                    };
                }
            }
        }
        if let Some(extra) = call_reads {
            free = if free.is_empty() {
                Arc::clone(extra)
            } else {
                crate::eval::merged(&free, extra)
            };
        }
        let bound = t.binders();
        if !bound.is_empty() {
            free = crate::eval::without(free, &bound);
        }
        out.insert(t, free, impure, heavy);
    }
    out
}

/// `term` rebuilt with the marked nodes wrapped, each node once; with where
/// every original node went.
fn wrap(term: &KeraRef, marked: &Marked) -> (KeraRef, Rewrites) {
    // `term` holds every node looked up, so an address is one node's.
    let mut done: Map<*const Kera, KeraRef> = Map::default();
    let mut stack: Vec<(&KeraRef, bool)> = vec![(term, false)];
    while let Some((t, expanded)) = stack.pop() {
        let key = Arc::as_ptr(t);
        if done.contains_key(&key) {
            continue;
        }
        // Beneath a `'` or `ENABLED` the term stays as it was lowered: a
        // node shared with an unprimed use – `UNCHANGED rest`, with
        // `rest == <<a, b>>`, is `rest' = rest` over one node – would
        // otherwise be wrapped under the prime too, where the successor
        // enumeration reads an assignment's target by its shape. No memo is
        // looked up there anyway.
        if matches!(t.as_ref(), Kera::Prime(_) | Kera::Enabled(_)) {
            done.insert(key, Arc::clone(t));
            continue;
        }
        let kids = t.children();
        if !expanded {
            stack.push((t, true));
            // A leaf is never wrapped and has nothing below it.
            stack.extend(
                kids.into_iter()
                    .filter(|c| !crate::eval::is_leaf(c))
                    .map(|c| (c, false)),
            );
            continue;
        }
        // The list of the children is built only where one of them stands
        // for another node than itself.
        let changed = kids.clone().any(|c| {
            done.get(&Arc::as_ptr(c))
                .is_some_and(|n| !Arc::ptr_eq(n, c))
        });
        let mut new = if changed {
            let new_kids: Vec<KeraRef> = kids
                .map(|c| Arc::clone(done.get(&Arc::as_ptr(c)).unwrap_or(c)))
                .collect();
            crate::lower::rebuild(t, true, &new_kids)
        } else {
            Arc::clone(t)
        };
        if let Some(free) = marked.get(&key) {
            new = Kera::Memo {
                vars: Arc::new(Box::from(&free[..])),
                body: new,
                node: MemoId::fresh(),
            }
            .rc();
        }
        done.insert(key, new);
    }
    let root = Arc::clone(done.get(&Arc::as_ptr(term)).unwrap_or(term));
    // A node that stands for itself went nowhere.
    done.retain(|at, new| Arc::as_ptr(new) != *at);
    done.shrink_to_fit();
    (root, Rewrites(done))
}

#[cfg(test)]
mod tests {
    use super::{plan, plan_state};
    use crate::eval::{Env, Evaluator, Map, RecursiveScope};
    use crate::kera::{ArithOp, Kera, KeraRef, Name, RecDef};
    use crate::reads::Log;
    use crate::value::Value;
    use std::sync::Arc;

    /// A thread's own miss is the threads' hit, inside a search and not
    /// outside one; and a value is its node's alone.
    #[test]
    fn a_thread_s_own_miss_is_the_threads_hit() {
        use super::{Key, MemoId, MemoScope, SharedMemo, entry, get, put};

        let shared = Arc::new(SharedMemo::default());
        let node = MemoId::fresh();
        let vars = [Name::from("x"), Name::from("b")];
        let env: Env = [
            (vars[0].clone(), Value::Int(7)),
            (vars[1].clone(), Value::Bool(true)),
        ]
        .into_iter()
        .collect();
        let key = Key::of(node, &vars, &env).expect("both have an identity");
        {
            let _search = MemoScope::enter(Arc::clone(&shared));
            assert!(get(&key, false).is_none());
            put(&key, entry(&vars, &env, &Value::Int(14)), Log::Unknown);
            assert_eq!(get(&key, false).map(|(v, _)| v), Some(Value::Int(14)));
        }
        std::thread::scope(|s| {
            s.spawn(|| {
                assert!(get(&key, false).is_none(), "outside the search");
                let search = MemoScope::enter(Arc::clone(&shared));
                assert_eq!(get(&key, false).map(|(v, _)| v), Some(Value::Int(14)));
                drop(search);
                assert_eq!(
                    get(&key, false).map(|(v, _)| v),
                    Some(Value::Int(14)),
                    "and is its own now"
                );
            });
        });
        // Another node's, or another input's, is another key, though the
        // hashes be alike.
        let other = Key::of(MemoId::fresh(), &vars, &env).expect("an identity");
        assert!(
            get(
                &Key {
                    hash: key.hash,
                    ..other
                },
                false
            )
            .is_none()
        );
        let mut env = env.clone();
        env.insert(vars[0].clone(), Value::Int(8));
        let other = Key::of(node, &vars, &env).expect("an identity");
        assert!(
            get(
                &Key {
                    hash: key.hash,
                    ..other
                },
                false
            )
            .is_none()
        );
        // And a name the environment does not hold keys nothing.
        assert!(Key::of(node, &[Name::from("y")], &env).is_none());
    }

    /// A full set forgets what was asked for longest ago, and keeps what is
    /// asked for however much else is kept.
    #[test]
    fn a_full_set_keeps_what_is_asked_for() {
        use super::{Key, MemoId, WAYS, Ways, entry};

        let node = MemoId::fresh();
        let vars = [Name::from("x")];
        let at = |i: usize| -> (Key, Env) {
            let env: Env = [(vars[0].clone(), Value::Int(i as i128))]
                .into_iter()
                .collect();
            (Key::of(node, &vars, &env).expect("an identity"), env)
        };
        let answer = |ways: &mut Ways, i: usize| {
            ways.get(&at(i).0, false)
                .and_then(|(e, _)| e.last().cloned())
        };
        let mut ways = Ways::default();
        for i in 0..3 * WAYS {
            let (key, env) = at(i);
            let gone = ways
                .put(
                    &key,
                    entry(&vars, &env, &Value::Int(i as i128 + 1)),
                    Log::Unknown,
                )
                .0;
            assert_eq!(gone.is_some(), i >= WAYS);
            assert_eq!(answer(&mut ways, 0), Some(Value::Int(1)), "after {i}");
        }
        assert!(answer(&mut ways, 1).is_none());
        let last = 3 * WAYS - 1;
        assert_eq!(answer(&mut ways, last), Some(Value::Int(last as i128 + 1)));
    }

    /// A name beside a heavy subterm is among the memo's inputs, and what
    /// the plan left alone is not in its table.
    #[test]
    fn a_leaf_s_name_is_an_input() {
        // `\E v \in {1} : [a |-> x, b |-> <<y, x>>] = v`
        let record = Kera::Record(vec![
            (Name::from("a"), var("x")),
            (Name::from("b"), Kera::Tuple(vec![var("y"), var("x")]).rc()),
        ])
        .rc();
        let set = Kera::SetEnum(vec![int(1)]).rc();
        let term = Kera::Exists {
            var: Name::from("v"),
            set: Arc::clone(&set),
            body: Kera::Eq(Arc::clone(&record), var("v")).rc(),
        }
        .rc();
        let (planned, went) = super::plan_mapped(&term);
        assert!(!Arc::ptr_eq(&planned, &term));
        let Some(memo) = went.get(Arc::as_ptr(&record)) else {
            panic!("the record is memoised");
        };
        let Kera::Memo { vars, .. } = memo.as_ref() else {
            panic!("not a memo node: {memo:?}");
        };
        let mut names: Vec<&str> = vars.iter().map(Name::as_str).collect();
        names.sort_unstable();
        assert_eq!(names, ["x", "y"]);
        assert!(went.get(Arc::as_ptr(&set)).is_none());
    }

    fn var(n: &str) -> KeraRef {
        Kera::Var(Name::from(n)).rc()
    }

    fn int(n: i64) -> KeraRef {
        Kera::Int(n.to_string()).rc()
    }

    fn def(name: &str, params: &[&str], body: KeraRef) -> (String, RecDef) {
        (
            name.to_string(),
            RecDef {
                name: Name::from(name),
                params: params.iter().map(|p| Name::from(*p)).collect(),
                body,
                closed: false,
            },
        )
    }

    /// `Twice(T) == IF T = 0 THEN 0 ELSE x + Twice(T - 1)`, with `x` read
    /// from the scope around the recursive `LET` (so not `closed`), and
    /// its call `Twice(2)`.
    fn sum() -> (KeraRef, Map<String, RecDef>) {
        let d = def(
            "Twice",
            &["T"],
            Kera::Ite(
                Kera::Eq(var("T"), int(0)).rc(),
                int(0),
                Kera::Arith(
                    ArithOp::Add,
                    var("x"),
                    Kera::RecCall {
                        name: Name::from("Twice"),
                        args: vec![Kera::Arith(ArithOp::Sub, var("T"), int(1)).rc()].into(),
                    }
                    .rc(),
                )
                .rc(),
            )
            .rc(),
        );
        let term = Kera::RecCall {
            name: Name::from("Twice"),
            args: vec![int(2)].into(),
        }
        .rc();
        (term, [d].into_iter().collect())
    }

    /// The call `Twice(t)` in a state where `x` is `x` and `t` is `t`.
    fn eval(term: &KeraRef, recursive: Map<String, RecDef>, x: i64, t: i64) -> i128 {
        let _scope = RecursiveScope::enter(Arc::new(recursive));
        let mut env: Env = [
            (Name::from("x"), Value::Int(i128::from(x))),
            (Name::from("t"), Value::Int(i128::from(t))),
        ]
        .into_iter()
        .collect();
        let vars = Arc::new([Name::from("x"), Name::from("t")].into_iter().collect());
        match Evaluator::new().eval_in(term, &mut env, None, &vars) {
            Ok(Value::Int(i)) => i,
            other => panic!("an integer, not {other:?}"),
        }
    }

    /// What a term was planned into: `None` where no memo was placed, else
    /// the names its key is built from.
    fn keyed(planned: &KeraRef) -> Option<Vec<String>> {
        match planned.as_ref() {
            Kera::Memo { vars, .. } => {
                assert!(
                    matches!(planned.as_ref(), Kera::Memo { body, .. } if matches!(body.as_ref(), Kera::RecCall { .. })),
                    "the call itself"
                );
                Some(vars.iter().map(|n| n.to_string()).collect())
            }
            _ => None,
        }
    }

    /// A call whose body reads a name its argument does not show is
    /// memoised by [`plan_state`] with that name in its key, and by [`plan`]
    /// not at all.
    #[test]
    fn a_recursive_call_is_keyed_by_what_its_body_reads_beyond_its_arguments() {
        let (term, recursive) = sum();
        assert_eq!(keyed(&plan(&term)), None, "`plan` leaves a call alone");
        assert_eq!(
            keyed(&plan_state(&term, &recursive)),
            Some(vec!["x".into()])
        );
    }

    /// And the key is what the value depends on: another `x` is another
    /// value, the same `x` the one kept – with an argument of its own, as
    /// without one.
    #[test]
    fn the_memoised_call_reads_the_name_only_its_body_reads() {
        let (call, recursive) = sum();
        let planned = plan_state(&call, &recursive);
        assert_eq!(eval(&planned, recursive.clone(), 5, 0), 10);
        assert_eq!(eval(&planned, recursive.clone(), 7, 0), 14);
        assert_eq!(eval(&planned, recursive.clone(), 5, 0), 10);
        let arg = Kera::RecCall {
            name: Name::from("Twice"),
            args: vec![var("t")].into(),
        }
        .rc();
        let planned = plan_state(&arg, &recursive);
        assert_eq!(keyed(&planned), Some(vec!["t".into(), "x".into()]));
        assert_eq!(eval(&planned, recursive.clone(), 5, 3), 15);
        assert_eq!(eval(&planned, recursive.clone(), 7, 3), 21);
    }

    /// Three operators in a chain of calls, the last reading `q`: what it
    /// reads is what the first reads. A single pass over the table answers
    /// right only if it happens to visit them last first; over six triples
    /// of names it does not.
    #[test]
    fn a_chain_of_recursive_calls_reads_what_its_last_reads() {
        for n in 0..6 {
            let (a, b, c) = (format!("A{n}"), format!("B{n}"), format!("C{n}"));
            let call = |name: &str| {
                Kera::RecCall {
                    name: Name::from(name),
                    args: vec![].into(),
                }
                .rc()
            };
            let recursive: Map<String, RecDef> = [
                def(&a, &[], call(&b)),
                def(&b, &[], call(&c)),
                def(&c, &[], var("q")),
            ]
            .into_iter()
            .collect();
            let term = Kera::RecCall {
                name: Name::from(&a),
                args: vec![var("b")].into(),
            }
            .rc();
            let keys = keyed(&plan_state(&term, &recursive)).expect("memoised");
            assert_eq!(
                keys,
                vec!["b".to_string(), "q".to_string()],
                "{a} -> {b} -> {c}"
            );
        }
    }
}
