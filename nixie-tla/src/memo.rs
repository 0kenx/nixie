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

use std::sync::{Arc, Mutex, OnceLock};

use crate::eval::Map;
use crate::kera::{Kera, KeraRef, Name};
use crate::value::Value;

/// The most free names a memoised subterm may read: the key is an array of
/// this many identities, built without allocating.
pub const MAX_INPUTS: usize = 6;

/// Entries a generation of a table holds: a table keeps at most two
/// ([`Entries`]).
const GENERATION: usize = 1 << 10;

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
}

/// A memo key: the identities of the inputs, in the node's order, and the
/// hash they are found by, taken once for both tables that are asked.
pub(crate) struct Key {
    ids: [Ident; MAX_INPUTS],
    /// How many of `ids` the node has.
    n: usize,
    hash: u64,
}

impl Key {
    /// The key of a node that reads `vars`, in `env`; `None` where an input
    /// is not there or has no identity.
    pub(crate) fn of(vars: &[Name], env: &crate::eval::Env) -> Option<Self> {
        let mut ids = [Ident::None; MAX_INPUTS];
        for (slot, n) in ids.iter_mut().zip(vars) {
            *slot = env.get(n).and_then(Ident::of)?;
        }
        Some(Self::new(ids, vars.len().min(MAX_INPUTS)))
    }

    fn new(ids: [Ident; MAX_INPUTS], n: usize) -> Self {
        use std::hash::{BuildHasher, Hash, Hasher};
        let mut h = crate::eval::BuildHasher::default().build_hasher();
        for id in &ids[..n] {
            id.hash(&mut h);
        }
        Self {
            ids,
            n,
            hash: h.finish(),
        }
    }
}

/// One kept evaluation, in one allocation: the inputs in the node's order –
/// kept alive, so that their addresses stay theirs – and the value last.
///
/// The key is not kept beside them: it is the inputs' identities, read
/// back off the inputs where a lookup's hash matches. A copy's own table
/// and the threads' hold the same entry, not one each.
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

/// The entries of a table, each with its hash: found by the hash, then by
/// the identities of the inputs it keeps. A slot is the hash and a pointer,
/// where one that held the key and the value was ten times that – and a
/// table's empty slots cost what its full ones do.
///
/// In two generations, as a copying collector's nursery and a segmented
/// cache are: a table that is full forgets what was not asked for since it
/// last was, not everything. The search goes through the states layer by
/// layer, so a projection of the state recurs within a layer or two of where
/// it was first met, and hardly after – while a table that kept every one
/// was most of what a long run held.
#[derive(Default)]
struct Entries {
    /// What was put or asked for since the generations last turned.
    young: hashbrown::HashTable<(u64, Entry)>,
    /// What was young before that, and was not asked for since.
    old: hashbrown::HashTable<(u64, Entry)>,
}

impl Entries {
    fn get(&mut self, key: &Key) -> Option<Value> {
        let is = |(h, e): &(u64, Entry)| {
            *h == key.hash
                && e.len() == key.n + 1
                && e.iter()
                    .zip(&key.ids[..key.n])
                    .all(|(v, id)| Ident::of(v).as_ref() == Some(id))
        };
        if let Some((_, e)) = self.young.find(key.hash, is) {
            return e.last().cloned();
        }
        let ((_, e), _) = self.old.find_entry(key.hash, is).ok()?.remove();
        let value = e.last().cloned();
        self.put(key, e);
        value
    }

    /// Keep `entry`, which the table does not hold – or, of a table the
    /// threads share, may hold since it was asked: the first one found
    /// answers, and the two are equal.
    fn put(&mut self, key: &Key, entry: Entry) {
        if self.young.len() >= GENERATION {
            std::mem::swap(&mut self.young, &mut self.old);
            self.young.clear();
        }
        self.young
            .insert_unique(key.hash, (key.hash, entry), |(h, _)| *h);
    }

    fn len(&self) -> usize {
        self.young.len() + self.old.len()
    }
}

/// One memo node's values: per key, the inputs (kept alive, so their
/// addresses stay theirs) and the value.
///
/// A search's threads read one term, and only what a node has kept is
/// written: each thread has a table of its own in the node, which no other
/// thread touches, and asks the one they share when its own misses
/// ([`Self::share`]). Outside a search with threads there is the one table.
#[derive(Default)]
pub struct MemoTable {
    /// The calling thread's.
    own: Slot,
    threads: OnceLock<Threads>,
}

/// One thread's table, on cache lines of its own: a lock only its thread
/// takes is never waited for, and costs what an unshared line does.
#[derive(Default)]
#[repr(align(64))]
struct Slot(Mutex<Entries>);

/// What a memo node holds beside the calling thread's table once a search
/// has threads.
///
/// A key means the same to every thread – the identities of the state's
/// values, which the search's tables hand to every thread alike – so one
/// thread's miss is often another's hit: on the record-heavy family's cell,
/// eight threads evaluated the memoised bodies half again as often as one
/// thread did, and two and a half times as often on a small cell. An entry
/// is shared by the tables that hold it.
struct Threads {
    /// The other threads' own tables, by [`thread_index`] less one.
    slots: Box<[Slot]>,
    /// The table every thread asks when its own misses.
    shared: Mutex<Entries>,
}

thread_local! {
    /// Which of a search's threads this is: 0 for the calling thread, and
    /// for any thread that is not one of a search's.
    static THREAD: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
}

/// Make this thread the search's `w`th, the calling one being the 0th: it
/// keeps a memo node's values in the table that is its own.
pub fn enter_thread(w: usize) {
    THREAD.with(|t| t.set(w));
}

impl Slot {
    fn lock(&self) -> std::sync::MutexGuard<'_, Entries> {
        self.0.lock().unwrap_or_else(|e| e.into_inner())
    }
}

impl MemoTable {
    /// Make room for `threads` threads, the calling one among them. Once:
    /// a later call finds the room made.
    pub fn share(&self, threads: usize) {
        self.threads.get_or_init(|| Threads {
            slots: (1..threads).map(|_| Slot::default()).collect(),
            shared: Mutex::default(),
        });
    }

    /// This thread's table. A thread there is no room for has the calling
    /// thread's, which the lock makes slower and not wrong.
    fn mine(&self) -> &Slot {
        match (THREAD.with(std::cell::Cell::get), self.threads.get()) {
            (w @ 1.., Some(t)) => t.slots.get(w - 1).unwrap_or(&self.own),
            _ => &self.own,
        }
    }

    pub(crate) fn get(&self, key: &Key) -> Option<Value> {
        if let Some(v) = self.mine().lock().get(key) {
            return Some(v);
        }
        let shared = &self.threads.get()?.shared;
        shared.lock().unwrap_or_else(|e| e.into_inner()).get(key)
    }

    /// How many entries this thread keeps of its own.
    #[must_use]
    pub fn len(&self) -> usize {
        self.mine().lock().len()
    }

    /// Whether this thread keeps none of its own.
    #[must_use]
    pub fn is_empty(&self) -> bool {
        self.len() == 0
    }

    pub(crate) fn put(&self, key: &Key, entry: Entry) {
        if let Some(t) = self.threads.get() {
            t.shared
                .lock()
                .unwrap_or_else(|e| e.into_inner())
                .put(key, Arc::clone(&entry));
        }
        self.mine().lock().put(key, entry);
    }
}

/// Give every memo node of `terms` room for `threads` threads
/// ([`MemoTable::share`]).
pub fn share<'a>(terms: impl IntoIterator<Item = &'a KeraRef>, threads: usize) {
    let mut seen: crate::eval::Set<*const Kera> = crate::eval::Set::default();
    let mut stack: Vec<&KeraRef> = terms.into_iter().collect();
    while let Some(t) = stack.pop() {
        if crate::eval::is_leaf(t) || !seen.insert(Arc::as_ptr(t)) {
            continue;
        }
        if let Kera::Memo { table, .. } = t.as_ref() {
            table.share(threads);
        }
        stack.extend(t.children());
    }
}

impl std::fmt::Debug for MemoTable {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "MemoTable({} entries)", self.len())
    }
}

/// Two tables are equal when they are one table: a memo node is equal to
/// another only as the same node.
impl PartialEq for MemoTable {
    fn eq(&self, other: &Self) -> bool {
        std::ptr::eq(self, other)
    }
}

/// Two tables are equal exactly when they are one, so the derived `Eq` and
/// `Hash` of a term holding one are the pointer's.
impl Eq for MemoTable {}

impl std::hash::Hash for MemoTable {
    fn hash<H: std::hash::Hasher>(&self, state: &mut H) {
        (std::ptr::from_ref(self) as usize).hash(state);
    }
}

/// What the plan knows of a node.
struct Facts {
    /// Free names, sorted.
    free: Arc<[Name]>,
    /// Reads the successor, or a recursive definition: never memoised.
    impure: bool,
    /// Builds or iterates: worth a lookup.
    heavy: bool,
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
        let Some(f) = facts.get(&Arc::as_ptr(t)) else {
            continue;
        };
        if f.heavy
            && !f.impure
            && !f.free.is_empty()
            && f.free.len() <= MAX_INPUTS
            && !structural(t)
            && !matches!(t.as_ref(), Kera::In(..))
        {
            marked.insert(Arc::as_ptr(t), Arc::clone(&f.free));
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
                .get(&Arc::as_ptr(&def.body))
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
fn search(body: &KeraRef, vars: &[&Name], facts: &Map<*const Kera, Facts>, marked: &mut Marked) {
    let mut seen: crate::eval::Set<*const Kera> = crate::eval::Set::default();
    let mut stack = vec![body];
    while let Some(t) = stack.pop() {
        if !seen.insert(Arc::as_ptr(t)) {
            continue;
        }
        let Some(f) = facts.get(&Arc::as_ptr(t)) else {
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
            marked.insert(Arc::as_ptr(t), Arc::clone(&f.free));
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
fn facts(term: &KeraRef, reads: Option<&Map<String, Arc<[Name]>>>) -> Map<*const Kera, Facts> {
    let mut out: Map<*const Kera, Facts> = Map::default();
    let mut stack: Vec<(&KeraRef, bool)> = vec![(term, false)];
    while let Some((t, expanded)) = stack.pop() {
        let key = Arc::as_ptr(t);
        if out.contains_key(&key) {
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
            } else if let Some(f) = out.get(&Arc::as_ptr(c)) {
                impure |= f.impure;
                heavy |= f.heavy;
                if !f.free.is_empty() {
                    free = if free.is_empty() {
                        Arc::clone(&f.free)
                    } else {
                        crate::eval::merged(&free, &f.free)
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
        out.insert(
            key,
            Facts {
                free,
                impure,
                heavy,
            },
        );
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
                table: Arc::new(MemoTable::default()),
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
    use crate::value::Value;
    use std::sync::Arc;

    /// A thread's own miss is the threads' hit, and a table with no threads
    /// is asked alone.
    #[test]
    fn a_thread_s_own_miss_is_the_threads_hit() {
        use super::{Key, MemoTable, enter_thread, entry};

        let table = MemoTable::default();
        table.share(2);
        let alone = MemoTable::default();
        let vars = [Name::from("x"), Name::from("b")];
        let env: Env = [
            (vars[0].clone(), Value::Int(7)),
            (vars[1].clone(), Value::Bool(true)),
        ]
        .into_iter()
        .collect();
        let key = Key::of(&vars, &env).expect("both have an identity");
        let kept = || entry(&vars, &env, &Value::Int(14));
        assert!(table.get(&key).is_none());
        table.put(&key, kept());
        assert_eq!(table.len(), 1);
        // The other thread's own table is empty: the threads' answered.
        std::thread::scope(|s| {
            s.spawn(|| {
                enter_thread(1);
                assert!(table.is_empty());
                assert_eq!(table.get(&key), Some(Value::Int(14)));
                assert!(table.is_empty());
            });
        });
        // A table with no threads is asked alone.
        assert!(alone.get(&key).is_none());
        alone.put(&key, kept());
        assert_eq!(alone.get(&key), Some(Value::Int(14)));
        // Another input is another key, though the hashes be alike.
        let mut other = env.clone();
        other.insert(vars[0].clone(), Value::Int(8));
        let other = Key::of(&vars, &other).expect("both have an identity");
        assert!(alone.get(&other).is_none());
        let alike = Key {
            hash: key.hash,
            ..other
        };
        assert!(alone.get(&alike).is_none());
        // And a name the environment does not hold keys nothing.
        assert!(Key::of(&[Name::from("y")], &env).is_none());
    }

    /// A full table forgets what was not asked for while a generation went
    /// by, keeps what was, and never holds more than two.
    #[test]
    fn a_full_table_keeps_what_is_asked_for() {
        use super::{Entries, GENERATION, Key, entry};

        let vars = [Name::from("x")];
        let at = |i: usize| -> (Key, Env) {
            let env: Env = [(vars[0].clone(), Value::Int(i as i128))]
                .into_iter()
                .collect();
            (Key::of(&vars, &env).expect("an identity"), env)
        };
        let mut table = Entries::default();
        for i in 0..3 * GENERATION {
            let (key, env) = at(i);
            table.put(&key, entry(&vars, &env, &Value::Int(i as i128 + 1)));
            assert_eq!(table.get(&at(0).0), Some(Value::Int(1)), "after {i}");
            assert!(table.len() <= 2 * GENERATION);
        }
        assert!(table.get(&at(1).0).is_none());
        let last = 3 * GENERATION - 1;
        assert_eq!(table.get(&at(last).0), Some(Value::Int(last as i128 + 1)));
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
