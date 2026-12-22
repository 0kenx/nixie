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
use std::rc::Rc;

use crate::eval::Map;
use crate::kera::{Kera, KeraRef, Name};
use crate::value::Value;

/// The most free names a memoised subterm may read: the key is an array of
/// this many identities, built without allocating.
pub const MAX_INPUTS: usize = 6;

/// Entries one memo node keeps before it forgets them all.
const CAPACITY: usize = 1 << 16;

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

/// A memo key: the identities of the inputs, in the node's order.
pub(crate) type Key = [Ident; MAX_INPUTS];

/// One memo node's values: per key, the inputs (kept alive, so their
/// addresses stay theirs) and the value. A node that is one thread's copy
/// of a lowered term also asks the threads' table ([`SharedMemo`]) when
/// its own misses.
#[derive(Default)]
pub struct MemoTable {
    entries: RefCell<Map<Key, (Box<[Value]>, Value)>>,
    shared: Option<std::sync::Arc<SharedMemo>>,
}

impl MemoTable {
    /// This table, asking the threads' as well when its own misses.
    #[must_use]
    pub fn with_shared(mut self, shared: std::sync::Arc<SharedMemo>) -> Self {
        self.shared = Some(shared);
        self
    }

    pub(crate) fn get(&self, key: &Key) -> Option<Value> {
        if let Some((_, v)) = self.entries.borrow().get(key) {
            return Some(v.clone());
        }
        self.shared.as_ref().and_then(|s| s.get(key))
    }

    /// How many entries it keeps of its own.
    #[must_use]
    pub fn len(&self) -> usize {
        self.entries.borrow().len()
    }

    /// Whether it keeps no entry of its own.
    #[must_use]
    pub fn is_empty(&self) -> bool {
        self.len() == 0
    }

    pub(crate) fn put(&self, key: Key, inputs: Box<[Value]>, value: Value) {
        if let Some(shared) = &self.shared {
            shared.put(key, inputs.clone(), value.clone());
        }
        let mut entries = self.entries.borrow_mut();
        if entries.len() >= CAPACITY {
            entries.clear();
        }
        entries.insert(key, (inputs, value));
    }
}

/// A memo node's values, shared by the threads that hold copies of the
/// node: each copy's own table is asked first, this one when it misses.
///
/// The copies a search's threads built of one lowered term have a table
/// of their own apiece, and a key means the same in each – the identities
/// of the state's values, which the search's tables hand to every thread
/// alike – so one thread's miss is often another's hit: on the
/// record-heavy family's cell, eight threads evaluated the memoised
/// bodies half again as often as one thread did, and two and a half times
/// as often on a small cell. The inputs are kept alive here as in a
/// copy's own table, so an address stays theirs while the entry does.
#[derive(Default)]
pub struct SharedMemo {
    entries: std::sync::Mutex<Map<Key, (Box<[Value]>, Value)>>,
}

impl SharedMemo {
    /// An empty table.
    #[must_use]
    pub fn new() -> Self {
        Self::default()
    }

    pub(crate) fn get(&self, key: &Key) -> Option<Value> {
        self.entries
            .lock()
            .unwrap_or_else(|e| e.into_inner())
            .get(key)
            .map(|(_, v)| v.clone())
    }

    pub(crate) fn put(&self, key: Key, inputs: Box<[Value]>, value: Value) {
        let mut entries = self.entries.lock().unwrap_or_else(|e| e.into_inner());
        if entries.len() >= CAPACITY {
            entries.clear();
        }
        entries.insert(key, (inputs, value));
    }

    /// How many entries it keeps.
    #[must_use]
    pub fn len(&self) -> usize {
        self.entries.lock().unwrap_or_else(|e| e.into_inner()).len()
    }

    /// Whether it keeps no entry.
    #[must_use]
    pub fn is_empty(&self) -> bool {
        self.len() == 0
    }
}

impl std::fmt::Debug for MemoTable {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "MemoTable({} entries)", self.entries.borrow().len())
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
    free: Rc<[Name]>,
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
    let mut marked: crate::eval::Set<*const Kera> = crate::eval::Set::default();
    // Each loop: the subterms of its body that do not read its variables.
    let mut seen: crate::eval::Set<*const Kera> = crate::eval::Set::default();
    let mut stack = vec![term];
    while let Some(t) = stack.pop() {
        if !seen.insert(Rc::as_ptr(t)) {
            continue;
        }
        if let Some((vars, body)) = loop_body(t) {
            search(body, &vars, &facts, &mut marked);
        }
        stack.extend(t.children());
    }
    if marked.is_empty() {
        return (Rc::clone(term), Rewrites::default());
    }
    wrap(term, &facts, &marked)
}

/// Where each node of a term went through [`plan_mapped`]: the node that
/// stands for it afterwards, itself when nothing below it changed. A node
/// not in the table went nowhere.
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
    let mut marked: crate::eval::Set<*const Kera> = crate::eval::Set::default();
    // Every node that can be memoised, the outermost first: what is marked
    // is not descended into.
    let mut seen: crate::eval::Set<*const Kera> = crate::eval::Set::default();
    let mut stack = vec![term];
    while let Some(t) = stack.pop() {
        if !seen.insert(Rc::as_ptr(t)) {
            continue;
        }
        let Some(f) = facts.get(&Rc::as_ptr(t)) else {
            continue;
        };
        if f.heavy
            && !f.impure
            && !f.free.is_empty()
            && f.free.len() <= MAX_INPUTS
            && !structural(t)
            && !matches!(t.as_ref(), Kera::In(..))
        {
            marked.insert(Rc::as_ptr(t));
            continue;
        }
        if let Kera::In(x, _) = t.as_ref() {
            stack.push(x);
            continue;
        }
        stack.extend(t.children());
    }
    if marked.is_empty() {
        return Rc::clone(term);
    }
    wrap(term, &facts, &marked).0
}

/// Per recursive operator: the names its body reads that its parameters do
/// not bind, and those of every operator it calls – to a fixed point, as
/// two operators may call one another.
fn reads_of(recursive: &Map<String, crate::kera::RecDef>) -> Map<String, Rc<[Name]>> {
    let mut reads: Map<String, Rc<[Name]>> = recursive
        .keys()
        .map(|k| (k.clone(), Rc::<[Name]>::from(vec![])))
        .collect();
    loop {
        let mut changed = false;
        for (name, def) in recursive {
            let facts = facts(&def.body, Some(&reads));
            let mut extra: Vec<Name> = facts
                .get(&Rc::as_ptr(&def.body))
                .map(|f| f.free.to_vec())
                .unwrap_or_default()
                .into_iter()
                .filter(|n| !def.params.contains(n))
                .collect();
            extra.sort();
            extra.dedup();
            if reads.get(name).is_none_or(|old| old[..] != extra[..]) {
                reads.insert(name.clone(), Rc::from(extra));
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
        Kera::RecFun {
            name, var, body, ..
        } => Some((vec![name, var], body)),
        Kera::Fold {
            acc, elem, body, ..
        } => Some((vec![acc, elem], body)),
        _ => None,
    }
}

/// Mark the maximal subterms of a loop body that read none of `vars` and
/// are worth memoising.
fn search(
    body: &KeraRef,
    vars: &[&Name],
    facts: &Map<*const Kera, Facts>,
    marked: &mut crate::eval::Set<*const Kera>,
) {
    let mut seen: crate::eval::Set<*const Kera> = crate::eval::Set::default();
    let mut stack = vec![body];
    while let Some(t) = stack.pop() {
        if !seen.insert(Rc::as_ptr(t)) {
            continue;
        }
        let Some(f) = facts.get(&Rc::as_ptr(t)) else {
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
            marked.insert(Rc::as_ptr(t));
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

/// Free names, purity and weight of every node, bottom-up.
///
/// With `reads`, a recursive call is pure and reads what its definition's
/// body reads beyond its parameters; without it, a call is impure: its
/// reads are not known here, and nothing containing it is memoised.
fn facts(term: &KeraRef, reads: Option<&Map<String, Rc<[Name]>>>) -> Map<*const Kera, Facts> {
    let mut out: Map<*const Kera, Facts> = Map::default();
    let mut stack: Vec<(&KeraRef, bool)> = vec![(term, false)];
    while let Some((t, expanded)) = stack.pop() {
        let key = Rc::as_ptr(t);
        if out.contains_key(&key) {
            continue;
        }
        let kids = t.children();
        if !expanded {
            stack.push((t, true));
            stack.extend(kids.into_iter().map(|c| (c, false)));
            continue;
        }
        let mut free: Rc<[Name]> = match t.as_ref() {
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
                | Kera::RecFun { .. }
                | Kera::Forall { .. }
                | Kera::Exists { .. }
                | Kera::Choose { .. }
                | Kera::ChooseUnbounded { .. }
                | Kera::SetBin(..)
                | Kera::BigUnion(_)
                | Kera::Domain(_)
                | Kera::Fold { .. }
                | Kera::Let { .. }
                | Kera::RecCall { .. }
                | Kera::Opaque(..)
        );
        // A node's names are its children's and its own minus the names it
        // binds. A list is built where two sources meet or a binder removes
        // a name; one source alone is its list, shared.
        for c in kids.clone() {
            if let Some(f) = out.get(&Rc::as_ptr(c)) {
                impure |= f.impure;
                heavy |= f.heavy;
                if !f.free.is_empty() {
                    free = if free.is_empty() {
                        Rc::clone(&f.free)
                    } else {
                        crate::eval::merged(&free, &f.free)
                    };
                }
            }
        }
        if let Some(extra) = call_reads {
            free = if free.is_empty() {
                Rc::clone(extra)
            } else {
                crate::eval::merged(&free, extra)
            };
        }
        let bound = t.binders();
        if !bound.is_empty() && !free.is_empty() {
            free = free
                .iter()
                .filter(|n| !bound.contains(n))
                .cloned()
                .collect();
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
fn wrap(
    term: &KeraRef,
    facts: &Map<*const Kera, Facts>,
    marked: &crate::eval::Set<*const Kera>,
) -> (KeraRef, Rewrites) {
    let mut done: Map<*const Kera, (KeraRef, KeraRef)> = Map::default();
    let mut stack: Vec<(&KeraRef, bool)> = vec![(term, false)];
    while let Some((t, expanded)) = stack.pop() {
        let key = Rc::as_ptr(t);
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
            done.insert(key, (Rc::clone(t), Rc::clone(t)));
            continue;
        }
        let kids = t.children();
        if !expanded {
            stack.push((t, true));
            stack.extend(kids.into_iter().map(|c| (c, false)));
            continue;
        }
        // The list of the children is built only where one of them stands
        // for another node than itself.
        let changed = kids.clone().any(|c| {
            done.get(&Rc::as_ptr(c))
                .is_some_and(|(_, n)| !Rc::ptr_eq(n, c))
        });
        let mut new = if changed {
            let new_kids: Vec<KeraRef> = kids
                .map(|c| {
                    done.get(&Rc::as_ptr(c))
                        .map_or_else(|| Rc::clone(c), |(_, n)| Rc::clone(n))
                })
                .collect();
            crate::lower::rebuild(t, true, &new_kids)
        } else {
            Rc::clone(t)
        };
        if marked.contains(&key)
            && let Some(f) = facts.get(&key)
        {
            new = Kera::Memo {
                vars: Rc::clone(&f.free),
                body: new,
                table: Rc::new(MemoTable::default()),
            }
            .rc();
        }
        done.insert(key, (Rc::clone(t), new));
    }
    let root = done
        .get(&Rc::as_ptr(term))
        .map_or_else(|| Rc::clone(term), |(_, n)| Rc::clone(n));
    let rewrites = Rewrites(done.into_iter().map(|(at, (_, new))| (at, new)).collect());
    (root, rewrites)
}

#[cfg(test)]
mod tests {
    use super::{plan, plan_state};
    use crate::eval::{Env, Evaluator, Map, RecursiveScope};
    use crate::kera::{ArithOp, Kera, KeraRef, Name, RecDef};
    use crate::value::Value;
    use std::rc::Rc;

    /// A copy's own miss is the threads' hit, and a table with no threads'
    /// table is asked alone.
    #[test]
    fn a_copys_own_miss_is_the_threads_hit() {
        use super::{Ident, MAX_INPUTS, MemoTable, SharedMemo};
        use crate::value::Value;
        use std::sync::Arc;

        let shared = Arc::new(SharedMemo::new());
        let a = MemoTable::default().with_shared(Arc::clone(&shared));
        let b = MemoTable::default().with_shared(Arc::clone(&shared));
        let alone = MemoTable::default();
        let mut key = [Ident::None; MAX_INPUTS];
        key[0] = Ident::Int(7);
        key[1] = Ident::Bool(true);
        assert!(b.get(&key).is_none());
        a.put(key, Box::new([Value::Int(7)]), Value::Int(14));
        // `b`'s own table is empty: the threads' answered.
        assert_eq!(b.get(&key), Some(Value::Int(14)));
        assert!(b.is_empty());
        assert_eq!(a.len(), 1);
        assert_eq!(shared.len(), 1);
        // A table of a term no thread copies is asked alone.
        assert!(alone.get(&key).is_none());
        alone.put(key, Box::new([Value::Int(7)]), Value::Int(14));
        assert_eq!(alone.get(&key), Some(Value::Int(14)));
        assert_eq!(shared.len(), 1);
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
                        args: vec![Kera::Arith(ArithOp::Sub, var("T"), int(1)).rc()],
                    }
                    .rc(),
                )
                .rc(),
            )
            .rc(),
        );
        let term = Kera::RecCall {
            name: Name::from("Twice"),
            args: vec![int(2)],
        }
        .rc();
        (term, [d].into_iter().collect())
    }

    /// The call `Twice(t)` in a state where `x` is `x` and `t` is `t`.
    fn eval(term: &KeraRef, recursive: Map<String, RecDef>, x: i64, t: i64) -> i128 {
        let _scope = RecursiveScope::enter(Rc::new(recursive));
        let mut env: Env = [
            (Name::from("x"), Value::Int(i128::from(x))),
            (Name::from("t"), Value::Int(i128::from(t))),
        ]
        .into_iter()
        .collect();
        let vars = Rc::new([Name::from("x"), Name::from("t")].into_iter().collect());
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
            args: vec![var("t")],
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
                    args: vec![],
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
                args: vec![var("b")],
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
