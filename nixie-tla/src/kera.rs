//! **KerA** – the kernel language TLA+ reduces to.
//!
//! `agent/memory/guides/tla-frontend-design.md` §2 describes a two-level IR: a *surface* tree
//! that mirrors what the user wrote (that is
//! [`nixie_tla_syntax::ast`]), and a small kernel that is the only thing ever
//! encoded. This is the kernel.
//!
//! # Why a kernel at all
//!
//! TLA+ has a large surface: `CASE`, `LET`, records, `\subseteq`, `EXCEPT`
//! paths, tuple patterns, six spellings of `[`. Every downstream consumer –
//! typing, transition analysis, the encoder – would otherwise have to handle
//! all of it, and each would get a slightly different subset right. Reducing
//! once to a closed enum means everything after this point matches
//! exhaustively, so a new construct **breaks compilation** rather than
//! slipping through a `_ =>` arm. That is the same discipline the solver core
//! runs on, and it is the whole reason the extra pass earns its place.
//!
//! # Where this deliberately differs from Apalache
//!
//! Apalache's Keramelizer expands set operations away: `A \cup B` becomes a
//! comprehension, `\subseteq` becomes a quantifier. That is the right move
//! when the backend is an opaque SMT solver with no set theory, because the
//! expansion is the only way to say it.
//!
//! Nixie has `nixie-theories/src/set`. Keeping `\cup`, `\cap`, `\`, `SUBSET`
//! and `UNION` *in* the kernel is what lets the encoder hand them to a set
//! theory solver instead of blowing them into quantifiers first – opportunity
//! O3 in the design doc. Expanding them here would destroy exactly the
//! structure that optimisation needs, and it cannot be recovered afterwards.

use std::fmt;
use std::sync::Arc;
use std::sync::OnceLock;
use std::sync::atomic::{AtomicU32, Ordering};

/// A name in the kernel: a declared constant or variable, or a bound variable.
///
/// Bound variables are renamed during lowering so that every binder in a KerA
/// term is unique, which is what makes substitution capture-free without a
/// separate freshening pass.
///
/// A name is **interned**: equal names share one entry in the process's
/// table, and a `Name` is that entry's index with the hash of its text.
/// Equality is by the index – a compare of two words, as TLC's
/// `UniqueString` – and a clone copies them: nothing is counted, so a name
/// shared by every thread of a search costs nothing to share further,
/// where a counted pointer costs a cache line's journey per clone. Hashed
/// by the text's hash, and ordered by the text, so maps keyed by names
/// iterate as they did.
///
/// The interner is the process's, not a thread's: the explicit-state
/// search expands a layer on several threads and shares what it finds, so
/// a name interned on one thread is read on another, and two equal names
/// on two threads must be one entry for equality by index to hold. The
/// set is sharded by the text's hash, so threads naming different strings
/// rarely meet on a lock, and an interned name is found in one lookup.
///
/// The table is kept in chunks that are set once and never moved: reading
/// a name's text takes no lock and writes nothing, on any number of
/// threads.
#[derive(Clone)]
pub struct Name {
    /// The entry's index in the table.
    id: u32,
    /// The low half of the hash of the text, taken once at interning.
    hash: u32,
}

/// One interned name, as the table keeps it.
struct Entry {
    text: std::sync::Arc<str>,
}

/// Entries per chunk of the table.
const CHUNK: usize = 1 << 16;
/// The chunks the table may hold: as many as a `u32` indexes.
const MAX_CHUNKS: usize = 1 << 16;

/// The table: per chunk, its entries, each set once by the thread that
/// interned it. A chunk is made by the first thread to need it; a `OnceLock`
/// read is a load, not a read-modify-write, so the threads that read a name
/// write no cache line the others hold.
static CHUNKS: [OnceLock<Box<[OnceLock<Entry>]>>; MAX_CHUNKS] =
    [const { OnceLock::new() }; MAX_CHUNKS];

/// The next free index.
static NEXT: AtomicU32 = AtomicU32::new(0);

/// One shard of the interner: the text, and its index.
type NameSet = crate::eval::Map<std::sync::Arc<str>, u32>;

/// The interner's shards.
const NAME_SHARDS: usize = 64;

static NAMES: std::sync::LazyLock<[std::sync::Mutex<NameSet>; NAME_SHARDS]> =
    std::sync::LazyLock::new(|| std::array::from_fn(|_| std::sync::Mutex::new(NameSet::default())));

/// The hash of a text: the shard it belongs to, and what its name hashes by.
fn text_hash(s: &str) -> u64 {
    use std::hash::{BuildHasher, Hasher};
    let mut h = crate::eval::BuildHasher::default().build_hasher();
    h.write(s.as_bytes());
    h.finish()
}

/// Put `e` at index `id`: the chunk is made if this is its first entry.
fn publish(id: u32, e: Entry) {
    let i = id as usize;
    let chunk = CHUNKS[i / CHUNK].get_or_init(|| (0..CHUNK).map(|_| OnceLock::new()).collect());
    // Each index is handed out once, so its entry is set once, by its
    // owner; another's `Err` would be a bug to hear of, not to handle.
    if chunk[i % CHUNK].set(e).is_err() {
        debug_assert!(false, "a name's entry is set twice");
    }
}

impl Name {
    /// The name of a binder that is `h` high ([`crate::lower::Canonical`]):
    /// no identifier is spelled so.
    pub(crate) fn by_height(h: u32) -> Self {
        Self::from(format!("%{h}"))
    }

    /// Whether this is a name by height.
    pub(crate) fn is_by_height(&self) -> bool {
        self.as_str().starts_with('%')
    }

    /// The name spelled `s`: the one entry every equal name shares.
    #[must_use]
    pub fn new(s: &str) -> Self {
        let hash = text_hash(s);
        // A thread that panicked while naming left no half-done entry.
        let mut t = NAMES[(hash as usize) % NAME_SHARDS]
            .lock()
            .unwrap_or_else(|e| e.into_inner());
        if let Some(&id) = t.get(s) {
            return Self {
                id,
                hash: hash as u32,
            };
        }
        let n: std::sync::Arc<str> = std::sync::Arc::from(s);
        // Held to the end of the function: the entry is set and the shard's
        // set holds it before the lock goes, so a thread interning the same
        // text finds the index written out, never half of one.
        let id = NEXT.fetch_add(1, Ordering::Relaxed);
        debug_assert!(
            id < u32::MAX,
            "more names than a `u32` indexes: four billion of them"
        );
        publish(
            id,
            Entry {
                text: std::sync::Arc::clone(&n),
            },
        );
        t.insert(n, id);
        Self {
            id,
            hash: hash as u32,
        }
    }

    /// The hash of the text, taken once at interning: a bucket for a table
    /// keyed by name.
    pub(crate) fn hash32(&self) -> u32 {
        self.hash
    }

    /// Borrow the name text.
    #[must_use]
    pub fn as_str(&self) -> &str {
        let i = self.id as usize;
        // The entry is set before its index is handed out, so `None` is not
        // a case the caller can meet.
        CHUNKS[i / CHUNK]
            .get()
            .and_then(|c| c[i % CHUNK].get())
            .map_or("", |e| &e.text)
    }

    /// The identity of the one entry every equal name shares: the name's
    /// index, which no other name takes while the process runs.
    #[must_use]
    pub fn index(&self) -> u32 {
        self.id
    }
}

impl From<&str> for Name {
    fn from(s: &str) -> Self {
        Self::new(s)
    }
}

impl From<String> for Name {
    fn from(s: String) -> Self {
        Self::new(&s)
    }
}

impl From<&String> for Name {
    fn from(s: &String) -> Self {
        Self::new(s)
    }
}

impl PartialEq for Name {
    fn eq(&self, other: &Self) -> bool {
        self.id == other.id
    }
}

impl Eq for Name {}

/// Hashed by the hash of the text, taken once at interning: equal either
/// way, and the same from run to run, so the order a hash map iterates in
/// is too – and a run must be reproducible. Never by the index, which
/// depends on the order threads first name things in.
impl std::hash::Hash for Name {
    fn hash<H: std::hash::Hasher>(&self, h: &mut H) {
        h.write_u32(self.hash);
    }
}

impl PartialOrd for Name {
    fn partial_cmp(&self, other: &Self) -> Option<std::cmp::Ordering> {
        Some(self.cmp(other))
    }
}

impl Ord for Name {
    fn cmp(&self, other: &Self) -> std::cmp::Ordering {
        if self.id == other.id {
            return std::cmp::Ordering::Equal;
        }
        match ORDER.get() {
            Some(ranks) => {
                let rank = |n: &Self| ranks.get(n.id as usize).copied().unwrap_or(u32::MAX);
                rank(self)
                    .cmp(&rank(other))
                    .then_with(|| self.as_str().cmp(other.as_str()))
            }
            // Two of the names ranked by their text ([`freeze_order`]): the
            // order is the text's, read from a table and not from each text.
            None => match TEXT_RANKS
                .get()
                .and_then(|r| r.get(self.id as usize).zip(r.get(other.id as usize)))
            {
                Some((&a, &b)) if a != u32::MAX && b != u32::MAX => a.cmp(&b),
                _ => self.as_str().cmp(other.as_str()),
            },
        }
    }
}

/// The rank of each name by its index, where the process orders names by
/// something other than their text ([`order_names`]).
static ORDER: OnceLock<Box<[u32]>> = OnceLock::new();

/// The rank of each name by its index in the order of its text, of the
/// names interned when the order was frozen ([`freeze_order`]).
static TEXT_RANKS: OnceLock<Box<[u32]>> = OnceLock::new();

/// Order names as `names` lists them, and every other one after those, by
/// its text: for the whole process, and once.
///
/// TLC orders strings, record fields and model values by when its parser
/// first met each, and prints sets so and chooses by it; a run that must
/// read as TLC's sets the same order. To be called before any value is
/// built: a set sorted under one order is not sorted under another.
///
/// # Errors
///
/// An order is already in force.
pub fn order_names<'n>(names: impl IntoIterator<Item = &'n str>) -> Result<(), NamesOrdered> {
    let mut ranks: Vec<u32> = Vec::new();
    for (rank, name) in (0..).zip(names) {
        let at = Name::from(name).id as usize;
        if ranks.len() <= at {
            ranks.resize(at + 1, u32::MAX);
        }
        if ranks[at] == u32::MAX {
            ranks[at] = rank;
        }
    }
    ORDER.set(ranks.into()).map_err(|_| NamesOrdered)
}

/// Names are ordered once in a process ([`order_names`]).
#[derive(Debug, Clone, Copy, PartialEq, Eq, thiserror::Error)]
#[error("the order of names is already set")]
pub struct NamesOrdered;

/// Rank the names interned so far by their text, for the process: a
/// comparison of two of them is then a comparison of ranks, where it read
/// each text – two published chunks and a `memcmp` – and a search compares
/// names with every record field it finds and every set it sorts. The order
/// is the text's before and after, so a structure sorted under the one is
/// sorted under the other; a name interned later is compared by its text,
/// as every name was. Nothing comes of a second call, or of a call under
/// [`order_names`].
pub fn freeze_order() {
    if ORDER.get().is_some() || TEXT_RANKS.get().is_some() {
        return;
    }
    let most = NEXT.load(Ordering::Relaxed);
    let mut ids: Vec<u32> = (0..most).filter(|id| text_at(*id).is_some()).collect();
    ids.sort_unstable_by_key(|id| text_at(*id).unwrap_or_default());
    // A name not yet published when the ranks were read has none: it is
    // compared by its text, as a name interned later is.
    let mut ranks: Vec<u32> = vec![u32::MAX; most as usize];
    for (rank, id) in ids.into_iter().enumerate() {
        ranks[id as usize] = rank as u32;
    }
    let _ = TEXT_RANKS.set(ranks.into());
}

/// The text of the name of index `id`, where it is published.
fn text_at(id: u32) -> Option<&'static str> {
    let i = id as usize;
    CHUNKS[i / CHUNK]
        .get()
        .and_then(|c| c[i % CHUNK].get())
        .map(|e| &*e.text)
}

impl fmt::Debug for Name {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_tuple("Name").field(&self.as_str()).finish()
    }
}

impl fmt::Display for Name {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(self.as_str())
    }
}

#[cfg(test)]
mod name_tests {
    use super::Name;

    /// Equality is by index, so one entry per text on every thread is what
    /// a value shared between two of them rests on: with an interner per
    /// thread, the two names below are equal in text and unequal as
    /// values, and a set holding one does not hold the other.
    #[test]
    fn a_name_is_one_entry_on_every_thread() {
        let here = Name::new("shared");
        let there = std::thread::spawn(|| Name::new("shared"))
            .join()
            .expect("the other thread returns");
        assert_eq!(here, there);
        assert_eq!(here.index(), there.index());
        let mut set = crate::value::Members::new();
        assert!(set.insert(crate::Value::Str(here)));
        assert!(!set.insert(crate::Value::Str(there)));
    }

    /// Hashed by the text's hash and ordered by the text, as the counted
    /// pointer was; and a string value's identity is its name's index.
    #[test]
    fn a_name_hashes_by_its_text_and_orders_by_it() {
        use std::hash::{BuildHasher, Hasher};
        let hash = |n: &Name| {
            let mut h = crate::eval::BuildHasher::default().build_hasher();
            std::hash::Hash::hash(n, &mut h);
            h.finish()
        };
        let here = Name::new("shared");
        let again = Name::new("shared");
        let other = Name::new("other");
        assert_eq!(hash(&here), hash(&again));
        assert_ne!(hash(&here), hash(&other));
        assert!(other < here, "ordered by the text");
        assert_eq!(here.as_str(), "shared");
        assert_eq!(format!("{here} {other:?}"), "shared Name(\"other\")");
        assert_eq!(
            crate::memo::Ident::of(&crate::Value::Str(here.clone())),
            Some(crate::memo::Ident::Name(here.index()))
        );
    }

    /// Names interned when the order is frozen are ordered by rank, as by
    /// their text; one interned after is ordered with them by its text, and
    /// a second freezing changes nothing.
    #[test]
    fn names_are_ordered_by_rank_once_the_order_is_frozen() {
        let (m, z, a) = (
            Name::new("m-frozen"),
            Name::new("z-frozen"),
            Name::new("a-frozen"),
        );
        super::freeze_order();
        super::freeze_order();
        let mut sorted = [z.clone(), m.clone(), a.clone()];
        sorted.sort();
        assert_eq!(sorted, [a.clone(), m.clone(), z.clone()]);
        let early = Name::new("0-late");
        let late = Name::new("z-late");
        assert!(early < a, "a name interned after, before them by its text");
        assert!(m < late, "and after them");
        assert_eq!(Name::new("m-frozen"), m, "still one entry");
    }
}

/// Binary arithmetic.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
#[allow(missing_docs)]
pub enum ArithOp {
    Add,
    Sub,
    Mul,
    Div,
    Mod,
    Exp,
}

impl ArithOp {
    /// The TLA+ spelling.
    #[must_use]
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::Add => "+",
            Self::Sub => "-",
            Self::Mul => "*",
            Self::Div => "\\div",
            Self::Mod => "%",
            Self::Exp => "^",
        }
    }
}

/// Ordering comparisons.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
#[allow(missing_docs)]
pub enum CmpOp {
    Lt,
    Le,
    Gt,
    Ge,
}

impl CmpOp {
    /// The TLA+ spelling.
    #[must_use]
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::Lt => "<",
            Self::Le => "<=",
            Self::Gt => ">",
            Self::Ge => ">=",
        }
    }
}

/// Binary set operations kept in the kernel rather than expanded.
///
/// See the module docs: these survive lowering so the encoder can give them to
/// a set theory instead of a quantifier blow-up.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
#[allow(missing_docs)]
pub enum SetOp {
    Union,
    Intersect,
    Difference,
}

impl SetOp {
    /// The TLA+ spelling.
    #[must_use]
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::Union => "\\cup",
            Self::Intersect => "\\cap",
            Self::Difference => "\\",
        }
    }
}

/// A kernel expression.
///
/// Shared by [`Arc`] because lowering inlines operator definitions, which
/// duplicates subterms; sharing keeps that from blowing up.
pub type KeraRef = Arc<Kera>;

/// What a [`Kera::Fold`] folds over.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum FoldOver {
    /// A set. Order is unspecified in TLA+, so a fold over a set is only
    /// well defined when the operator is associative and commutative –
    /// Apalache does not check this either, and neither does this.
    Set,
    /// A sequence, folded left to right.
    SeqLeft,
}

/// What a [`Kera::RecFun`] holds: apart from the node, which most nodes are
/// smaller than.
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct RecFun {
    /// The name the body refers to itself by.
    pub name: Name,
    /// The bound variable.
    pub var: Name,
    /// The domain.
    pub set: KeraRef,
    /// The body, with `name` and `var` free.
    pub body: KeraRef,
}

/// What a [`Kera::Fold`] holds: apart from the node, as a [`RecFun`] is.
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct Fold {
    /// Whether the collection is a set or a sequence. They are genuinely
    /// different jobs, not a detail: a set's candidates may be absent and
    /// may repeat, and a fold that ignored either would count a member
    /// twice or count one that is not there.
    pub over: FoldOver,
    /// The accumulator parameter of the folding operator.
    pub acc: Name,
    /// The element parameter of the folding operator.
    pub elem: Name,
    /// The initial value.
    pub base: KeraRef,
    /// The set or sequence being folded over.
    pub collection: KeraRef,
    /// The operator's body, with `acc` and `elem` free.
    pub body: KeraRef,
}

/// The kernel language.
///
/// Deliberately closed and small. Everything the surface syntax offers is
/// either represented here or rejected by name during lowering – never
/// silently dropped.
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub enum Kera {
    // ======== names and literals ========
    /// A constant, variable, or bound variable.
    Var(Name),
    /// `x'`.
    Prime(KeraRef),
    /// An integer literal, kept as written so that wide values stay exact.
    Int(String),
    /// A string literal.
    Str(Name),
    /// `TRUE` / `FALSE`.
    Bool(bool),

    // ======== propositional ========
    /// `~p`.
    Not(KeraRef),
    /// n-ary conjunction. Empty means `TRUE`.
    And(Vec<KeraRef>),
    /// n-ary disjunction. Empty means `FALSE`.
    Or(Vec<KeraRef>),
    /// `IF c THEN t ELSE e`.
    Ite(KeraRef, KeraRef, KeraRef),

    // ======== binders (bounded only; unbounded forms are rejected in lowering) ========
    /// `\A x \in set : body`.
    Forall {
        /// The bound variable.
        var: Name,
        /// The set it ranges over.
        set: KeraRef,
        /// The body.
        body: KeraRef,
    },
    /// `\E x \in set : body`.
    Exists {
        /// The bound variable.
        var: Name,
        /// The set it ranges over.
        set: KeraRef,
        /// The body.
        body: KeraRef,
    },
    /// `CHOOSE x : body` – unbounded.
    ///
    /// TLA+ genuinely admits this, and `None == CHOOSE v : v \notin Values` is
    /// a standard idiom for a fresh value, so refusing it would reject a large
    /// share of real specs. The encoder must treat it as an uninterpreted
    /// constant constrained by `body`, not as a search.
    ChooseUnbounded {
        /// The bound variable.
        var: Name,
        /// The predicate.
        body: KeraRef,
    },
    /// `CHOOSE x \in set : body`.
    Choose {
        /// The bound variable.
        var: Name,
        /// The set it ranges over.
        set: KeraRef,
        /// The predicate.
        body: KeraRef,
    },

    // ======== equality and membership ========
    /// `a = b`.
    Eq(KeraRef, KeraRef),
    /// `a \in b`.
    In(KeraRef, KeraRef),

    // ======== sets ========
    /// `{a, b, c}`.
    SetEnum(Vec<KeraRef>),
    /// `{x \in set : pred}`.
    Filter {
        /// The bound variable.
        var: Name,
        /// The set being filtered.
        set: KeraRef,
        /// The predicate.
        pred: KeraRef,
    },
    /// `{expr : x \in set}`.
    Map {
        /// The bound variable.
        var: Name,
        /// The set being mapped over.
        set: KeraRef,
        /// The mapped expression.
        expr: KeraRef,
    },
    /// `\cup`, `\cap`, `\`.
    SetBin(SetOp, KeraRef, KeraRef),
    /// `SUBSET s`.
    Powerset(KeraRef),
    /// `UNION s`.
    BigUnion(KeraRef),
    /// `a .. b`.
    Range(KeraRef, KeraRef),
    /// `A \X B \X …`, always at least two components.
    Times(Vec<KeraRef>),

    // ======== functions ========
    /// `[x \in set |-> body]`.
    FunDef {
        /// The bound variable.
        var: Name,
        /// The domain.
        set: KeraRef,
        /// The body.
        body: KeraRef,
    },
    /// `f[x \in S] == … f[…] …` – a function defined in terms of itself.
    ///
    /// TLA+ allows this directly, with no `RECURSIVE` keyword, and it is how
    /// Fibonacci, factorial and every "sum of a sequence" is written. It is
    /// *not* an ordinary [`Kera::FunDef`]: inlining the body at the use site
    /// reproduces the body inside itself, and the only thing that stops is the
    /// lowering budget.
    ///
    /// The recursion is kept instead. `name` is free in `body`, standing for
    /// the function being defined, and whoever consumes this ties the knot –
    /// over a *finite* domain that is one equation per point and needs no
    /// quantifier, which is what makes it encodable at all.
    RecFun(Box<RecFun>),
    /// `f[arg]`.
    FunApp(KeraRef, KeraRef),
    /// `DOMAIN f`.
    Domain(KeraRef),
    /// `[f EXCEPT ![index] = value]`, always a single update: multi-update and
    /// multi-step `EXCEPT` forms are nested during lowering.
    Except {
        /// The function being updated.
        fun: KeraRef,
        /// The index to replace.
        index: KeraRef,
        /// The replacement value.
        value: KeraRef,
    },
    /// `[set -> cod]`.
    FunSet {
        /// The domain set.
        set: KeraRef,
        /// The codomain set.
        cod: KeraRef,
    },

    // ======== tuples and records ========
    /// `<<a, b>>`.
    Tuple(Vec<KeraRef>),
    /// `[a |-> x, b |-> y]`. Fields are sorted by name so that two records
    /// written in different orders are structurally equal.
    Record(Vec<(Name, KeraRef)>),
    /// `[a : S, b : T]`, fields sorted like [`Kera::Record`].
    RecordSet(Vec<(Name, KeraRef)>),

    // ======== variants (issue #17) ========
    /// `Variant("Tag", v)`: the value wrapped in a tagged union. The tag is
    /// a string literal at the kernel – a non-literal tag is refused at
    /// lowering, exactly as Apalache's type system refuses it.
    Variant {
        /// The tag, a string literal.
        tag: Name,
        /// The wrapped value.
        value: KeraRef,
    },
    /// `VariantTag(v)`: the tag a variant carries, as a string.
    VariantTag(KeraRef),
    /// `VariantGetUnsafe("Tag", v)` / `VariantGetOrElse("Tag", v, e)`: the
    /// payload when `v` carries `Tag`. Unsafe on the wrong tag leaves the
    /// value **unconstrained** – an SMT datatype selector off its own
    /// constructor, which is underspecified by the theory and never a
    /// default someone invented; `or_else` makes it the given value instead.
    VariantGet {
        /// The tag whose payload is read.
        tag: Name,
        /// The variant.
        value: KeraRef,
        /// The `VariantGetOrElse` default, when there is one.
        or_else: Option<KeraRef>,
    },
    /// `VariantFilter("Tag", S)`: the payloads of `S`'s members that
    /// carry `Tag`.
    VariantFilter {
        /// The tag to keep.
        tag: Name,
        /// The set of variants.
        set: KeraRef,
    },

    // ======== arithmetic ========
    /// Binary arithmetic.
    Arith(ArithOp, KeraRef, KeraRef),
    /// Unary minus.
    Neg(KeraRef),
    /// An ordering comparison.
    Cmp(CmpOp, KeraRef, KeraRef),

    // ======== folds ========
    /// `ApaFoldSet(Op, base, S)` and `ApaFoldSeqLeft(Op, base, seq)`.
    ///
    /// A fold is the one standard operator whose argument is an **operator**,
    /// and the kernel is deliberately first-order. Rather than grow a lambda
    /// and an operator type for it, the fold is its own binder: lowering keeps
    /// the operator's *body* with its two parameters free, and this node names
    /// them – exactly the shape `Forall` and `FunDef` already have.
    ///
    /// That is also what Apalache does in substance. Its rewriter receives the
    /// operator wrapped in a `LetInEx` and inlines it once per element
    /// (`FoldSetRule`, `FoldSeqRule`); naming the parameters here is the same
    /// thing without a general binding form the kernel has no other use for.
    Fold(Box<Fold>),

    /// An application that could not be inlined: an operator declared but not
    /// defined (a `CONSTANT Op(_, _)`), or one imported from a module that was
    /// not resolved.
    ///
    /// Kept rather than rejected so that a spec with a declared operator still
    /// lowers; the encoder decides what it can do with it.
    Opaque(Name, Box<[KeraRef]>),
    /// A call of a `RECURSIVE` operator (or one whose body names itself),
    /// kept as a call because inlining it never ends.
    ///
    /// Produced only by a lowerer built
    /// [`with_recursive_calls`](crate::lower::Lowerer::with_recursive_calls);
    /// the definition, its body lowered once with its parameters free, is in
    /// that lowerer's [`RecDef`] table, which whoever evaluates the call
    /// needs. Under a `'` the call means what `F(a)'` means: the body read in
    /// the successor state, which an evaluator gets by evaluating the body in
    /// the same (primed) mode as the call.
    RecCall {
        /// The definition's name, its key in the table.
        name: Name,
        /// The arguments, one per parameter.
        args: Box<[KeraRef]>,
    },
    /// `LET var == value IN body`, the binding kept: produced only by a
    /// lowerer built [`with_let_bindings`](crate::lower::Lowerer::with_let_bindings),
    /// for an evaluating consumer, which evaluates `value` once – on its
    /// first use, as TLC's lazy `LET` values are – where inlining it
    /// evaluated it at every use. The SMT encoder declines it.
    Let {
        /// The bound name, renamed apart like any binder.
        var: Name,
        /// The definition.
        value: KeraRef,
        /// Where it is in scope.
        body: KeraRef,
    },
    /// A value computed ahead of time: a ground subterm folded by
    /// [`crate::eval::Folder`], for the explicit-state engine. Never
    /// produced by the lowering; the SMT encoder declines it.
    Value(Box<crate::value::Value>),
    /// A loop-invariant subterm whose values are kept per input: placed by
    /// [`crate::memo::plan`], for the explicit-state engine. `vars` are the
    /// body's free names, the inputs a value is kept by. Never produced by
    /// the lowering; the SMT encoder declines it.
    Memo {
        /// The body's free names, sorted.
        vars: std::sync::Arc<Box<[Name]>>,
        /// The subterm.
        body: KeraRef,
        /// What its values are kept by, beside the inputs.
        node: crate::memo::MemoId,
    },
    /// `ENABLED A`: whether the action `A` has a successor from the current
    /// state. Produced only by a lowerer built
    /// [`with_enabled`](crate::lower::Lowerer::with_enabled), for an
    /// evaluating consumer that can enumerate successors
    /// ([`crate::eval::EnabledScope`]); the SMT encoder declines it.
    Enabled(KeraRef),
}

/// The kernel literal of a value: a term that evaluates to it.
///
/// `None` for a function that is neither a tuple nor a record – a literal
/// for it would need a definition over its domain, which no caller needs
/// yet – and for anything containing one.
#[must_use]
pub fn value_literal(v: &crate::Value) -> Option<KeraRef> {
    nixie_base::stack_guard!(None);
    use crate::Value;
    Some(match v {
        Value::Bool(b) => Kera::Bool(*b).rc(),
        Value::Int(i) => Kera::Int(i.to_string()).rc(),
        Value::Str(s) => Kera::Str(s.clone()).rc(),
        Value::Set(xs) => {
            let mut out = Vec::with_capacity(xs.len());
            for x in xs.iter() {
                out.push(value_literal(x)?);
            }
            Kera::SetEnum(out).rc()
        }
        Value::Tuple(xs) => {
            let mut out = Vec::with_capacity(xs.len());
            for x in xs.iter() {
                out.push(value_literal(x)?);
            }
            Kera::Tuple(out).rc()
        }
        Value::Record(fs) => {
            let mut out = Vec::with_capacity(fs.len());
            for (k, x) in fs.iter() {
                out.push((k.clone(), value_literal(x)?));
            }
            Kera::Record(out).rc()
        }
        Value::Variant(tag, x) => Kera::Variant {
            tag: Name::from(tag),
            value: value_literal(x)?,
        }
        .rc(),
        Value::Fun(_) => return None,
    })
}

/// A recursive operator's definition, lowered once: the body with the
/// parameters free, and every call in it (to itself or to another recursive
/// operator) a [`Kera::RecCall`].
#[derive(Debug, Clone, PartialEq)]
pub struct RecDef {
    /// The operator's name.
    pub name: Name,
    /// The parameters, renamed apart like any binder.
    pub params: Vec<Name>,
    /// The body.
    pub body: KeraRef,
    /// Whether a call's value is a function of its arguments and the state
    /// alone. A `LET RECURSIVE` operator's body may read the names bound
    /// around its `LET` – `Sum(f, S) == LET RECURSIVE Add(_) … f[x] … IN
    /// Add(S)` reads `f` – which a call's arguments do not determine, and
    /// its values are never kept.
    pub closed: bool,
}

/// A record field's value, as [`Children`] yields it.
fn field_value(f: &(Name, KeraRef)) -> &KeraRef {
    &f.1
}

/// Where [`Children`] draws a node's children from.
#[derive(Clone)]
enum ChildrenIn<'a> {
    /// A leaf: nothing.
    Done,
    One([&'a KeraRef; 1]),
    Two([&'a KeraRef; 2]),
    Three([&'a KeraRef; 3]),
    /// A node's own list: a conjunction, a tuple, a call's arguments.
    List(std::slice::Iter<'a, KeraRef>),
    /// A record's values.
    Fields(
        std::iter::Map<
            std::slice::Iter<'a, (Name, KeraRef)>,
            fn(&'a (Name, KeraRef)) -> &'a KeraRef,
        >,
    ),
}

/// The direct children of a node, in source order ([`Kera::children`]):
/// an iterator over the node's own storage, allocating nothing, that a
/// walk extends its stack with, zips against, counts or takes from the
/// back. The lowering walks a term once per pass it makes over it, node
/// by node, and a buffer per node was a tenth of its time.
#[must_use]
#[derive(Clone)]
pub struct Children<'a> {
    items: ChildrenIn<'a>,
    /// For the fixed sizes, the items not yet yielded are `[head, tail)`.
    head: usize,
    tail: usize,
}

impl Children<'_> {
    /// The next of a fixed-size list, from the front.
    fn fixed_front<'a, const N: usize>(
        a: &[&'a KeraRef; N],
        head: &mut usize,
        tail: usize,
    ) -> Option<&'a KeraRef> {
        if *head == tail {
            return None;
        }
        let i = *head;
        *head += 1;
        Some(a[i])
    }

    /// The next of a fixed-size list, from the back.
    fn fixed_back<'a, const N: usize>(
        a: &[&'a KeraRef; N],
        head: usize,
        tail: &mut usize,
    ) -> Option<&'a KeraRef> {
        if head == *tail {
            return None;
        }
        *tail -= 1;
        Some(a[*tail])
    }
}

impl<'a> Iterator for Children<'a> {
    type Item = &'a KeraRef;

    fn next(&mut self) -> Option<Self::Item> {
        match &mut self.items {
            ChildrenIn::Done => None,
            ChildrenIn::One(a) => Self::fixed_front(a, &mut self.head, self.tail),
            ChildrenIn::Two(a) => Self::fixed_front(a, &mut self.head, self.tail),
            ChildrenIn::Three(a) => Self::fixed_front(a, &mut self.head, self.tail),
            ChildrenIn::List(it) => it.next(),
            ChildrenIn::Fields(it) => it.next(),
        }
    }

    fn size_hint(&self) -> (usize, Option<usize>) {
        (self.len(), Some(self.len()))
    }
}

impl ExactSizeIterator for Children<'_> {
    fn len(&self) -> usize {
        match &self.items {
            ChildrenIn::Done => 0,
            ChildrenIn::One(_) | ChildrenIn::Two(_) | ChildrenIn::Three(_) => self.tail - self.head,
            ChildrenIn::List(it) => it.len(),
            ChildrenIn::Fields(it) => it.len(),
        }
    }
}

impl DoubleEndedIterator for Children<'_> {
    fn next_back(&mut self) -> Option<Self::Item> {
        match &mut self.items {
            ChildrenIn::Done => None,
            ChildrenIn::One(a) => Self::fixed_back(a, self.head, &mut self.tail),
            ChildrenIn::Two(a) => Self::fixed_back(a, self.head, &mut self.tail),
            ChildrenIn::Three(a) => Self::fixed_back(a, self.head, &mut self.tail),
            ChildrenIn::List(it) => it.next_back(),
            ChildrenIn::Fields(it) => it.next_back(),
        }
    }
}

/// A term's nodes are most of what a large specification holds while it is
/// prepared, and a node with its two counts is six words: what is bigger
/// than most is kept beside it, in a box. A field that grows the node grows
/// every one of them.
const _: () = assert!(size_of::<Kera>() == 32);
/// Two of these in most nodes.
const _: () = assert!(size_of::<Name>() == 8);

impl Kera {
    /// Wrap in an [`Arc`].
    #[must_use]
    pub fn rc(self) -> KeraRef {
        Arc::new(self)
    }

    /// `TRUE`.
    #[must_use]
    pub fn t() -> KeraRef {
        Kera::Bool(true).rc()
    }

    /// `FALSE`.
    #[must_use]
    pub fn f() -> KeraRef {
        Kera::Bool(false).rc()
    }

    /// The direct children of this node, in source order, without a
    /// buffer ([`Children`]).
    ///
    /// Exhaustive by construction: adding a variant without extending this
    /// stops compilation, which is the point of a closed kernel.
    pub fn children<'a>(&'a self) -> Children<'a> {
        use ChildrenIn::*;
        let (items, tail) = match self {
            Self::Var(_) | Self::Int(_) | Self::Str(_) | Self::Bool(_) | Self::Value(_) => {
                (Done, 0)
            }
            Self::Memo { body: a, .. }
            | Self::Prime(a)
            | Self::Not(a)
            | Self::Powerset(a)
            | Self::BigUnion(a)
            | Self::Domain(a)
            | Self::Neg(a)
            | Self::Enabled(a) => (One([a]), 1),
            Self::Let { value, body, .. } => (Two([value, body]), 2),
            Self::ChooseUnbounded { body, .. } => (One([body]), 1),
            Self::And(xs)
            | Self::Or(xs)
            | Self::SetEnum(xs)
            | Self::Tuple(xs)
            | Self::Times(xs) => (List(xs.iter()), 0),
            Self::Ite(a, b, c) => (Three([a, b, c]), 3),
            Self::Forall { set, body, .. }
            | Self::Exists { set, body, .. }
            | Self::Choose { set, body, .. }
            | Self::FunDef { set, body, .. } => (Two([set, body]), 2),
            Self::RecFun(f) => (Two([&f.set, &f.body]), 2),
            Self::Filter { set, pred, .. } => (Two([set, pred]), 2),
            Self::Map { set, expr, .. } => (Two([set, expr]), 2),
            Self::Eq(a, b)
            | Self::In(a, b)
            | Self::SetBin(_, a, b)
            | Self::Range(a, b)
            | Self::FunApp(a, b)
            | Self::Arith(_, a, b)
            | Self::Cmp(_, a, b) => (Two([a, b]), 2),
            Self::Except { fun, index, value } => (Three([fun, index, value]), 3),
            Self::FunSet { set, cod } => (Two([set, cod]), 2),
            Self::Record(fs) | Self::RecordSet(fs) => (
                Fields(
                    fs.iter()
                        .map(field_value as fn(&'a (Name, KeraRef)) -> &'a KeraRef),
                ),
                0,
            ),
            Self::Variant { value, .. } | Self::VariantTag(value) => (One([value]), 1),
            Self::VariantGet { value, or_else, .. } => match or_else {
                Some(e) => (Two([value, e]), 2),
                None => (One([value]), 1),
            },
            Self::VariantFilter { set, .. } => (One([set]), 1),
            Self::Fold(f) => (Three([&f.base, &f.collection, &f.body]), 3),
            Self::Opaque(_, args) | Self::RecCall { args, .. } => (List(args.iter()), 0),
        };
        Children {
            items,
            head: 0,
            tail,
        }
    }

    /// The names this node introduces, if it is a binder.
    ///
    /// A slice rather than a single name because [`Kera::Fold`] binds two: the
    /// accumulator and the element. Returning only one of them would leave the
    /// other to be discovered as a free name, which happens to work where the
    /// environment creates names on first sight and is exactly the kind of
    /// accident that stops working later.
    #[must_use]
    pub fn binders(&self) -> Vec<&Name> {
        match self {
            Self::Forall { var, .. }
            | Self::Exists { var, .. }
            | Self::Choose { var, .. }
            | Self::ChooseUnbounded { var, .. }
            | Self::Filter { var, .. }
            | Self::Map { var, .. }
            | Self::FunDef { var, .. } => vec![var],
            // `name` is *not* a binder in the substitution sense: it stands
            // for the whole function and is tied by the consumer, not
            // instantiated per element. It is listed so that typing gives it a
            // variable before the body is walked.
            Self::RecFun(f) => vec![&f.name, &f.var],
            Self::Let { var, .. } => vec![var],
            Self::Fold(f) => vec![&f.acc, &f.elem],
            _ => Vec::new(),
        }
    }

    /// Number of **distinct** nodes in the term.
    ///
    /// This is the size that matters for a shared term. Lowering inlines a
    /// definition's body at every use and shares the result, so a term whose
    /// tree has 2^n nodes may have only n distinct ones – and a naive walk
    /// that does not deduplicate takes exponential time on exactly the inputs
    /// where sharing is doing the most good. Counting by pointer identity is
    /// what makes this linear.
    ///
    /// Walked with an explicit stack: a lowered term is user-controlled.
    #[must_use]
    pub fn dag_size(&self) -> usize {
        let mut seen: crate::eval::Set<*const Kera> = crate::eval::Set::default();
        let mut n = 1usize; // the root, which has no `Arc` to identify it by
        let mut stack: Vec<&KeraRef> = self.children().collect();
        while let Some(e) = stack.pop() {
            if !seen.insert(Arc::as_ptr(e)) {
                continue;
            }
            n += 1;
            stack.extend(e.children());
        }
        n
    }

    /// Number of nodes counting every occurrence separately.
    ///
    /// **This is exponential** on a shared term and is provided only for
    /// comparing against a tree-shaped reference; use [`Kera::dag_size`] for
    /// anything that runs over real input. Bounded by `limit`, returning
    /// `None` when the count exceeds it, so a caller cannot accidentally hang.
    #[must_use]
    pub fn tree_size(&self, limit: usize) -> Option<usize> {
        let mut n = 0usize;
        let mut stack: Vec<&Kera> = vec![self];
        while let Some(e) = stack.pop() {
            n += 1;
            if n > limit {
                return None;
            }
            for c in e.children() {
                stack.push(c.as_ref());
            }
        }
        Some(n)
    }
}

/// The temporal **structure** of a temporal-level formula, with its
/// state-level leaves already lowered to the kernel (issue #29).
///
/// The kernel deliberately has no temporal operators – they describe
/// behaviours, not states – so a liveness property never *is* a kernel
/// term. This tree is what the lowerer hands back instead: the propositional
/// skeleton over `[]`/`<>`, with every leaf an ordinary state predicate that
/// the ordinary lowering (inlining, instance substitution, typing) produced.
/// The checker builds the lasso-and-tableau encoding from it.
#[derive(Debug, Clone, PartialEq)]
pub enum Temporal {
    /// A state predicate (no primes, no temporal operators), lowered.
    Node(KeraRef),
    /// `[]P`.
    Always(Box<Temporal>),
    /// `<>P`.
    Eventually(Box<Temporal>),
    /// `~P`.
    Not(Box<Temporal>),
    /// `P /\ Q`.
    And(Box<Temporal>, Box<Temporal>),
    /// `P \/ Q`.
    Or(Box<Temporal>, Box<Temporal>),
    /// `P => Q`.
    Implies(Box<Temporal>, Box<Temporal>),
    /// `P <=> Q`.
    Equiv(Box<Temporal>, Box<Temporal>),
    /// `IF P THEN Q ELSE R`.
    Ite(Box<Temporal>, Box<Temporal>, Box<Temporal>),
}

/// The ground range of a two-sided bounded-integer filter `{v \in Int : P}`
/// (`nat` for a filter over `Nat`, whose lower bound is 0): `Some((lo, hi))` when `P` is a
/// conjunction containing `v >= a` (or `v > a`, `a = v`) and `v <= b` (or
/// `v < b`) with `a`, `b` ground integer literals, else `None`.
///
/// Only the **members** come from here; the filter's own predicate stays in
/// force per candidate, which is what makes a syntactic read safe.
pub fn bounded_int_range(var: &Name, pred: &KeraRef, nat: bool) -> Option<(i128, i128)> {
    // Over `Nat` the lower bound is 0 even when the predicate gives none.
    let infinite = nat.then(|| i128::from(0));
    let is_var = |t: &KeraRef| matches!(t.as_ref(), Kera::Var(n) if n == var);
    let ground = |t: &KeraRef| -> Option<i128> {
        if let Kera::Int(d) = t.as_ref() {
            return d.parse::<i128>().ok();
        }
        None
    };
    // Collect bounds over the conjunction, explicitly stacked.
    let mut lo: Option<i128> = infinite;
    let mut hi: Option<i128> = None;
    let mut work = vec![pred];
    while let Some(t) = work.pop() {
        match t.as_ref() {
            Kera::And(xs) => work.extend(xs.iter()),
            Kera::Cmp(op, a, b) => {
                use crate::kera::CmpOp;
                // Normalise to `v OP c` or `c OP v`.
                let (v_first, op, c) = match (is_var(a), is_var(b)) {
                    (true, false) => (true, *op, ground(b)?),
                    (false, true) => (false, *op, ground(a)?),
                    _ => continue,
                };
                let (tighten_lo, bound) = match (v_first, op) {
                    (true, CmpOp::Ge) => (true, c),
                    (true, CmpOp::Gt) => (true, c.checked_add(1)?),
                    (true, CmpOp::Le) => (false, c),
                    (true, CmpOp::Lt) => (false, c.checked_sub(1)?),
                    (false, CmpOp::Le) => (true, c),
                    (false, CmpOp::Lt) => (true, c.checked_add(1)?),
                    (false, CmpOp::Ge) => (false, c),
                    (false, CmpOp::Gt) => (false, c.checked_sub(1)?),
                };
                if tighten_lo {
                    lo = Some(lo.map_or(bound, |l| l.max(bound)));
                } else {
                    hi = Some(hi.map_or(bound, |h| h.min(bound)));
                }
            }
            _ => {}
        }
    }
    let hi = hi?;
    if let Some(lo) = lo
        && lo <= hi
    {
        return Some((lo, hi));
    }
    None
}

#[cfg(test)]
mod children_tests {
    use super::{Kera, KeraRef, Name};
    use std::sync::Arc;

    fn str(s: &str) -> KeraRef {
        Kera::Str(Name::from(s)).rc()
    }

    fn names<'a>(cs: impl Iterator<Item = &'a KeraRef>) -> Vec<String> {
        cs.map(|c| match c.as_ref() {
            Kera::Str(n) => n.as_str().to_string(),
            other => panic!("not a string: {other:?}"),
        })
        .collect()
    }

    /// Forward in source order, backward in reverse, counted, without a
    /// buffer: a leaf, one child, two, three, a list, a record's values.
    #[test]
    fn children_yield_the_node_s_own_storage_in_order() {
        let a = str("a");
        let b = str("b");
        let c = str("c");
        let leaf = Kera::Int("1".to_string()).rc();
        let one = Kera::Not(Arc::clone(&a)).rc();
        let two = Kera::Eq(Arc::clone(&a), Arc::clone(&b)).rc();
        let three = Kera::Ite(Arc::clone(&a), Arc::clone(&b), Arc::clone(&c)).rc();
        let list = Kera::And(vec![Arc::clone(&a), Arc::clone(&b), Arc::clone(&c)]).rc();
        let record = Kera::Record(vec![
            (Name::from("x"), Arc::clone(&a)),
            (Name::from("y"), Arc::clone(&b)),
        ])
        .rc();
        let let_ = Kera::Let {
            var: Name::from("v"),
            value: Arc::clone(&a),
            body: Arc::clone(&b),
        }
        .rc();
        for (node, want) in [
            (&leaf, vec![]),
            (&one, vec!["a"]),
            (&two, vec!["a", "b"]),
            (&three, vec!["a", "b", "c"]),
            (&list, vec!["a", "b", "c"]),
            (&record, vec!["a", "b"]),
            (&let_, vec!["a", "b"]),
        ] {
            let want: Vec<&str> = want;
            assert_eq!(node.children().len(), want.len(), "{node:?}");
            assert_eq!(names(node.children()), want, "{node:?}");
            let mut rev: Vec<&str> = want.clone();
            rev.reverse();
            assert_eq!(names(node.children().rev()), rev, "{node:?}");
            let mut front_back = Vec::new();
            let mut it = node.children();
            while let Some(x) = it.next() {
                front_back.push(x);
                if let Some(y) = it.next_back() {
                    front_back.push(y);
                }
            }
            assert_eq!(front_back.len(), want.len(), "{node:?}");
            assert_eq!(
                node.children().count(),
                want.len(),
                "counted once, {node:?}"
            );
        }
    }
}
