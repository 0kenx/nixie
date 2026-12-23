//! What an evaluation read, and the checks that hold by it.
//!
//! An invariant is asked of every state, and reads a few cells of each: the
//! mode of one thread, whether one message is in flight. Two states that
//! agree on **what the evaluation read** get the same verdict, whatever else
//! they differ in. The variables a predicate *names* are a poor stand-in for
//! that: an invariant names most of them, and `[][A]_vars` names all.
//!
//! So the evaluator is asked to record its reads (`Recorder`), and a check
//! that held is kept by them ([`Checks`]): a satisfiability solver's
//! explanation of a propagation, taken from the run that made it rather than
//! from an analysis that could be wrong about it.
//!
//! # The tree
//!
//! An evaluation is deterministic: what it reads next is a function of what
//! it has read. The evaluations of one check are therefore the paths of a
//! decision tree – a read, a branch per answer, the next read – and a state
//! is looked up by walking it, reading of the state only what the
//! evaluation it stands for would have read.
//!
//! A path is sound by itself: it says that every state with these answers to
//! these reads satisfies the check. That the reads come in one order is what
//! makes the tree small, not what makes it right; an evaluation that read in
//! another order (its memoised parts replay their reads, `Log`) is laid
//! along the tests already there, and what is left of it goes below.
//!
//! # Threads
//!
//! The threads of a search share one tree per check. It only grows, each
//! link of it set once, so a walk takes no lock and writes nothing another
//! thread reads. A link is the number of a branch on a `Shelf`, and an answer
//! the number of a value ([`Distinct`]): a search keeps millions of paths, and
//! most differ from another in one answer.

use crate::eval::{BuildHasher, Env, Map};
use crate::kera::Name;
use crate::value::Value;
use std::hash::{BuildHasher as _, Hash, Hasher};
use std::sync::atomic::{AtomicU32, AtomicU64, AtomicUsize, Ordering};
use std::sync::{Arc, Mutex, OnceLock};

/// The most reads a kept check has: one that read more is evaluated again.
const MAX_READS: usize = 256;

/// The most reads recorded of one evaluation, repeats in its memoised parts
/// included, before the recording is given up.
const MAX_TRACE: usize = 16 * MAX_READS;

/// The distinct reads a recorder remembers between evaluations.
const MAX_KNOWN: usize = 1 << 13;

/// The most branches of one test walked to find an answer: past it, answers
/// are not kept. A branch is found by the bits of a hash, so only a hash
/// that many answers share comes near.
const MAX_WALK: usize = 48;

/// What of a value was read.
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
enum Part {
    /// The value.
    Whole,
    /// Whether it, a set, has this member.
    Has(Value),
    /// The domain of it, a function.
    Domain,
    /// Whether the step leaves it, a variable, as it was: `x' = x`.
    Same,
}

/// One read of a state: a variable, the indices applied to it, and what of
/// the value there was used.
#[derive(Debug)]
pub struct Read {
    hash: u64,
    /// No other read's, for a thread to find its answer by ([`Hashes`]).
    id: u64,
    var: Name,
    /// Whether it is of the step's second state.
    primed: bool,
    path: Box<[Value]>,
    part: Part,
}

impl PartialEq for Read {
    fn eq(&self, o: &Self) -> bool {
        self.hash == o.hash && self.is(&o.var, o.primed, &o.path, &o.part)
    }
}

/// The next read's number, from 1.
fn next_id() -> u64 {
    static NEXT: AtomicU64 = AtomicU64::new(1);
    NEXT.fetch_add(1, Ordering::Relaxed)
}

/// What a state answers a read with.
enum Answer<'a> {
    Value(&'a Value),
    /// The function whose domain was read.
    Domain(&'a Value),
    Bool(bool),
}

/// What a thread knows of the state it asks: the answer to each read, taken
/// once, as a satisfiability solver tests a literal by its assignment and not
/// by what was assigned. A state is asked the same reads for many terms, and
/// a read may go through several records and functions.
///
/// The reads of a step's second state are the step's, the others the
/// state's: whoever goes on to another says so ([`Self::new_state`],
/// [`Self::new_step`]).
///
/// An answer is known by the hash of its value and its number among the
/// [`Distinct`]. Those are kept by the value's address too, which is no
/// other's while the value is held: a value may be a table of hundreds, and
/// most of a state's are those of the state before.
pub struct Hashes {
    slots: Box<[Slot]>,
    answers: Box<[Answered]>,
    /// The state and the step asked, counted together.
    state: u32,
    step: u32,
}

/// A read's answer.
#[derive(Default, Clone, Copy)]
struct Answered {
    read: u64,
    /// The state or the step whose it is; 0 for none.
    of: u32,
    hash: u32,
    /// 0 where it is not known.
    number: u32,
}

/// The answers of [`Hashes`], each at its read's number: two reads that share
/// a place are answered by turns.
const ANSWERS: usize = 1 << 13;

#[derive(Default, Clone)]
struct Slot {
    /// The address, and whether of the domain alone.
    at: usize,
    /// The value, held for its address to stay its own.
    _held: Option<Value>,
    hash: u32,
    number: u32,
}

/// The slots of [`Hashes`].
const SLOTS: usize = 1 << 9;

impl Default for Hashes {
    fn default() -> Self {
        Self {
            slots: vec![Slot::default(); SLOTS].into(),
            answers: vec![Answered::default(); ANSWERS].into(),
            state: 1,
            step: 1,
        }
    }
}

impl std::fmt::Debug for Hashes {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "Hashes({} slots)", self.slots.len())
    }
}

/// A read whose answer is being looked for: the answer's hash, its number if
/// that is known, and where to write the number down.
struct Asked<'a> {
    read: &'a Read,
    env: &'a Env,
    next: Option<&'a Env>,
    hash: u32,
    number: u32,
    slot: Option<usize>,
}

impl<'a> Asked<'a> {
    fn answer(&self) -> Option<Answer<'a>> {
        self.read.answer(self.env, self.next)
    }
}

impl Hashes {
    /// Another state is asked from here on, and with it another step.
    pub fn new_state(&mut self) {
        self.new_step();
        self.state = self.step;
    }

    /// Another step of the state is asked from here on.
    pub fn new_step(&mut self) {
        self.step = self.step.wrapping_add(1);
        if self.step == 0 {
            // Come round: nothing is known of any.
            self.answers.fill(Answered::default());
            (self.state, self.step) = (1, 1);
        }
    }

    /// `read`, asked of the state or of the step; `None` where there is
    /// nothing at its path.
    #[allow(clippy::cast_possible_truncation)]
    fn ask<'a>(
        &mut self,
        read: &'a Read,
        env: &'a Env,
        next: Option<&'a Env>,
    ) -> Option<Asked<'a>> {
        let of = if read.primed || read.part == Part::Same {
            self.step
        } else {
            self.state
        };
        let at = read.id as usize % ANSWERS;
        let known = self.answers[at];
        let (hash, number, slot) = if (known.read, known.of) == (read.id, of) {
            (known.hash, known.number, None)
        } else {
            let (hash, number, slot) = self.value(&read.answer(env, next)?);
            self.answers[at] = Answered {
                read: read.id,
                of,
                hash,
                number,
            };
            (hash, number, slot)
        };
        Some(Asked {
            read,
            env,
            next,
            hash,
            number,
            slot,
        })
    }

    /// The hash of `answer`, its number if that is known, and the slot of its
    /// value, held from now on.
    #[allow(clippy::cast_possible_truncation)]
    fn value(&mut self, answer: &Answer<'_>) -> (u32, u32, Option<usize>) {
        // The domain of a function is told from the function by a bit that
        // an address leaves free.
        let of = match answer {
            Answer::Value(v) => Some((*v, 0)),
            Answer::Domain(v) => Some((*v, 1)),
            Answer::Bool(_) => None,
        };
        let at = of.and_then(|(v, domain)| match crate::memo::Ident::of(v) {
            Some(crate::memo::Ident::At(at)) => Some((v, at | domain)),
            _ => None,
        });
        let Some((v, at)) = at else {
            return (answer.hash(), 0, None);
        };
        let i = (BuildHasher::default().hash_one(at) >> 32) as usize % SLOTS;
        if self.slots[i].at != at {
            self.slots[i] = Slot {
                at,
                _held: Some(v.clone()),
                hash: answer.hash(),
                number: 0,
            };
        }
        (self.slots[i].hash, self.slots[i].number, Some(i))
    }

    /// The answer asked is the value of this number.
    #[allow(clippy::cast_possible_truncation)]
    fn learn(&mut self, asked: &mut Asked<'_>, number: u32) {
        asked.number = number;
        if let Some(i) = asked.slot {
            self.slots[i].number = number;
        }
        // Asked just now, so the place is its own.
        self.answers[asked.read.id as usize % ANSWERS].number = number;
    }
}

/// Things numbered from 1 as they were put in, each set once and read without
/// a lock.
struct Shelf<T> {
    chunks: Box<[OnceLock<Box<[OnceLock<T>]>>]>,
    len: AtomicU32,
}

const CHUNK: usize = 1 << 12;
const CHUNKS: usize = 1 << 13;

impl<T> Default for Shelf<T> {
    fn default() -> Self {
        Self {
            chunks: (0..CHUNKS).map(|_| OnceLock::new()).collect(),
            len: AtomicU32::new(0),
        }
    }
}

impl<T> Shelf<T> {
    /// The number of `x`, put in; `None` where there is no room.
    fn put(&self, x: T) -> Option<u32> {
        // It stops well short of coming round.
        if self.len.load(Ordering::Relaxed) as usize >= CHUNK * (CHUNKS - 1) {
            return None;
        }
        let i = self.len.fetch_add(1, Ordering::Relaxed);
        let chunk = self
            .chunks
            .get(i as usize / CHUNK)?
            .get_or_init(|| (0..CHUNK).map(|_| OnceLock::new()).collect());
        chunk[i as usize % CHUNK].set(x).ok()?;
        Some(i + 1)
    }

    fn get(&self, number: u32) -> Option<&T> {
        let i = number.checked_sub(1)? as usize;
        self.chunks.get(i / CHUNK)?.get()?[i % CHUNK].get()
    }
}

/// The values kept, one of each: what a thousand paths answer alike they
/// answer with one value. A path's own copy would be held for nothing, and
/// the states of a search are made anew each time, copies and all.
///
/// The bytes of all a search keeps by reads are counted here, and bounded:
/// past the bound what is kept is read and no longer grows.
pub struct Distinct {
    values: Shelf<Value>,
    /// Their hashes and numbers.
    shards: [Mutex<hashbrown::HashTable<(u32, u32)>>; 16],
    bytes: AtomicUsize,
    most: usize,
}

impl std::fmt::Debug for Distinct {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "Distinct({} bytes)", self.memory())
    }
}

impl Distinct {
    /// Room for `most` bytes.
    #[must_use]
    pub fn new(most: usize) -> Self {
        Self {
            values: Shelf::default(),
            shards: Default::default(),
            bytes: AtomicUsize::new(0),
            most,
        }
    }

    /// The bytes held by the values and by the trees that answer with them.
    #[must_use]
    pub fn memory(&self) -> usize {
        self.bytes.load(Ordering::Relaxed)
    }

    /// Whether there is no room left.
    #[must_use]
    pub fn full(&self) -> bool {
        self.memory() >= self.most
    }

    /// Count `bytes` more as held.
    pub fn add(&self, bytes: usize) {
        self.bytes.fetch_add(bytes, Ordering::Relaxed);
    }

    /// The number of the value that `is` the one of this hash; `make`'s if
    /// none is.
    fn one(
        &self,
        hash: u32,
        is: impl Fn(&Value) -> bool,
        make: impl FnOnce() -> Value,
    ) -> Option<u32> {
        let mut shard = self.shards[hash as usize % self.shards.len()]
            .lock()
            .unwrap_or_else(|e| e.into_inner());
        let found = shard.find(u64::from(hash), |(h, i)| {
            *h == hash && self.values.get(*i).is_some_and(&is)
        });
        if let Some((_, i)) = found {
            return Some(*i);
        }
        let v = make();
        let own = match &v {
            Value::Set(m) => m.len() * size_of::<Value>(),
            Value::Tuple(xs) => xs.len() * size_of::<Value>(),
            Value::Record(fs) => fs.len() * size_of::<(Name, Value)>(),
            Value::Fun(m) => m.len() * size_of::<(Value, Value)>(),
            _ => 0,
        };
        let i = self.values.put(v)?;
        self.add(own + size_of::<OnceLock<Value>>() + size_of::<(u32, u32)>());
        shard.insert_unique(u64::from(hash), (hash, i), |(h, _)| u64::from(*h));
        Some(i)
    }

    /// The number `v` is kept by, from now on if it was not. A record is not
    /// taken for the function it equals, which is written otherwise.
    #[must_use]
    pub fn number(&self, v: &Value) -> Option<u32> {
        let kind = std::mem::discriminant(v);
        self.one(
            Answer::Value(v).hash(),
            |w| std::mem::discriminant(w) == kind && w == v,
            || v.clone(),
        )
    }

    /// The value of this number.
    #[must_use]
    pub fn value(&self, number: u32) -> Option<&Value> {
        self.values.get(number)
    }

    /// The number `asked` is kept by, from now on if it was not.
    fn kept(&self, asked: &mut Asked<'_>, hashes: &mut Hashes) -> Option<u32> {
        if asked.number == 0 {
            let answer = asked.answer()?;
            let i = self.one(asked.hash, |w| answer.is(w), || answer.kept())?;
            hashes.learn(asked, i);
        }
        Some(asked.number)
    }
}

impl Answer<'_> {
    #[allow(clippy::cast_possible_truncation)]
    fn hash(&self) -> u32 {
        let mut h = BuildHasher::default().build_hasher();
        match self {
            Self::Value(v) => v.hash(&mut h),
            Self::Bool(b) => b.hash(&mut h),
            Self::Domain(Value::Fun(m)) => m.keys().for_each(|k| k.hash(&mut h)),
            Self::Domain(Value::Tuple(xs)) => xs.len().hash(&mut h),
            Self::Domain(Value::Record(fs)) => fs.keys().for_each(|k| k.hash(&mut h)),
            Self::Domain(v) => v.hash(&mut h),
        }
        let h = h.finish();
        (h ^ (h >> 32)) as u32
    }

    /// Whether `kept`, an answer to the same read, is this one.
    fn is(&self, kept: &Value) -> bool {
        match (self, kept) {
            (Self::Value(v), w) => *v == w,
            (Self::Bool(b), Value::Bool(c)) => b == c,
            (Self::Domain(Value::Fun(a)), Value::Fun(b)) => {
                Arc::ptr_eq(a, b) || a.keys().eq(b.keys())
            }
            (Self::Domain(Value::Tuple(a)), Value::Tuple(b)) => a.len() == b.len(),
            (Self::Domain(Value::Record(a)), Value::Record(b)) => {
                Arc::ptr_eq(a, b) || a.keys().eq(b.keys())
            }
            _ => false,
        }
    }

    /// The answer as a value to compare another with.
    fn kept(&self) -> Value {
        match self {
            Self::Bool(b) => Value::Bool(*b),
            Self::Value(v) | Self::Domain(v) => Value::clone(v),
        }
    }
}

impl Read {
    fn hash_of(var: &Name, primed: bool, path: &[Value], part: &Part) -> u64 {
        let mut h = BuildHasher::default().build_hasher();
        (var.index(), primed).hash(&mut h);
        path.hash(&mut h);
        part.hash(&mut h);
        h.finish()
    }

    fn is(&self, var: &Name, primed: bool, path: &[Value], part: &Part) -> bool {
        self.var == *var && self.primed == primed && *self.path == *path && self.part == *part
    }

    /// The answer of a state, or of a step to `next`: `None` where there is
    /// nothing at the path.
    fn answer<'a>(&self, env: &'a Env, next: Option<&'a Env>) -> Option<Answer<'a>> {
        if self.part == Part::Same {
            return Some(Answer::Bool(next?.get(&self.var)? == env.get(&self.var)?));
        }
        let mut at = if self.primed { next? } else { env }.get(&self.var)?;
        for a in &self.path {
            at = crate::eval::apply_ref(at, a).ok()?;
        }
        Some(match &self.part {
            Part::Whole | Part::Same => Answer::Value(at),
            Part::Domain => Answer::Domain(at),
            Part::Has(x) => match at {
                Value::Set(m) => Answer::Bool(m.contains(x)),
                _ => return None,
            },
        })
    }
}

/// What a memoised evaluation read, kept beside its value: an evaluation
/// that finds the value has read all of it.
#[derive(Debug, Clone, Default)]
pub(crate) enum Log {
    /// Not recorded.
    #[default]
    Unknown,
    /// More than a check is kept by.
    TooMany,
    Reads(Arc<[Arc<Read>]>),
}

/// A read a recorder has met.
#[derive(Debug)]
struct Known {
    read: Arc<Read>,
    /// Where in the trace it was last put.
    last: usize,
    /// The last listing it was in.
    listed: u64,
}

/// The reads of the state variables an evaluation makes, in order.
#[derive(Debug, Default)]
pub(crate) struct Recorder {
    on: bool,
    /// The evaluation read more than is recorded.
    over: bool,
    /// The reads, by their numbers in `known`; one may be named again inside
    /// a memoised part, whose log is what it alone read.
    trace: Vec<u32>,
    /// Where the innermost memoised part began.
    mark: usize,
    known: Vec<Known>,
    /// Which listing of distinct reads is under way ([`Known::listed`]).
    listing: u64,
    by_hash: hashbrown::HashTable<u32>,
    /// Whether the reads are of an action's walk, which makes the step's
    /// second state from the first: what it reads of the second it has read
    /// of the first already, but for the variables in `same`.
    walk: bool,
    /// The variables the walk has left as they were, where it stands.
    same: Vec<Name>,
}

impl Recorder {
    /// Whether reads are being recorded: a memoised value whose reads are
    /// not known is then evaluated again.
    pub(crate) fn on(&self) -> bool {
        self.on && !self.over
    }

    fn start(&mut self) {
        self.on = true;
        self.walk = false;
        self.same.clear();
        self.over = false;
        self.trace.clear();
        self.mark = 0;
        if self.known.len() > MAX_KNOWN {
            self.known.clear();
            self.by_hash.clear();
        }
    }

    /// Stop, and take the distinct reads: `None` where there were too many.
    fn finish(&mut self) -> Option<Vec<Arc<Read>>> {
        self.on = false;
        if self.over {
            return None;
        }
        self.distinct(0)
    }

    /// The reads from `from` on, each once: `None` where they are too many.
    fn distinct(&mut self, from: usize) -> Option<Vec<Arc<Read>>> {
        self.listing += 1;
        let mut out = Vec::new();
        for &i in &self.trace[from..] {
            let known = &mut self.known[i as usize];
            if std::mem::replace(&mut known.listed, self.listing) != self.listing {
                if out.len() == MAX_READS {
                    return None;
                }
                out.push(Arc::clone(&known.read));
            }
        }
        Some(out)
    }

    fn put(&mut self, i: u32) {
        let last = &mut self.known[i as usize].last;
        if *last >= self.mark && self.trace.get(*last) == Some(&i) {
            return;
        }
        if self.trace.len() == MAX_TRACE {
            self.over = true;
            return;
        }
        *last = self.trace.len();
        self.trace.push(i);
    }

    /// The number of the read `is` finds, or of the one `make` makes.
    #[allow(clippy::cast_possible_truncation)]
    fn number(
        &mut self,
        hash: u64,
        is: impl Fn(&Arc<Read>) -> bool,
        make: impl FnOnce() -> Arc<Read>,
    ) -> u32 {
        let known = &self.known;
        if let Some(&i) = self.by_hash.find(hash, |&i| {
            let r = &known[i as usize].read;
            r.hash == hash && is(r)
        }) {
            return i;
        }
        // One evaluation adds at most `MAX_TRACE` to `MAX_KNOWN`.
        let i = self.known.len() as u32;
        self.known.push(Known {
            read: make(),
            last: usize::MAX,
            listed: 0,
        });
        let known = &self.known;
        self.by_hash
            .insert_unique(hash, i, |&j| known[j as usize].read.hash);
        i
    }

    fn note(&mut self, var: &Name, primed: bool, path: &[Value], part: Part) {
        if !self.on() {
            return;
        }
        let (primed, part) = if self.walk && primed {
            match (self.same.contains(var), part) {
                // It is the variable as it was, read here for the first time.
                (true, Part::Same) => return,
                (true, part) => (false, part),
                (false, Part::Same) => (false, Part::Whole),
                (false, _) => return,
            }
        } else {
            (primed, part)
        };
        let hash = Read::hash_of(var, primed, path, &part);
        let i = self.number(
            hash,
            |r| r.is(var, primed, path, &part),
            || {
                Arc::new(Read {
                    hash,
                    id: next_id(),
                    var: var.clone(),
                    primed,
                    path: path.into(),
                    part: part.clone(),
                })
            },
        );
        self.put(i);
    }

    pub(crate) fn whole(&mut self, var: &Name, primed: bool, path: &[Value]) {
        self.note(var, primed, path, Part::Whole);
    }

    /// The set at `path` was asked for `member`.
    pub(crate) fn has(&mut self, var: &Name, primed: bool, path: &[Value], member: &Value) {
        self.note(var, primed, path, Part::Has(member.clone()));
    }

    pub(crate) fn domain(&mut self, var: &Name, primed: bool) {
        self.note(var, primed, &[], Part::Domain);
    }

    pub(crate) fn same(&mut self, var: &Name) {
        self.note(var, true, &[], Part::Same);
    }

    /// A memoised part begins: what [`Self::leave`] is to be handed.
    pub(crate) fn enter(&mut self) -> usize {
        std::mem::replace(&mut self.mark, self.trace.len())
    }

    /// The memoised part ends: what it read.
    pub(crate) fn leave(&mut self, outer: usize) -> Log {
        let from = std::mem::replace(&mut self.mark, outer);
        if !self.on {
            return Log::Unknown;
        }
        if self.over {
            // Whether it was this part that read so much, or what came
            // before it.
            return if self.trace.len() - from > MAX_TRACE / 2 {
                Log::TooMany
            } else {
                Log::Unknown
            };
        }
        self.distinct(from)
            .map_or(Log::TooMany, |r| Log::Reads(r.into()))
    }

    /// A memoised value was found, whose evaluation read `log`.
    pub(crate) fn replay(&mut self, log: &Log) {
        if !self.on() {
            return;
        }
        let Log::Reads(reads) = log else {
            self.over = true;
            return;
        };
        self.again(reads);
    }

    fn again(&mut self, reads: &[Arc<Read>]) {
        for r in reads {
            let i = self.number(r.hash, |k| Arc::ptr_eq(k, r) || k == r, || Arc::clone(r));
            self.put(i);
        }
    }
}

/// One read of an evaluation, and the number of its answer there.
///
/// An evaluation differs from those before it in one answer, and from there
/// on is mostly by itself: what follows is one array ([`Path`]), not a node
/// and a pointer per read.
struct Test {
    read: Arc<Read>,
    hash: u32,
    answer: u32,
    /// The answers of other evaluations: the number of a [`Branch`], or 0.
    others: AtomicU32,
}

/// The reads left of an evaluation, in order, and what it came to.
struct Path<T> {
    tests: Box<[Test]>,
    end: T,
}

/// Another answer to a test, and what was read then.
struct Branch<T> {
    hash: u32,
    answer: u32,
    /// The test's other answers, by the next bit of their hashes.
    others: [AtomicU32; 2],
    then: Path<T>,
}

/// The evaluations of one term, by what they read, each with what it came to:
/// for a check, that it held. Its branches are among those of its [`Trees`].
pub struct Tree<T>(OnceLock<Path<T>>);

impl<T> Default for Tree<T> {
    fn default() -> Self {
        Self(OnceLock::new())
    }
}

/// What trees are made of: the branches of all, and the values that answer.
pub struct Trees<T> {
    branches: Shelf<Branch<T>>,
    values: Arc<Distinct>,
}

/// Where a walk of a test's answers ended.
enum Found<'t, T> {
    /// The path's own answer: the next test is the path's next.
    Along,
    /// Another's, and its path.
    Aside(&'t Path<T>),
    /// Not there: where it would go.
    Free(&'t AtomicU32),
    /// Nor any room for it.
    Full,
}

impl<T> Trees<T> {
    /// No branches yet, over `values`.
    #[must_use]
    pub fn new(values: Arc<Distinct>) -> Self {
        Self {
            branches: Shelf::default(),
            values,
        }
    }

    /// The values that answer, and the count of the bytes held.
    #[must_use]
    pub fn values(&self) -> &Arc<Distinct> {
        &self.values
    }

    /// Whether the answer kept by `number`, of `hash`, is the one asked.
    fn is(&self, asked: &mut Asked<'_>, hashes: &mut Hashes, hash: u32, number: u32) -> bool {
        if asked.hash != hash {
            return false;
        }
        if asked.number != 0 {
            return asked.number == number;
        }
        let is = self
            .values
            .value(number)
            .zip(asked.answer())
            .is_some_and(|(v, answer)| answer.is(v));
        if is {
            hashes.learn(asked, number);
        }
        is
    }

    fn at<'t>(&'t self, t: &'t Test, asked: &mut Asked<'_>, hashes: &mut Hashes) -> Found<'t, T> {
        if self.is(asked, hashes, t.hash, t.answer) {
            return Found::Along;
        }
        let mut link = &t.others;
        let mut bits = asked.hash;
        for _ in 0..MAX_WALK {
            // Set after the branch was put in, which `Shelf` shows to all.
            let Some(b) = self.branches.get(link.load(Ordering::Acquire)) else {
                return Found::Free(link);
            };
            if self.is(asked, hashes, b.hash, b.answer) {
                return Found::Aside(&b.then);
            }
            link = &b.others[(bits & 1) as usize];
            bits = bits.rotate_right(1);
        }
        Found::Full
    }

    /// The path of `reads`, as this state answers them.
    fn path<'r>(
        &self,
        reads: impl Iterator<Item = &'r Arc<Read>>,
        end: T,
        env: &Env,
        next: Option<&Env>,
        hashes: &mut Hashes,
    ) -> Option<Path<T>> {
        let tests = reads
            .map(|r| {
                let mut asked = hashes.ask(r, env, next)?;
                Some(Test {
                    read: Arc::clone(r),
                    hash: asked.hash,
                    answer: self.values.kept(&mut asked, hashes)?,
                    others: AtomicU32::new(0),
                })
            })
            .collect::<Option<Box<[Test]>>>()?;
        self.values.add(size_of_val::<[_]>(&tests));
        Some(Path { tests, end })
    }

    /// What an evaluation of `tree`'s term came to that read of this state, or
    /// step, what one made here would read; and how many tests that took.
    #[must_use]
    pub fn find<'t>(
        &'t self,
        tree: &'t Tree<T>,
        env: &Env,
        next: Option<&Env>,
        hashes: &mut Hashes,
    ) -> (Option<&'t T>, usize) {
        self.find_reading(tree, env, next, hashes, None)
    }

    /// [`Self::find`], listing the reads it tried: where it finds, they say
    /// what was found.
    #[must_use]
    pub fn find_reading<'t>(
        &'t self,
        tree: &'t Tree<T>,
        env: &Env,
        next: Option<&Env>,
        hashes: &mut Hashes,
        mut reads: Option<&mut Vec<Arc<Read>>>,
    ) -> (Option<&'t T>, usize) {
        let Some(root) = tree.0.get() else {
            return (None, 0);
        };
        let mut rest = root.tests.iter();
        let mut end = &root.end;
        let mut tests = 0;
        while let Some(t) = rest.next() {
            tests += 1;
            if let Some(reads) = &mut reads {
                reads.push(Arc::clone(&t.read));
            }
            let Some(mut asked) = hashes.ask(&t.read, env, next) else {
                return (None, tests);
            };
            match self.at(t, &mut asked, hashes) {
                Found::Along => {}
                Found::Aside(path) => (rest, end) = (path.tests.iter(), &path.end),
                Found::Free(_) | Found::Full => return (None, tests),
            }
        }
        (Some(end), tests)
    }

    /// Keep that an evaluation here of `tree`'s term read `reads` and came to
    /// `end`: whether it was kept.
    pub fn keep(
        &self,
        tree: &Tree<T>,
        reads: &[Arc<Read>],
        end: T,
        env: &Env,
        next: Option<&Env>,
        hashes: &mut Hashes,
    ) -> bool {
        let Some(root) = tree.0.get() else {
            return self
                .path(reads.iter(), end, env, next, hashes)
                .is_some_and(|path| tree.0.set(path).is_ok());
        };
        let mut rest = root.tests.iter();
        // The evaluation's reads the walk has met in their order, and the
        // tests it met that were not the next of them.
        let mut met = 0;
        let mut apart: Vec<&Arc<Read>> = Vec::new();
        while let Some(t) = rest.next() {
            if reads.get(met).is_some_and(|r| *r == t.read) {
                met += 1;
            } else {
                apart.push(&t.read);
            }
            let Some(mut asked) = hashes.ask(&t.read, env, next) else {
                return false;
            };
            match self.at(t, &mut asked, hashes) {
                Found::Along => {}
                Found::Aside(path) => rest = path.tests.iter(),
                Found::Full => return false,
                Found::Free(link) => {
                    let Some(answer) = self.values.kept(&mut asked, hashes) else {
                        return false;
                    };
                    let left = reads[met..].iter().filter(|r| !apart.contains(r));
                    let Some(then) = self.path(left, end, env, next, hashes) else {
                        return false;
                    };
                    self.values.add(size_of::<OnceLock<Branch<T>>>());
                    // Another thread may have been first: its branch stands.
                    return self
                        .branches
                        .put(Branch {
                            hash: asked.hash,
                            answer,
                            others: Default::default(),
                            then,
                        })
                        .is_some_and(|i| {
                            link.compare_exchange(0, i, Ordering::Release, Ordering::Relaxed)
                                .is_ok()
                        });
                }
            }
        }
        false
    }
}

/// The checks of a search, by number: the evaluations of each that held, by
/// what they read. Shared by the search's threads.
pub struct Checks {
    trees: Vec<Tree<()>>,
    of: Trees<()>,
}

impl std::fmt::Debug for Checks {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(
            f,
            "Checks({} checks, {} bytes)",
            self.trees.len(),
            self.memory()
        )
    }
}

impl Checks {
    /// `n` checks, nothing kept of any, and room for `most` bytes.
    #[must_use]
    pub fn new(n: usize, most: usize) -> Self {
        Self {
            trees: (0..n).map(|_| Tree::default()).collect(),
            of: Trees::new(Arc::new(Distinct::new(most))),
        }
    }

    /// The values the trees' answers are, for others to share.
    #[must_use]
    pub fn values(&self) -> &Arc<Distinct> {
        self.of.values()
    }

    /// The bytes held, with what else is counted with [`Self::values`].
    #[must_use]
    pub fn memory(&self) -> usize {
        self.values().memory()
    }

    /// Whether check `i` held of a state, or a step to `next`, that answers
    /// its reads as this one does; and how many reads were tried.
    #[must_use]
    pub fn holds(
        &self,
        i: usize,
        env: &Env,
        next: Option<&Env>,
        hashes: &mut Hashes,
    ) -> (bool, usize) {
        let (known, tests) = self.of.find(&self.trees[i], env, next, hashes);
        (known.is_some(), tests)
    }

    /// Keep that check `i` held here, having read `reads`.
    pub fn keep(
        &self,
        i: usize,
        reads: &[Arc<Read>],
        env: &Env,
        next: Option<&Env>,
        hashes: &mut Hashes,
    ) {
        if !self.values().full() {
            self.of.keep(&self.trees[i], reads, (), env, next, hashes);
        }
    }
}

impl crate::Evaluator {
    /// Record what the evaluations from here on read of the state variables,
    /// until [`Self::recorded`].
    pub fn record(&mut self) {
        self.reads.start();
    }

    /// [`Self::record`], of the walk of an action, which assigns the primed
    /// variables as it goes: only the unprimed are read. One the walk leaves
    /// as it was is no read of it ([`Self::left_as_it_was`]).
    pub fn record_walk(&mut self) {
        self.reads.start();
        self.reads.walk = true;
    }

    /// The walk being recorded has assigned `x' = x`, and what it reads of
    /// `x'` from here on it reads of `x`.
    pub fn left_as_it_was(&mut self, x: &Name) {
        if self.reads.walk {
            self.reads.same.push(x.clone());
        }
    }

    /// The walk has taken its assignment of `x'` back.
    pub fn unassigned(&mut self, x: &Name) {
        if let Some(i) = self.reads.same.iter().rposition(|n| n == x) {
            self.reads.same.swap_remove(i);
        }
    }

    /// Whether the walk being recorded has left `x` as it was.
    #[must_use]
    pub fn is_as_it_was(&self, x: &Name) -> bool {
        self.reads.same.contains(x)
    }

    /// A part of the evaluation being recorded begins: what [`Self::leave`]
    /// is to be handed.
    pub fn enter(&mut self) -> usize {
        self.reads.enter()
    }

    /// The part ends: what it read; `None` where that was too much.
    pub fn leave(&mut self, outer: usize) -> Option<Vec<Arc<Read>>> {
        match self.reads.leave(outer) {
            Log::Reads(r) => Some(r.to_vec()),
            Log::Unknown | Log::TooMany => None,
        }
    }

    /// A part was not evaluated: it would have read `reads`.
    pub fn replay(&mut self, reads: &[Arc<Read>]) {
        if self.reads.on() {
            self.reads.again(reads);
        }
    }

    /// Stop recording: what was read, in order; `None` where it was too much
    /// to keep a check by.
    pub fn recorded(&mut self) -> Option<Vec<Arc<Read>>> {
        self.reads.finish()
    }
}

/// The values of the recursive calls made in a state, and what each read.
pub(crate) type Calls = Map<(String, Vec<Value>), (Value, Log)>;

#[cfg(test)]
mod tests {
    use super::{Checks, Hashes};
    use crate::eval::{Env, Evaluator, Set};
    use crate::kera::{CmpOp, Kera, KeraRef, Name};
    use crate::value::Value;
    use std::sync::Arc;

    fn var(n: &str) -> KeraRef {
        Kera::Var(Name::from(n)).rc()
    }

    fn int(i: i128) -> KeraRef {
        Kera::Int(i.to_string()).rc()
    }

    fn at(f: &str, i: KeraRef) -> KeraRef {
        Kera::FunApp(var(f), i).rc()
    }

    fn eq(a: KeraRef, b: KeraRef) -> KeraRef {
        Kera::Eq(a, b).rc()
    }

    fn or(xs: Vec<KeraRef>) -> KeraRef {
        Kera::Or(xs).rc()
    }

    /// `f` on `1..3` (one of them on `1..2` or `0..2`), `s` a set, `i` an
    /// index: small enough to try every state, and every step.
    fn states() -> Vec<Env> {
        let mut out = Vec::new();
        for i in 1..=3 {
            for code in 0..12 {
                let f = |n: i128| Value::Int((code >> (n - 1)) & 1);
                let f = match code {
                    8 | 9 => Value::fun((1..=2).map(|n| (Value::Int(n), f(n))).collect()),
                    10 | 11 => Value::fun((0..=2).map(|n| (Value::Int(n), f(n.max(1)))).collect()),
                    _ => Value::fun((1..=3).map(|n| (Value::Int(n), f(n))).collect()),
                };
                for s in [vec![], vec![1], vec![2, 3], vec![1, 2, 3]] {
                    out.push(Env::from_iter([
                        (Name::from("i"), Value::Int(i)),
                        (Name::from("f"), f.clone()),
                        (Name::from("s"), Value::set(s.into_iter().map(Value::Int))),
                    ]));
                }
            }
        }
        out
    }

    /// Ask `term` of every state, or every step, by what was read: how many
    /// were kept, each held against an evaluation of its own.
    fn kept(term: &KeraRef, step: bool) -> usize {
        let vars: Arc<Set<Name>> = Arc::new(["f", "i", "s"].map(Name::from).into_iter().collect());
        let checks = Checks::new(1, 1 << 25);
        let mut ev = Evaluator::new();
        ev.set_call_memo(true);
        let states = states();
        let nexts: Vec<Option<Env>> = if step {
            states.iter().step_by(5).cloned().map(Some).collect()
        } else {
            vec![None]
        };
        let mut hits = 0;
        // One for them all, as a thread of the search has.
        let mut hashes = Hashes::default();
        for env in &states {
            hashes.new_state();
            for next in &nexts {
                hashes.new_step();
                let (mut env, mut next) = (env.clone(), next.clone());
                let truth = Evaluator::new().eval_in(term, &mut env, next.as_mut(), &vars);
                if checks.holds(0, &env, next.as_ref(), &mut hashes).0 {
                    assert_eq!(
                        truth,
                        Ok(Value::Bool(true)),
                        "{term:?} in {env:?}, {next:?}"
                    );
                    hits += 1;
                    continue;
                }
                ev.forget_calls();
                ev.record();
                let recorded = ev.eval_in(term, &mut env, next.as_mut(), &vars);
                let reads = ev.recorded();
                assert_eq!(recorded, truth, "recording changes nothing");
                if truth == Ok(Value::Bool(true)) {
                    checks.keep(
                        0,
                        &reads.expect("few reads"),
                        &env,
                        next.as_ref(),
                        &mut hashes,
                    );
                    assert!(
                        checks.holds(0, &env, next.as_ref(), &mut hashes).0,
                        "kept is found"
                    );
                }
            }
        }
        hits
    }

    /// `f[i] = 0 \/ i \in s` reads one entry of `f`, and of `s` one member.
    #[test]
    fn a_state_that_answers_alike_is_not_evaluated() {
        let term = or(vec![
            eq(at("f", var("i")), int(0)),
            Kera::In(var("i"), var("s")).rc(),
        ]);
        // Three indices, `f[i] = 0`, or not and `i \in s`: six evaluations
        // of the states it can be evaluated in.
        let n = kept(&term, false);
        let mut vars = Evaluator::new();
        let set: Arc<Set<Name>> = Arc::new(["f", "i", "s"].map(Name::from).into_iter().collect());
        let hold = states()
            .into_iter()
            .filter(|e| {
                let mut e = e.clone();
                vars.eval_in(&term, &mut e, None, &set) == Ok(Value::Bool(true))
            })
            .count();
        assert_eq!(n, hold - 6);
    }

    /// An entry that is not there is an answer where a `CHOOSE` takes it for
    /// one: `(CHOOSE j \in 0..3 : f[j] = 0 \/ j = 3) >= i`.
    #[test]
    fn what_is_not_there_is_read_too() {
        let j = Name::from("j");
        let pick = Kera::Choose {
            var: j.clone(),
            set: Kera::Range(int(0), int(3)).rc(),
            body: or(vec![eq(at("f", var("j")), int(0)), eq(var("j"), int(3))]),
        }
        .rc();
        assert!(kept(&Kera::Cmp(CmpOp::Ge, pick, var("i")).rc(), false) > 0);
    }

    /// `DOMAIN f = 1..3 \/ s = {}`, whatever the entries.
    #[test]
    fn a_domain_is_read_without_its_function() {
        let dom = Kera::Domain(var("f")).rc();
        let term = or(vec![
            eq(dom, Kera::Range(int(1), int(3)).rc()),
            eq(var("s"), Kera::SetEnum(vec![]).rc()),
        ]);
        assert!(kept(&term, false) > 90);
    }

    /// `[i' = 1]_<<f, s, i>>`: of the variables that stay the same, only that
    /// they do.
    #[test]
    fn what_a_step_leaves_alone_is_one_answer() {
        let prime = |n: &str| Kera::Prime(var(n)).rc();
        let still = Kera::And(
            ["f", "s", "i"]
                .map(|n| eq(prime(n), var(n)))
                .into_iter()
                .collect(),
        )
        .rc();
        let term = or(vec![eq(prime("i"), int(1)), still]);
        let hits = kept(&term, true);
        // `i' = 1`; and `i' = 2` or `3` with everything as it was.
        assert!(hits > states().len() * states().len() / 5 / 3 - 4, "{hits}");
    }

    /// A memoised part found by one evaluation, made by another: its reads
    /// are the finder's as well.
    #[test]
    fn a_memoised_part_replays_its_reads() {
        let part = Kera::Memo {
            vars: Arc::new([Name::from("f"), Name::from("i")].into()),
            body: eq(at("f", var("i")), int(0)),
            node: crate::memo::MemoId::fresh(),
        }
        .rc();
        let term = or(vec![Kera::In(var("i"), var("s")).rc(), part]);
        assert!(kept(&term, false) > 0);
    }

    /// The threads grow one tree, and what each finds in it holds.
    #[test]
    fn threads_grow_one_tree() {
        let vars: Arc<Set<Name>> = Arc::new(["f", "i", "s"].map(Name::from).into_iter().collect());
        let checks = Checks::new(1, 1 << 25);
        std::thread::scope(|scope| {
            for w in 0..4 {
                let (checks, vars) = (&checks, &vars);
                scope.spawn(move || {
                    // Terms do not cross threads here: each builds its own.
                    let term = or(vec![eq(var("s"), var("s")), eq(at("f", int(1)), int(0))]);
                    let mut ev = Evaluator::new();
                    let mut states = states();
                    states.rotate_left(w * 7);
                    let mut hashes = Hashes::default();
                    for env in &mut states {
                        hashes.new_state();
                        if !checks.holds(0, env, None, &mut hashes).0 {
                            ev.record();
                            assert_eq!(ev.eval_in(&term, env, None, vars), Ok(Value::Bool(true)));
                            let reads = ev.recorded().expect("one read");
                            checks.keep(0, &reads, env, None, &mut hashes);
                        }
                    }
                });
            }
        });
        // One answer per value of `s`, whichever thread met it first.
        for env in &states() {
            assert!(checks.holds(0, env, None, &mut Hashes::default()).0);
        }
        // The first with the entry read after it, the others with theirs.
        assert!(checks.memory() > 0 && checks.memory() < 1 << 10);
    }
}
