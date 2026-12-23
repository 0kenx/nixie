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
//! link of it set once ([`OnceLock`]), so a walk takes no lock and writes
//! nothing another thread reads.

use crate::eval::{BuildHasher, Env, Map};
use crate::kera::Name;
use crate::value::Value;
use std::hash::{BuildHasher as _, Hash, Hasher};
use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::{Arc, OnceLock};

/// The most reads a kept check has: one that read more is evaluated again.
const MAX_READS: usize = 256;

/// The most reads recorded of one evaluation, repeats in its memoised parts
/// included, before the recording is given up.
const MAX_TRACE: usize = 16 * MAX_READS;

/// The distinct reads a recorder remembers between evaluations.
const MAX_KNOWN: usize = 1 << 13;

/// The most bytes the trees of a search hold together. Past it they are read
/// and no longer grow.
const MAX_BYTES: usize = 1 << 25;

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

/// What a state answers a read with.
enum Answer<'a> {
    Value(&'a Value),
    /// The function whose domain was read.
    Domain(&'a Value),
    Bool(bool),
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

    fn kept(&self) -> Value {
        match self {
            Self::Value(v) | Self::Domain(v) => Value::clone(v),
            Self::Bool(b) => Value::Bool(*b),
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
}

impl Recorder {
    /// Whether reads are being recorded: a memoised value whose reads are
    /// not known is then evaluated again.
    pub(crate) fn on(&self) -> bool {
        self.on && !self.over
    }

    fn start(&mut self) {
        self.on = true;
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
        let hash = Read::hash_of(var, primed, path, &part);
        let i = self.number(
            hash,
            |r| r.is(var, primed, path, &part),
            || {
                Arc::new(Read {
                    hash,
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
        for r in reads.iter() {
            let i = self.number(r.hash, |k| Arc::ptr_eq(k, r) || k == r, || Arc::clone(r));
            self.put(i);
        }
    }
}

/// One read of an evaluation that held, and its answer there.
///
/// An evaluation differs from those before it in one answer, and from there
/// on is mostly by itself: what follows is one array ([`Path`]), not a node
/// and a pointer per read.
struct Test {
    read: Arc<Read>,
    answer: Value,
    hash: u32,
    /// The answers of other evaluations.
    others: OnceLock<Box<Branch>>,
}

/// The reads left of an evaluation, in order. Past the last the check holds.
type Path = Box<[Test]>;

/// Another answer to a test, and what was read then.
struct Branch {
    hash: u32,
    answer: Value,
    then: Path,
    /// The test's other answers, by the next bit of their hashes.
    others: [OnceLock<Box<Branch>>; 2],
}

/// The evaluations of one check that held, by what they read.
#[derive(Default)]
struct Tree(OnceLock<Path>);

impl Drop for Tree {
    /// With a stack of its own: a path is hundreds of tests long, each with
    /// branches.
    fn drop(&mut self) {
        let mut paths: Vec<Path> = self.0.take().into_iter().collect();
        let mut stack: Vec<Box<Branch>> = Vec::new();
        while let Some(mut path) = paths.pop() {
            stack.extend(path.iter_mut().filter_map(|t| t.others.take()));
            while let Some(mut b) = stack.pop() {
                stack.extend(b.others.iter_mut().filter_map(OnceLock::take));
                paths.push(std::mem::take(&mut b.then));
            }
        }
    }
}

/// Where a walk of a test's answers ended.
enum Found<'t> {
    /// The path's own answer: the next test is the path's next.
    Along,
    /// Another's, and its path.
    Aside(&'t Path),
    /// Not there: where it would go.
    Free(&'t OnceLock<Box<Branch>>),
    /// Nor any room for it.
    Full,
}

impl Test {
    fn find(&self, answer: &Answer<'_>, hash: u32) -> Found<'_> {
        if self.hash == hash && answer.is(&self.answer) {
            return Found::Along;
        }
        let mut link = &self.others;
        let mut bits = hash;
        for _ in 0..MAX_WALK {
            let Some(b) = link.get() else {
                return Found::Free(link);
            };
            if b.hash == hash && answer.is(&b.answer) {
                return Found::Aside(&b.then);
            }
            link = &b.others[(bits & 1) as usize];
            bits = bits.rotate_right(1);
        }
        Found::Full
    }
}

/// The path of `reads`, as this state answers them.
fn path<'r>(
    reads: impl Iterator<Item = &'r Arc<Read>>,
    env: &Env,
    next: Option<&Env>,
) -> Option<Path> {
    reads
        .map(|r| {
            let answer = r.answer(env, next)?;
            Some(Test {
                read: Arc::clone(r),
                answer: answer.kept(),
                hash: answer.hash(),
                others: OnceLock::new(),
            })
        })
        .collect()
}

impl Tree {
    /// Whether an evaluation that held read of this state, or step, what the
    /// check would read; and how many tests that took.
    fn holds(&self, env: &Env, next: Option<&Env>) -> (bool, usize) {
        let Some(root) = self.0.get() else {
            return (false, 0);
        };
        let mut rest = root.iter();
        let mut tests = 0;
        while let Some(t) = rest.next() {
            tests += 1;
            let Some(answer) = t.read.answer(env, next) else {
                return (false, tests);
            };
            match t.find(&answer, answer.hash()) {
                Found::Along => {}
                Found::Aside(path) => rest = path.iter(),
                Found::Free(_) | Found::Full => return (false, tests),
            }
        }
        (true, tests)
    }

    /// Keep that the check held here, having read `reads`: the bytes it
    /// took. Where another thread keeps something in the same place first,
    /// this evaluation is kept when it is next made.
    fn keep(&self, reads: &[Arc<Read>], env: &Env, next: Option<&Env>) -> usize {
        let Some(root) = self.0.get() else {
            let Some(path) = path(reads.iter(), env, next) else {
                return 0;
            };
            let bytes = size_of_val::<[Test]>(&path);
            return if self.0.set(path).is_ok() { bytes } else { 0 };
        };
        let mut rest = root.iter();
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
            let Some(answer) = t.read.answer(env, next) else {
                return 0;
            };
            let hash = answer.hash();
            match t.find(&answer, hash) {
                Found::Along => {}
                Found::Aside(path) => rest = path.iter(),
                Found::Full => return 0,
                Found::Free(link) => {
                    let left = reads[met..].iter().filter(|r| !apart.contains(r));
                    let Some(then) = path(left, env, next) else {
                        return 0;
                    };
                    let bytes = size_of::<Branch>() + size_of_val::<[Test]>(&then);
                    let branch = Branch {
                        hash,
                        answer: answer.kept(),
                        then,
                        others: Default::default(),
                    };
                    return if link.set(Box::new(branch)).is_ok() {
                        bytes
                    } else {
                        0
                    };
                }
            }
        }
        0
    }
}

/// The checks of a search, by number: the evaluations of each that held, by
/// what they read. Shared by the search's threads.
#[derive(Default)]
pub struct Checks {
    trees: Vec<Tree>,
    bytes: AtomicUsize,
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
    /// `n` checks, nothing kept of any.
    #[must_use]
    pub fn new(n: usize) -> Self {
        Self {
            trees: (0..n).map(|_| Tree::default()).collect(),
            bytes: AtomicUsize::new(0),
        }
    }

    /// The bytes the trees hold, but for what their answers share with the
    /// states they are of.
    #[must_use]
    pub fn memory(&self) -> usize {
        self.bytes.load(Ordering::Relaxed)
    }

    /// Whether check `i` held of a state, or a step to `next`, that answers
    /// its reads as this one does; and how many reads were tried.
    #[must_use]
    pub fn holds(&self, i: usize, env: &Env, next: Option<&Env>) -> (bool, usize) {
        self.trees[i].holds(env, next)
    }

    /// Keep that check `i` held here, having read `reads`.
    pub fn keep(&self, i: usize, reads: &[Arc<Read>], env: &Env, next: Option<&Env>) {
        if self.memory() < MAX_BYTES {
            let bytes = self.trees[i].keep(reads, env, next);
            self.bytes.fetch_add(bytes, Ordering::Relaxed);
        }
    }
}

impl crate::Evaluator {
    /// Record what the evaluations from here on read of the state variables,
    /// until [`Self::recorded`].
    pub fn record(&mut self) {
        self.reads.start();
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
    use super::Checks;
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
        let checks = Checks::new(1);
        let mut ev = Evaluator::new();
        ev.set_call_memo(true);
        let states = states();
        let nexts: Vec<Option<Env>> = if step {
            states.iter().step_by(5).cloned().map(Some).collect()
        } else {
            vec![None]
        };
        let mut hits = 0;
        for env in &states {
            for next in &nexts {
                let (mut env, mut next) = (env.clone(), next.clone());
                let truth = Evaluator::new().eval_in(term, &mut env, next.as_mut(), &vars);
                if checks.holds(0, &env, next.as_ref()).0 {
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
                    checks.keep(0, &reads.expect("few reads"), &env, next.as_ref());
                    assert!(checks.holds(0, &env, next.as_ref()).0, "kept is found");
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
        let checks = Checks::new(1);
        std::thread::scope(|scope| {
            for w in 0..4 {
                let (checks, vars) = (&checks, &vars);
                scope.spawn(move || {
                    // Terms do not cross threads here: each builds its own.
                    let term = or(vec![eq(var("s"), var("s")), eq(at("f", int(1)), int(0))]);
                    let mut ev = Evaluator::new();
                    let mut states = states();
                    states.rotate_left(w * 7);
                    for env in &mut states {
                        if !checks.holds(0, env, None).0 {
                            ev.record();
                            assert_eq!(ev.eval_in(&term, env, None, vars), Ok(Value::Bool(true)));
                            let reads = ev.recorded().expect("one read");
                            checks.keep(0, &reads, env, None);
                        }
                    }
                });
            }
        });
        // One answer per value of `s`, whichever thread met it first.
        for env in &states() {
            assert!(checks.holds(0, env, None).0);
        }
        // The first with the entry read after it, the others with theirs.
        assert!(checks.memory() > 0 && checks.memory() < 1 << 10);
    }
}
