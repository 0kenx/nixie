//! The breadth-first search, a layer at a time, on one thread or several.
//!
//! # Why layers
//!
//! A layer of the search – the states at one depth – is a frontier of
//! states that are expanded independently of one another, and on a machine
//! with many cores that is the whole of the run: the work is to split. What
//! is not independent is the bookkeeping: which state was seen, what index
//! it was given, which state it was first reached from. So a layer is
//! expanded on several threads and **merged** when they are all done.
//!
//! The threads read one set of lowered terms, and one table of what
//! the memoised subterms were evaluated to, each behind a small one of its
//! own ([`nixie_tla::memo::SharedMemo`]); each keeps its own
//! enumerator and evaluators, and reads the search's tables of states and
//! values without a lock: nothing writes them while a layer runs. A successor whose row the index holds is known
//! at once; one it does not hold is a **candidate**, its values in the
//! thread's own tables until the merge.
//!
//! A state that more than one thread of the layer reaches is offered once.
//! The layer keeps what its threads have offered, by the state's values,
//! and a thread that finds a successor among them takes its edge to the
//! offer ([`Offers`]) rather than read the state's constraints and
//! invariants a second time and offer a candidate the merge would drop:
//! on a state space where the states of a layer are reached from many
//! parents, that was two candidates in five, and half as many readings of
//! the invariants again. The generation the thread found the state at is
//! kept, and the merge gives the state the earliest of them in the layer.
//!
//! # The merge is the search
//!
//! The merge takes every thread's candidates in order of *(frontier
//! position, successor position)* – of a state offered by one thread and
//! found again by another, the earliest of its generations – which is the
//! order the one-threaded search would have reached them in, and gives
//! each its index, its parent
//! and its place in the next frontier as that search would have. The
//! states, the depth, the generated count, the edges and the trace a
//! violation prints are therefore those of the one-threaded search, on
//! every number of threads (`measurement.md` §2 asks no less).
//!
//! A thread that finds a violation or an error publishes the position of
//! the state it was expanding: the states before it are still expanded in
//! full – a lower one may hold a violation of its own – and the ones after
//! it are left, as the one-threaded search would have left them. At the
//! merge the least such event is the one reported.
//!
//! # What stays on one thread
//!
//! A layer of fewer than [`SMALL_LAYER`] states is expanded by the calling
//! thread without waking the others: a frontier of a dozen states costs
//! less than their wake-up. The ample-set reduction (the parent module's
//! `--reduce`) runs on one thread, as its replay reads the whole graph.

use super::disk::{self, Disk};
use super::memory::Memory;
use super::names::StepId;
use super::reads::{Judged, Kept, holds_kept};
use super::successors::{Gen, Mode};
use super::{Explored, Options, Progress, Proved, Spec, Stats, Table, Verdict, holds, memo_bytes};
use crate::compact::{Bits, Candidates, Parts, Projections, Steps, Values, hash_value};
use crate::fairness::Instance;
use crate::lasso::Facts;
use crate::trace::{State, Trace};
use nixie_tla::memo::{Ident, SharedMemo};
use nixie_tla::{Evaluator, KeraRef, Name, Value};
use std::collections::hash_map::Entry;
use std::hash::{BuildHasher as _, Hasher as _};
use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering};
use std::sync::{Arc, Condvar, Mutex, RwLock};

/// The fewest states a layer must hold for the search to wake its other
/// threads.
pub(super) const SMALL_LAYER: usize = 32;

/// An index into a thread's own table, as it stands in a row.
const LOCAL: u32 = 1 << 31;

/// The invariants' evaluations, by the projection of a state onto what
/// each reads: the search's table, read by every thread during a layer.
///
/// What is kept is that the invariant held, of the first state with the
/// projection: one that fails ends the search. An invariant that reads every
/// variable keeps nothing ([`shared_reads`]).
type Memo = Vec<Projections>;

/// What invariant `kk` reads, where two states may agree on it: `None` for
/// one that reads every variable, whose verdict is its state's alone, or
/// whose reads the analysis could not name.
fn shared_reads(spec: &Spec, kk: usize) -> Option<&[usize]> {
    spec.invariant_reads[kk]
        .as_deref()
        .filter(|pos| pos.len() < spec.vars.len())
}

/// One variable's values a thread found in a layer and has not yet handed
/// to the search's table.
type LocalTable = Values;

/// Where an edge leads: a state the search holds, or a candidate offered
/// in the layer – the one thread `w` offered as its `c`.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
enum Target {
    Known(u32),
    Pending { w: u32, c: u32 },
}

/// Why a thread stopped expanding a state: what the one-threaded search
/// would have returned there.
enum Event {
    /// A state invariant fails in the candidate at this key.
    Invariant {
        f: u32,
        k: u32,
        invariant: usize,
        c: u32,
    },
    /// A property's `[]P` fails in the candidate, under no fairness.
    Stutter {
        f: u32,
        k: u32,
        property: usize,
        c: u32,
    },
    /// A property's `[A]_v` fails on the step to `target`, under no fairness.
    StepProperty {
        f: u32,
        k: u32,
        property: usize,
        target: Target,
    },
    /// An action invariant fails on the step.
    ActionInvariant {
        f: u32,
        k: u32,
        name: String,
        a: State,
    },
    /// The state has no successor.
    Deadlock { f: u32 },
    /// The search cannot continue: what it was reading was the state `f`, or
    /// `state`, one found from it.
    Error {
        f: u32,
        k: u32,
        why: String,
        state: Option<State>,
    },
}

impl Event {
    /// Where it was found: the state of the layer and the successor.
    fn key(&self) -> (u32, u32) {
        match self {
            Self::Invariant { f, k, .. }
            | Self::Stutter { f, k, .. }
            | Self::StepProperty { f, k, .. }
            | Self::ActionInvariant { f, k, .. }
            | Self::Error { f, k, .. } => (*f, *k),
            Self::Deadlock { f } => (*f, 0),
        }
    }

    /// Whether the state found at the event's own key is kept, as the
    /// one-threaded search had it in its tables when it stopped.
    fn keeps_its_state(&self) -> bool {
        matches!(
            self,
            Self::Invariant { .. }
                | Self::Stutter { .. }
                | Self::StepProperty { .. }
                | Self::Error { state: Some(_), .. }
        )
    }
}

/// The states the threads of a layer offered, by their values. A thread
/// that finds one of them again takes its edge to the offer rather than
/// offer it a second time – its constraints, its invariants and a candidate
/// of its own, which the merge would drop.
///
/// Keyed by the values, not by the row: a row is over the search's tables
/// and the offering thread's own, so another thread's row of the state
/// spells other values at the local indices.
#[derive(Default)]
struct Offers {
    by_values: nixie_tla::Map<Offer, (u32, u32)>,
    /// The other way, for a reading of a fairness clause's step on an edge
    /// to one – the row the edge's thread would spell it by is not here –
    /// in the layers that read the facts (`Layer::facts`).
    by_ref: nixie_tla::Map<(u32, u32), Arc<[Value]>>,
}

/// A state offered: its values, and the hash its row has for every thread of
/// the layer ([`Row::hash`]). The lock is held while an offer is looked up,
/// and to hash the values then would read the whole state under it.
#[derive(Clone)]
struct Offer {
    hash: u64,
    values: Arc<[Value]>,
}

impl PartialEq for Offer {
    fn eq(&self, other: &Self) -> bool {
        self.hash == other.hash && self.values == other.values
    }
}

impl Eq for Offer {}

impl std::hash::Hash for Offer {
    fn hash<H: std::hash::Hasher>(&self, state: &mut H) {
        state.write_u64(self.hash);
    }
}

impl Offers {
    /// The bytes the offers hold: the two tables, and each offer's key –
    /// the state's values, `width` of them – once.
    fn memory(&self, width: usize) -> usize {
        let entry = size_of::<(Offer, (u32, u32))>() + 1;
        self.by_values.capacity() * entry
            + self.by_ref.capacity() * (size_of::<((u32, u32), Arc<[Value]>)>() + 1)
            + self.by_ref.len() * (16 + width * size_of::<Value>())
    }
}

/// A complete assignment's values, each variable's in turn: what the
/// layer's offers are keyed by.
fn values_key(vars: &[Name], a: &State, hash: u64) -> Result<Offer, String> {
    let values: Result<_, String> = vars
        .iter()
        .map(|v| {
            a.get(v)
                .cloned()
                .ok_or_else(|| format!("internal: `{v}` missing from a complete assignment"))
        })
        .collect();
    Ok(Offer {
        hash,
        values: values?,
    })
}

/// What one thread hands back from a layer.
struct Handback {
    local: Vec<LocalTable>,
    /// Per invariant: this thread's evaluations of the layer, ahead of the
    /// search's table, which holds the layers before.
    memo: Memo,
    /// The successors whose rows the search's index does not hold: offered
    /// at the end of the layer.
    cands: Candidates,
    /// The layer's states this thread found offered by another thread –
    /// thread `w`'s candidate `c` – and the generation it found each at:
    /// the one-threaded search reached the state at the earliest of them.
    again: Vec<(u32, u32, u32, u32)>,
    /// Per candidate: the index the merge gave it.
    final_id: Vec<u32>,
    /// Per expanded state: how many successors it generated, as far as the
    /// thread took it.
    gens: Vec<(u32, u32)>,
    /// Per expanded state and action that generated a successor of it: how
    /// many ([`Options::coverage`]).
    taken: Vec<(u32, StepId, u32)>,
    /// The action of each successor that may be the first generation of a
    /// new state, by its key.
    reached_by: Vec<((u32, u32), StepId)>,
    /// Per expanded state, in the order of its successors: where each edge
    /// leads: how many edges, of `targets` end to end. Kept only when the
    /// graph is.
    edges: Vec<(u32, u32)>,
    targets: Vec<Target>,
    /// Per expanded state, when the graph is wanted under fairness: its
    /// fairness facts.
    facts: Vec<(u32, StateFacts)>,
    fair_errors: Vec<FairError>,
    events: Vec<Event>,
    /// Per property's step conjunct: its verdicts on the layer's steps, by
    /// the two states' values of what it reads. The layer's own: the states
    /// of one share their values, and a table of every step would be the
    /// graph twice over. Counted nowhere: which thread sees which step is
    /// not a thing a run reports.
    step_memo: StepMemo,
    /// What the handback held when it was last counted for its layer
    /// ([`Thread::account`]); 0 until then.
    held: usize,
    /// Per candidate: offered unchecked, the disk possibly holding it
    /// ([`Thread::fresh`]); the merge checks it where the disk does not.
    unchecked: Vec<bool>,
}

/// The steps a step conjunct held on, by the projections of the step's two
/// states onto what it reads: each by its state and its target, the target a
/// candidate of the thread's own where the mark is set.
type StepMemo = Vec<Steps<(u32, u32, bool)>>;

impl Handback {
    fn new(vars: usize, invariants: usize, steps: usize) -> Self {
        Self {
            step_memo: (0..steps).map(|_| Steps::default()).collect(),
            local: (0..vars).map(|_| LocalTable::default()).collect(),
            memo: (0..invariants).map(|_| Projections::default()).collect(),
            cands: Candidates::new(vars),
            again: Vec::new(),
            final_id: Vec::new(),
            gens: Vec::new(),
            taken: Vec::new(),
            reached_by: Vec::new(),
            edges: Vec::new(),
            targets: Vec::new(),
            facts: Vec::new(),
            fair_errors: Vec::new(),
            events: Vec::new(),
            held: 0,
            unchecked: Vec::new(),
        }
    }

    /// The bytes the handback holds: its candidates with where each was
    /// found, its own value tables, its memos, its edges and their targets,
    /// its facts and its events. What the values hold on their own is not
    /// counted.
    fn bytes_held(&self) -> usize {
        self.cands.memory()
            + self.local.iter().map(Values::memory).sum::<usize>()
            + self.memo.iter().map(Projections::memory).sum::<usize>()
            + self.step_memo.iter().map(Steps::memory).sum::<usize>()
            + self.again.capacity() * size_of::<(u32, u32, u32, u32)>()
            + self.final_id.capacity() * 4
            + self.gens.capacity() * 8
            + self.edges.capacity() * 8
            + self.targets.capacity() * size_of::<Target>()
            + self.facts.capacity() * size_of::<StateFacts>()
            + self.events.capacity() * size_of::<Event>()
            + self.unchecked.capacity()
            + self.taken.capacity() * size_of::<(u32, StepId, u32)>()
            + self.reached_by.capacity() * size_of::<((u32, u32), StepId)>()
    }
}

/// What became of an assignment offered to a thread.
enum Admission {
    /// Its edge leads to `target`.
    Edge(Target),
    /// Outside a `CONSTRAINT`: not a state of the model.
    Excluded,
    /// An event was recorded; the state's expansion ends here.
    Stopped,
}

/// One layer of the search, as every thread takes it.
struct Layer<'a> {
    /// The states to expand; empty for the layer of the initial states.
    frontier: Arc<[u32]>,
    /// The initial states, for their layer.
    inits: Option<&'a [State]>,
    /// Which layer this is: each thread takes a layer once, by it.
    epoch: u64,
    /// The states the threads take in turn.
    next: AtomicUsize,
    /// The first state an event was found in, once one was: the states from
    /// there on are left to the merge.
    stop_at: AtomicUsize,
    /// The states one thread takes at a time.
    chunk: usize,
    /// The depth of the layer's states, for a message.
    depth: usize,
    check_deadlock: bool,
    /// Whether the edges are kept, for the graph.
    want_out: bool,
    /// Whether each thread reads the fairness facts of the states it
    /// expands, for the graph: the graph is wanted, under fairness, of a
    /// handful of instances.
    facts: bool,
    /// Whether threads other than the calling one take the layer; when
    /// none does, nothing is offered to them.
    shared: bool,
    /// The states the threads offered in the layer ([`Offers`]).
    offers: Mutex<Offers>,
    /// Per state invariant: the solver proved it 1-inductive once the
    /// search showed itself long ([`super::check_inductively`]); from this
    /// layer on it is not checked.
    skipped: Vec<bool>,
    /// What the threads hold for the layer – their handbacks, and the
    /// offers – summed at every chunk they take ([`Thread::account`]), for
    /// the memory limit within the layer.
    held: AtomicUsize,
    /// What the offers held when the calling thread last counted them.
    offers_counted: AtomicUsize,
    /// Set by a thread that found the memory limit reached within the
    /// layer: every thread leaves the rest of it.
    halted: AtomicBool,
    /// The resident size when the layer began: what is read within it is
    /// the growth past that.
    since: Option<u64>,
    /// What the search's tables held when the layer began: a thread's
    /// count within the layer is read past it.
    base: usize,
    /// How many more distinct states the budget (`Options::max_states`) has
    /// room for as the layer begins.
    room: usize,
    /// The distinct new states offered in the layer: one per state, whoever
    /// offered it, and none the disk may hold ([`Thread::fresh`]). Past
    /// `room` the budget ends the search within this layer, whatever is left
    /// of it, and the threads take no more ([`Thread::run`]).
    found: AtomicUsize,
}

impl Layer<'_> {
    /// How many states the layer holds.
    fn len(&self) -> usize {
        self.inits.map_or(self.frontier.len(), <[State]>::len)
    }

    /// The state at `f`, as the one-threaded search names a parent: `u32::MAX`
    /// for an initial one.
    fn parent(&self, f: u32) -> u32 {
        self.frontier.get(f as usize).copied().unwrap_or(u32::MAX)
    }

    /// Publish an event found in state `f`: the states from `f` on are left.
    fn stop_at(&self, f: u32) {
        self.stop_at.fetch_min(f as usize, Ordering::Relaxed);
    }
}

/// A state's fairness facts, as the thread that expanded it read them: what
/// the graph's search needs of every state and every edge, read while the
/// state's environment and its successors' were in hand rather than in a
/// pass of one thread over the finished graph.
///
/// Nothing is read on the stuttering step the graph gives every state: a
/// clause's step is `<A>_v`, `A` with `v` changed, and a step that changes
/// nothing is never one, so the fact is false and stays as it was zeroed.
///
/// An instance is a bit: a specification has a handful of fairness clauses,
/// and more than [`MAX_INSTANCES`] leaves the facts to the pass.
#[derive(Clone, Default)]
pub(super) struct StateFacts {
    /// Per instance: whether its assumption holds in the state.
    pub assumed: u64,
    /// Per instance: whether its step is enabled in the state.
    pub enabled: u64,
    /// Per edge out of the state, in the order recorded, per instance:
    /// whether the step is taken on it. Read only where the instance is
    /// enabled in the state.
    taken: Bits,
}

/// The most fairness instances whose facts are read in the search.
const MAX_INSTANCES: usize = 64;

/// A fairness fact that could not be read. Reported as the pass over the
/// graph would have reported it – the least state first, and in a state in
/// the pass's own order – once the search has found every state and no
/// violation.
struct FairError {
    s: u32,
    /// 0: the state's own facts, before its edges'; 1: an edge's.
    phase: u8,
    /// Which edge, for an edge's.
    edge: u32,
    instance: usize,
    why: String,
}

/// What a thread reads during a layer: nothing writes it meanwhile.
struct Read<'a> {
    ex: &'a Explored,
    memo: &'a Memo,
    layer: &'a Layer<'a>,
    /// The memory limit: a thread counts what it holds for the layer past
    /// what the search's tables held when the layer began ([`Layer::base`]).
    memory: Option<&'a Memory>,
}

/// One thread of the search: its terms, its enumerator and its two
/// evaluators, kept from layer to layer.
struct Thread<'s> {
    /// Which thread: the calling thread 0, the pool's `i`th `i + 1`, as
    /// the merge numbers their handbacks.
    w: u32,
    spec: &'s Spec,
    succ: Gen,
    ev: Evaluator,
    ev_step: Evaluator,
    /// For the fairness facts, at the evaluator's default limits: the pass
    /// over the graph they replace read them with a fresh evaluator each
    /// time, and a term too deep for one is too deep for the other.
    ev_fair: Evaluator,
    /// The search's checks, kept by what each evaluation read, and for each
    /// whether this thread finds that worth its while.
    checks: Arc<Kept>,
    judged: Judged,
    numbers: Numbers,
    /// The values of the successors before.
    met: Met,
    /// The calling thread's, where the run says how far it is
    /// ([`Options::progress`]).
    beat: Option<Beat>,
}

/// When the search last said how far it is ([`Options::progress`]).
pub(super) struct Beat {
    every: std::time::Duration,
    say: fn(&Progress),
    last: nixie_time::Instant,
}

impl Beat {
    pub(super) fn of(opts: &Options) -> Option<Self> {
        opts.progress.map(|(every, say)| Self {
            every,
            say,
            last: nixie_time::Instant::now(),
        })
    }

    /// Say it, when it is time to.
    pub(super) fn tell(&mut self, now: impl FnOnce() -> Progress) {
        if self.last.elapsed() >= self.every {
            (self.say)(&now());
            self.last = nixie_time::Instant::now();
        }
    }
}

/// The numbers of the checks in [`Thread::checks`]: the state invariants, the
/// action invariants, the properties' step conjuncts by their slots, and
/// their state conjuncts.
struct Numbers {
    actions: usize,
    steps: usize,
    states: usize,
    len: usize,
}

impl Numbers {
    fn of(spec: &Spec) -> Self {
        let actions = spec.invariants.len();
        let steps = actions + spec.action_invariants.len();
        let states = steps + spec.step_reads.len();
        let len = states + spec.split.iter().map(|s| s.states.len()).sum::<usize>();
        Self {
            actions,
            steps,
            states,
            len,
        }
    }
}

impl<'s> Thread<'s> {
    fn new(spec: &'s Spec, w: u32, counting: bool, checks: Arc<Kept>) -> Self {
        // Two evaluators, each keeping recursive calls' values for one
        // state: `ev` for a new state's invariants, `ev_step` for the steps
        // out of the state being expanded. One would mix the two states'
        // values.
        let mut ev = Evaluator::new().with_max_depth(100_000);
        ev.set_call_memo(true);
        let mut ev_step = Evaluator::new().with_max_depth(100_000);
        ev_step.set_call_memo(true);
        let numbers = Numbers::of(spec);
        Self {
            w,
            spec,
            succ: if counting {
                Gen::with_actions(
                    Arc::clone(&spec.var_set),
                    Arc::clone(&spec.primes),
                    Arc::clone(&spec.actions),
                )
            } else {
                Gen::new(Arc::clone(&spec.var_set), Arc::clone(&spec.primes))
            }
            .keeping_steps(Arc::clone(&checks.steps)),
            ev,
            ev_step,
            ev_fair: Evaluator::new(),
            checks,
            judged: Judged::new(numbers.len),
            numbers,
            met: Met::default(),
            beat: None,
        }
    }

    /// Expand the states of the layer this thread takes in turn, until it
    /// has taken them all or a stop leaves the rest.
    fn run(&mut self, read: &Read<'_>, hb: &mut Handback) {
        let layer = read.layer;
        let n = layer.len();
        loop {
            // The budget, read before a chunk is taken and never within one.
            // The chunks are taken in the layer's order and each is expanded
            // to its end, so what was taken is a prefix of the layer; it
            // offers more new states than there is room for, so the merge
            // meets the state past the budget – or an event before it – in
            // the prefix, where it would have met it with the layer whole.
            // Without this a layer many times the budget was expanded, and
            // held, to its end.
            let found = layer.found.load(Ordering::Relaxed);
            if found > layer.room {
                return;
            }
            if let Some(beat) = &mut self.beat {
                beat.tell(|| Progress {
                    depth: layer.depth,
                    expanded: layer.next.load(Ordering::Relaxed).min(n),
                    layer: n,
                    states: read.ex.rows.len() + found,
                });
            }
            let start = layer.next.fetch_add(layer.chunk, Ordering::Relaxed);
            if start >= n || start >= layer.stop_at.load(Ordering::Relaxed) {
                return;
            }
            if read.memory.is_some() {
                self.account(read, hb);
                if layer.halted.load(Ordering::Relaxed) {
                    return;
                }
            }
            let end = (start + layer.chunk).min(n);
            for f in start..end {
                if f >= layer.stop_at.load(Ordering::Relaxed) {
                    return;
                }
                if self.expand(u32::try_from(f).unwrap_or(u32::MAX), read, hb) {
                    return;
                }
            }
        }
    }

    /// Count what the handback holds into the layer's sum, and halt the
    /// layer when the memory limit is reached within it: a layer's own work
    /// cannot move to the disk, so the layer is left and the search ends
    /// with its count. The calling thread counts the offers as well, which
    /// every thread writes; the search's own tables were read once, by the
    /// calling thread, when the layer began ([`Layer::base`]).
    fn account(&mut self, read: &Read<'_>, hb: &mut Handback) {
        let layer = read.layer;
        let now = hb.bytes_held();
        layer
            .held
            .fetch_add(now.saturating_sub(hb.held), Ordering::Relaxed);
        hb.held = now;
        if self.w == 0 {
            let now = layer
                .offers
                .lock()
                .unwrap_or_else(|e| e.into_inner())
                .memory(self.spec.vars.len());
            let last = layer.offers_counted.swap(now, Ordering::Relaxed);
            layer
                .held
                .fetch_add(now.saturating_sub(last), Ordering::Relaxed);
        }
        let held = layer.held.load(Ordering::Relaxed);
        if read
            .memory
            .is_some_and(|m| m.within(layer.base.saturating_add(held), layer.since))
        {
            layer.halted.store(true, Ordering::Relaxed);
        }
    }

    /// Whether state invariant `kk` fails in `env`: a state offered
    /// unchecked, which no thread read, and found by the merge to be new
    /// ([`merge`]).
    fn deferred_fails(&mut self, kk: usize, env: &State) -> Result<bool, String> {
        let (name, inv) = &self.spec.invariants[kk];
        self.ev.forget_calls();
        Ok(!holds(
            &mut self.ev,
            inv,
            &mut env.clone(),
            None,
            &self.spec.var_set,
            &format!("`{name}`"),
        )?)
    }

    /// State `f` of the layer: whether an event ended it.
    fn expand(&mut self, f: u32, read: &Read<'_>, hb: &mut Handback) -> bool {
        let spec = self.spec;
        let vars = &spec.vars;
        let layer = read.layer;
        if let Some(inits) = layer.inits {
            // The layer of the initial states: one candidate each.
            let stopped = match self.admit(&inits[f as usize], f, 0, read, hb) {
                Ok(Admission::Stopped) => true,
                Ok(_) => false,
                Err(why) => {
                    hb.events.push(Event::Error {
                        f,
                        k: 0,
                        why,
                        state: Some(inits[f as usize].clone()),
                    });
                    true
                }
            };
            hb.gens.push((f, 1));
            return stopped;
        }
        let s = layer.parent(f);
        let mut env = read.ex.env(vars, s);
        // The state's fairness facts, read before `Next` is walked: per
        // instance, whether it is assumed here. Whether its step is enabled
        // here, and which of the state's edges take it, are read from the
        // edges, once they are known ([`Self::fairness_on`]).
        let facts = layer.facts.then(|| {
            let mut facts = StateFacts::default();
            if !self.assumed(s, &env, &mut facts, &mut hb.fair_errors) {
                return None;
            }
            Some(facts)
        });
        let facts = facts.flatten();
        let mut succs: Vec<State> = Vec::new();
        // The action of each, at its own place, where the steps are counted
        // by it.
        let mut by: Vec<Option<StepId>> = Vec::new();
        if let Err(st) = self
            .succ
            .enumerate_next(&spec.next, &mut env, &mut |a, action| {
                if action.is_some() {
                    by.resize(succs.len(), None);
                    by.push(action);
                }
                succs.push(a.clone());
                true
            })
        {
            hb.events.push(Event::Error {
                f,
                k: 0,
                why: format!("`Next`, from a state at depth {}: {}", layer.depth, st.0),
                state: None,
            });
            hb.gens.push((f, 0));
            return true;
        }
        if succs.is_empty() && layer.check_deadlock {
            hb.events.push(Event::Deadlock { f });
            hb.gens.push((f, 0));
            return true;
        }
        // The state's edges are the last of `targets`, from here on.
        let edges_from = hb.targets.len();
        let mut seen: nixie_tla::Set<(bool, u32, u32)> = nixie_tla::Set::default();
        let mut generated = 0u32;
        let mut stopped = false;
        self.ev_step.forget_calls();
        self.judged.steps.new_state();
        for (k, a) in succs.iter_mut().enumerate() {
            self.judged.steps.new_step();
            let k = u32::try_from(k).unwrap_or(u32::MAX);
            generated += 1;
            let action = by.get(k as usize).copied().flatten();
            if let Some(action) = action {
                // A state's successors come action by action, mostly.
                match hb.taken.last_mut() {
                    Some((g, i, n)) if (*g, *i) == (f, action) => *n += 1,
                    _ => hb.taken.push((f, action, 1)),
                }
            }
            // The action constraints and invariants read state `s`.
            let mut keep = true;
            for c in &spec.action_constraints {
                match holds(
                    &mut self.ev_step,
                    c,
                    &mut env,
                    Some(a),
                    &spec.var_set,
                    "an ACTION_CONSTRAINT",
                ) {
                    Ok(true) => {}
                    Ok(false) => {
                        keep = false;
                        break;
                    }
                    Err(why) => {
                        hb.events.push(Event::Error {
                            f,
                            k,
                            why,
                            state: None,
                        });
                        stopped = true;
                        break;
                    }
                }
            }
            if stopped {
                break;
            }
            if !keep {
                continue;
            }
            for (i, (name, inv)) in spec.action_invariants.iter().enumerate() {
                let i = self.numbers.actions + i;
                match holds_kept(
                    &mut self.ev_step,
                    (&self.checks, &mut self.judged, i),
                    inv,
                    &mut env,
                    Some(a),
                    &spec.var_set,
                    &format!("`{name}`"),
                ) {
                    Ok(true) => {}
                    Ok(false) => {
                        hb.events.push(Event::ActionInvariant {
                            f,
                            k,
                            name: name.clone(),
                            a: a.clone(),
                        });
                        stopped = true;
                        break;
                    }
                    Err(why) => {
                        hb.events.push(Event::Error {
                            f,
                            k,
                            why,
                            state: None,
                        });
                        stopped = true;
                        break;
                    }
                }
            }
            if stopped {
                break;
            }
            let admitted = self.admit(a, f, k, read, hb);
            if let Some(action) = action
                && matches!(
                    admitted,
                    Ok(Admission::Stopped | Admission::Edge(Target::Pending { .. })) | Err(_)
                )
            {
                hb.reached_by.push(((f, k), action));
            }
            let target = match admitted {
                Ok(Admission::Edge(t)) => t,
                Ok(Admission::Excluded) => continue,
                Ok(Admission::Stopped) => {
                    stopped = true;
                    break;
                }
                Err(why) => {
                    hb.events.push(Event::Error {
                        f,
                        k,
                        why,
                        state: Some(a.clone()),
                    });
                    stopped = true;
                    break;
                }
            };
            // The properties' `[A]_v` on this step: an edge of the graph,
            // its target in the model. A verdict is kept by the step's two
            // states' values of what the conjunct reads: the states of a
            // layer share them, and most steps settle as one before them.
            {
                let Handback {
                    step_memo,
                    cands,
                    events,
                    ..
                } = hb;
                // A state another thread offered has no row here: its own
                // is over that thread's table, and the step conjunct is
                // read without the memo.
                let step = match target {
                    Target::Known(t) => Some((s, t, false)),
                    Target::Pending { w, c } if w == self.w => Some((s, c, true)),
                    Target::Pending { .. } => None,
                };
                let rows = |(s, t, own): (u32, u32, bool)| {
                    [
                        read.ex.rows.row(s as usize),
                        if own {
                            cands.row(t)
                        } else {
                            read.ex.rows.row(t as usize)
                        },
                    ]
                };
                for (kk, sp) in spec.split.iter().enumerate() {
                    for (jj, p) in sp.steps.iter().enumerate() {
                        let slot = spec.property_step_slots[kk] + jj;
                        match self.step_holds(p, slot, &mut env, a, step, rows, step_memo) {
                            Ok(true) => {}
                            Ok(false) => {
                                events.push(Event::StepProperty {
                                    f,
                                    k,
                                    property: kk,
                                    target,
                                });
                                stopped = true;
                                break;
                            }
                            Err(why) => {
                                events.push(Event::Error {
                                    f,
                                    k,
                                    why,
                                    state: None,
                                });
                                stopped = true;
                                break;
                            }
                        }
                    }
                    if stopped {
                        break;
                    }
                }
            }
            if stopped {
                break;
            }
            if layer.want_out
                && seen.insert(match target {
                    Target::Known(t) => (true, 0, t),
                    Target::Pending { w, c } => (false, w, c),
                })
            {
                hb.targets.push(target);
            }
        }
        hb.gens.push((f, generated));
        if let Some(mut facts) = facts
            && !stopped
        {
            // The edges are the state's own only when the expansion ran to
            // its end; a stop leaves them, and their facts, unread.
            if layer.want_out {
                let targets = std::mem::take(&mut hb.targets);
                let edges = &targets[edges_from..];
                self.fairness_on(s, &env, edges, &mut facts, read.ex, &layer.offers, hb);
                hb.targets = targets;
            }
            hb.facts.push((s, facts));
        }
        if layer.want_out {
            // No state has 2^32 successors.
            hb.edges.push((f, (hb.targets.len() - edges_from) as u32));
        }
        if stopped {
            layer.stop_at(f);
        }
        stopped
    }

    /// A property's step conjunct on `step`, whose two states' rows `rows`
    /// reads: kept, from an earlier step of the layer whose states had the
    /// same values of what it reads. `step` is `None` for one to a state
    /// another thread offered, which has no row here to keep it by.
    fn step_holds<'r>(
        &mut self,
        p: &KeraRef,
        slot: usize,
        env: &mut State,
        next: &mut State,
        step: Option<(u32, u32, bool)>,
        rows: impl Fn((u32, u32, bool)) -> [&'r [u32]; 2],
        memo: &mut StepMemo,
    ) -> Result<bool, String> {
        let spec = self.spec;
        let kept_by = spec.step_reads[slot].as_deref().zip(step);
        if let Some((pos, step)) = kept_by
            && memo[slot].holds(step, pos, &rows)
        {
            return Ok(true);
        }
        let i = self.numbers.steps + slot;
        let b = holds_kept(
            &mut self.ev_step,
            (&self.checks, &mut self.judged, i),
            p,
            env,
            Some(next),
            &spec.var_set,
            &spec.step_names[slot],
        )?;
        // One that fails ends the thread's layer: only those that hold are
        // asked for again.
        if let Some((pos, step)) = kept_by
            && b
        {
            memo[slot].keep(step, pos, &rows);
        }
        Ok(b)
    }

    /// The state's own fairness assumptions: per instance, whether it
    /// holds here. `false` once a fact could not be read, which is recorded.
    fn assumed(
        &mut self,
        s: u32,
        env: &State,
        facts: &mut StateFacts,
        errors: &mut Vec<FairError>,
    ) -> bool {
        let spec = self.spec;
        for (i, inst) in spec.fairness.iter().enumerate() {
            let mut under = env.clone();
            for (name, value) in &inst.bindings {
                under.insert(name.clone(), value.clone());
            }
            let mut holds = true;
            for g in &inst.guards {
                let read = self.ev_fair.eval_in(g, &mut under, None, &spec.var_set);
                match read {
                    Ok(Value::Bool(b)) => holds &= b,
                    Ok(v) => {
                        errors.push(FairError {
                            s,
                            phase: 0,
                            edge: 0,
                            instance: i,
                            why: format!(
                                "`{}`: its domain membership evaluated to {v}, not a Boolean",
                                inst.rendered
                            ),
                        });
                        return false;
                    }
                    Err(e) => {
                        errors.push(FairError {
                            s,
                            phase: 0,
                            edge: 0,
                            instance: i,
                            why: format!(
                                "`{}`: its domain membership could not be evaluated: {e}",
                                inst.rendered
                            ),
                        });
                        return false;
                    }
                }
            }
            if holds {
                facts.assumed |= 1 << i;
            }
        }
        true
    }

    /// The state's fairness facts on its edges: per instance assumed in
    /// the state, whether its step is enabled here, and which of the edges
    /// take it.
    ///
    /// A step is taken on an edge exactly when the edge's target is a
    /// successor of the step from the state, and enabledness is the step
    /// having a successor at all. So the step's successors are enumerated
    /// as `ENABLED` enumerates them, each by its row, and an edge whose
    /// target is one of them is taken without a reading of the step: where
    /// evaluating the step on each edge cost a reading per instance, per
    /// edge.
    ///
    /// The enumeration goes one successor further than the state has
    /// edges, or until every edge is accounted for: an action of the
    /// specification has no successor that is not an edge, so each of its
    /// successors is matched to an edge, and one more than the edges tells
    /// a step with no further successor from one cut short. Past that, an
    /// edge the rows do not hold is read by evaluating the step on it, as
    /// every edge was.
    ///
    /// Enumeration before evaluation: a step read on an edge evaluates its
    /// every branch, where enumerating it stops each at its first failing
    /// guard – a step choosing among branches costs a walk per successor
    /// to enumerate, and all of them to read.
    #[allow(clippy::too_many_lines)]
    #[allow(clippy::too_many_arguments)]
    fn fairness_on(
        &mut self,
        s: u32,
        env: &State,
        edges: &[Target],
        facts: &mut StateFacts,
        ex: &Explored,
        offers: &Mutex<Offers>,
        hb: &mut Handback,
    ) {
        let spec = self.spec;
        let Handback {
            local,
            cands,
            fair_errors,
            ..
        } = hb;
        // `None` for a state another thread offered: its row is over that
        // thread's table, and one over this thread's would spell other
        // values at the local indices, so the rows do not match it. It is
        // read by evaluating the step on it.
        let me = self.w;
        let target_row = |target: &Target| -> Option<&[u32]> {
            match *target {
                Target::Known(t) => Some(ex.rows.row(t as usize)),
                Target::Pending { w, c } if w == me => Some(cands.row(c)),
                Target::Pending { .. } => None,
            }
        };
        // Per instance: the rows of its step's successors from the state,
        // and whether they decide every edge; and the state's environment
        // under its bindings, for an edge read by evaluation.
        let mut steps: Vec<(Vec<Vec<u32>>, bool)> = Vec::with_capacity(spec.fairness.len());
        let mut scoped: Vec<State> = Vec::with_capacity(spec.fairness.len());
        for (i, inst) in spec.fairness.iter().enumerate() {
            if facts.assumed >> i & 1 == 0 {
                steps.push((Vec::new(), true));
                scoped.push(State::default());
                continue;
            }
            let mut under = env.clone();
            for (name, value) in &inst.bindings {
                under.insert(name.clone(), value.clone());
            }
            let mut rows: Vec<Vec<u32>> = Vec::new();
            let mut why = None;
            // One more than the edges: the method's doc says why.
            let want = edges.len() + 1;
            let met = &mut self.met;
            let out = self
                .succ
                .enumerate(Mode::Action, &inst.step, &mut under, &mut |a, _| {
                    match row_of(&spec.vars, &ex.tables, local, met, a) {
                        Ok(Row { row, .. }) => {
                            // A successor reached by more branches than one is
                            // one successor.
                            if !rows.contains(&row) {
                                rows.push(row);
                            }
                        }
                        Err(e) => {
                            why = Some(e);
                            return false;
                        }
                    }
                    rows.len() < want
                        && edges
                            .iter()
                            .any(|t| target_row(t).is_none_or(|r| !rows.iter().any(|x| x == r)))
                });
            let complete = match (out, why) {
                (Ok(true), None) => true,
                (Ok(false), None) => false,
                (out, why) => {
                    // Why the enumeration stopped: a row that could not be
                    // read, or the walk's own refusal – as `ENABLED`'s.
                    let why = why.unwrap_or_else(|| match out {
                        Err(e) => format!("`ENABLED` of `{}`: {}", inst.rendered, e.0),
                        Ok(_) => format!("`ENABLED` of `{}` was stopped", inst.rendered),
                    });
                    fair_errors.push(FairError {
                        s,
                        phase: 0,
                        edge: 0,
                        instance: i,
                        why,
                    });
                    steps.push((Vec::new(), true));
                    scoped.push(State::default());
                    continue;
                }
            };
            if !rows.is_empty() {
                facts.enabled |= 1 << i;
            }
            steps.push((rows, complete));
            scoped.push(under);
        }
        for (j, target) in edges.iter().enumerate() {
            let row = target_row(target);
            for (i, inst) in spec.fairness.iter().enumerate() {
                if facts.assumed >> i & 1 == 0 {
                    facts.taken.push(false);
                    continue;
                }
                let (rows, complete) = &steps[i];
                let by_rows = row.is_some_and(|r| rows.iter().any(|x| x == r));
                // An edge the rows cannot hold – a state another thread
                // offered – is read whether or not they are complete: they
                // decide an edge by its row, and this one has none here.
                let taken = by_rows
                    || ((row.is_none() || !*complete)
                        && self.read_taken(
                            s,
                            j,
                            i,
                            inst,
                            row,
                            target,
                            ex,
                            local,
                            offers,
                            &mut scoped[i],
                            fair_errors,
                        ));
                facts.taken.push(taken);
            }
        }
    }

    /// An edge the enumerated rows did not hold, read by evaluating the
    /// instance's step on it: `false` where the step could not be read,
    /// which is recorded.
    #[allow(clippy::too_many_arguments)]
    fn read_taken(
        &mut self,
        s: u32,
        edge: usize,
        instance: usize,
        inst: &Instance,
        row: Option<&[u32]>,
        target: &Target,
        ex: &Explored,
        local: &[LocalTable],
        offers: &Mutex<Offers>,
        scoped: &mut State,
        errors: &mut Vec<FairError>,
    ) -> bool {
        let vars = &self.spec.vars;
        let mut next = match (row, *target) {
            (Some(row), _) => row_env(vars, &ex.tables, local, row),
            // The values the layer's offers hold the state by.
            (None, Target::Pending { w, c }) => {
                let offers = offers.lock().unwrap_or_else(|e| e.into_inner());
                offers
                    .by_ref
                    .get(&(w, c))
                    .map_or_else(State::default, |key| {
                        vars.iter()
                            .zip(key.iter())
                            .map(|(v, x)| (v.clone(), x.clone()))
                            .collect()
                    })
            }
            (None, Target::Known(_)) => State::default(),
        };
        let r = self.taken(inst, scoped, &mut next);
        match r {
            Ok(b) => b,
            Err(why) => {
                errors.push(FairError {
                    s,
                    phase: 1,
                    edge: u32::try_from(edge).unwrap_or(u32::MAX),
                    instance,
                    why,
                });
                false
            }
        }
    }

    /// Whether the instance's step is taken on the step from its scoped
    /// state to `next`, as a cycle step of the graph's search reads it.
    fn taken(
        &mut self,
        inst: &Instance,
        scoped: &mut State,
        next: &mut State,
    ) -> Result<bool, String> {
        match self
            .ev_fair
            .eval_in(&inst.step, scoped, Some(next), &self.spec.var_set)
        {
            Ok(Value::Bool(b)) => Ok(b),
            Ok(v) => Err(format!(
                "`{}`: its action evaluates to {v} on a cycle step, not a Boolean",
                inst.rendered
            )),
            Err(e) => Err(format!(
                "`{}`: its action could not be evaluated on a cycle step: {e}",
                inst.rendered
            )),
        }
    }

    /// The `k`-th successor of state `f` of the layer (an initial state,
    /// when the layer is the initial states' own).
    fn admit(
        &mut self,
        a: &State,
        f: u32,
        k: u32,
        read: &Read<'_>,
        hb: &mut Handback,
    ) -> Result<Admission, String> {
        let Row { row, hash } = self.row(read.ex, hb, a)?;
        // A row over a thread's own table is new; one over the search's
        // tables is looked up.
        let known = row
            .iter()
            .all(|&x| x & LOCAL == 0)
            .then(|| {
                // In memory, or on the disk and found again by the last
                // merge: the echo keeps it for this layer.
                read.ex
                    .index
                    .find(&read.ex.rows, &row)
                    .or_else(|| read.ex.echo_find(&row))
                    .map(Target::Known)
            })
            .flatten();
        // `NIXIE_TLA_DEBUG_ROWS=1`: a state taken for one the search, or
        // the layer, already holds is one by its values, not only by its
        // row: a row is spelled in value indices, and an index a value's
        // identity found must be the value's own.
        let debug_rows = super::debug_rows();
        if let Some(Target::Known(t)) = known
            && debug_rows
            && !same_values(&self.spec.vars, &read.ex.env(&self.spec.vars, t), a)
        {
            eprintln!(
                "NIXIE_TLA_DEBUG_ROWS: state {t} is taken as known where the successor's \
                 values differ from its"
            );
        }
        let target = match known {
            Some(t) => t,
            None => match hb.cands.find(&row) {
                Some(c) => Target::Pending { w: self.w, c },
                None => {
                    // Offered by another thread of the layer: the edge leads
                    // to its candidate, and this generation is recorded –
                    // the one-threaded search may have reached the state
                    // here first. With one thread there is no other to have
                    // offered it, and the key is not built.
                    if !read.layer.shared {
                        return self.fresh(a, f, k, Row { row, hash }, None, read, hb);
                    }
                    let key = values_key(&self.spec.vars, a, hash)?;
                    let offered = read
                        .layer
                        .offers
                        .lock()
                        .unwrap_or_else(|e| e.into_inner())
                        .by_values
                        .get(&key)
                        .copied();
                    match offered {
                        Some((w, c)) => {
                            if debug_rows {
                                let other = read
                                    .layer
                                    .offers
                                    .lock()
                                    .unwrap_or_else(|e| e.into_inner())
                                    .by_ref
                                    .get(&(w, c))
                                    .cloned();
                                if other.is_some_and(|o| {
                                    !self
                                        .spec
                                        .vars
                                        .iter()
                                        .zip(o.iter())
                                        .all(|(v, x)| a.get(v) == Some(x))
                                }) {
                                    eprintln!(
                                        "NIXIE_TLA_DEBUG_ROWS: an offer of the layer is taken \
                                         for this successor's where the two differ in their \
                                         values"
                                    );
                                }
                            }
                            hb.again.push((f, k, w, c));
                            Target::Pending { w, c }
                        }
                        None => {
                            return self.fresh(a, f, k, Row { row, hash }, Some(key), read, hb);
                        }
                    }
                }
            },
        };
        Ok(Admission::Edge(target))
    }

    /// The row of a complete assignment: each variable's value by its index
    /// in the search's table or, when the table does not hold it yet, in
    /// the thread's own.
    fn row(&mut self, ex: &Explored, hb: &mut Handback, a: &State) -> Result<Row, String> {
        row_of(&self.spec.vars, &ex.tables, &mut hb.local, &mut self.met, a)
    }
}

/// Whether two states hold the same value for every state variable.
fn same_values(vars: &[Name], a: &State, b: &State) -> bool {
    vars.iter().all(|v| a.get(v) == b.get(v))
}

/// The state a row spells: each variable's value from the search's tables
/// or the thread's own.
fn row_env(vars: &[Name], tables: &[Table], local: &[LocalTable], row: &[u32]) -> State {
    vars.iter()
        .zip(row)
        .zip(tables.iter().zip(local))
        .map(|((v, &x), (table, local))| (v.clone(), value_of(table, local, x)))
        .collect()
}

/// The value a row's entry names: the search's table's, or the thread's.
fn value_of(table: &Table, local: &LocalTable, x: u32) -> Value {
    if x & LOCAL == 0 {
        table.values.get(x).clone()
    } else {
        local.get(x & !LOCAL).clone()
    }
}

/// The values a thread numbered last, by their addresses: an action's
/// successors are given from what is kept of it, so the same allocation comes
/// back for state after state, and need not be read again to be told.
struct Met(Box<[Option<Seen>]>, Parts);

/// How many values a [`Met`] holds.
const MET: usize = 1 << 10;

struct Seen {
    /// Held, so that its address stays its own.
    value: Value,
    hash: u32,
    /// The variable it was a value of, and its index in the search's table,
    /// which stands: a table only grows.
    of: (usize, Option<u32>),
}

impl Default for Met {
    fn default() -> Self {
        Self((0..MET).map(|_| None).collect(), Parts::default())
    }
}

impl Met {
    /// The index of `x`, a value of the variable `v`, in the search's table
    /// of it, if it is there; and its hash.
    fn number(&mut self, v: usize, x: &Value, table: &Table) -> (Option<u32>, u32) {
        let find = |h| table.values.find(x, h);
        let Some(id @ Ident::At(_)) = Ident::of(x) else {
            let h = hash_value(x);
            return (find(h), h);
        };
        let slot = (id.hash64() >> 32) as usize % MET;
        let slot = &mut self.0[slot];
        match slot {
            Some(seen) if Ident::of(&seen.value) == Some(id) => {
                if seen.of.0 != v || seen.of.1.is_none() {
                    seen.of = (v, find(seen.hash));
                }
                // `NIXIE_TLA_DEBUG_ROWS=1`: the index is this variable's, and
                // the value's own.
                if super::debug_rows()
                    && (seen.hash != hash_value(x)
                        || seen.of.1.is_some_and(|i| table.values.get(i) != x))
                {
                    eprintln!("NIXIE_TLA_DEBUG_ROWS: a value met before is numbered as another");
                }
                (seen.of.1, seen.hash)
            }
            _ => {
                let hash = self.1.hash_value(x);
                let i = find(hash);
                *slot = Some(Seen {
                    value: x.clone(),
                    hash,
                    of: (v, i),
                });
                (i, hash)
            }
        }
    }
}

/// A state spelled in value indices.
struct Row {
    /// Each variable's: of the search's table, or [`LOCAL`] and of the
    /// thread's own.
    row: Vec<u32>,
    /// A hash that every thread of the layer has for the state: of the
    /// indices of the search's tables, and of a value they do not hold its
    /// hash.
    hash: u64,
}

/// The row of a complete assignment: each variable's value by its index in
/// the search's tables or, when they do not hold it yet, in the thread's
/// own.
fn row_of(
    vars: &[Name],
    tables: &[Table],
    local: &mut [LocalTable],
    met: &mut Met,
    a: &State,
) -> Result<Row, String> {
    let mut row = Vec::with_capacity(vars.len());
    let mut whole = nixie_tla::BuildHasher::default().build_hasher();
    for (at, (v, (table, local))) in vars.iter().zip(tables.iter().zip(local)).enumerate() {
        let Some(x) = a.get(v) else {
            return Err(format!(
                "internal: `{v}` missing from a complete assignment"
            ));
        };
        // Found by identity first: a successor's unchanged variable is
        // the very value the table holds.
        let id = if let Some(i) = table.by_ident(Ident::of(x).as_ref(), x) {
            whole.write_u64(u64::from(i));
            i
        } else {
            // Hashed once, for both tables, and for the search's again when
            // the merge hands it the value.
            let (known, h) = met.number(at, x, table);
            // The search's tables stand still for the layer, so what is a
            // number to one thread is one to all.
            whole.write_u64(known.map_or(u64::from(LOCAL) << 1 | u64::from(h), u64::from));
            if let Some(i) = known {
                i
            } else if let Some(i) = local.find(x, h) {
                LOCAL | i
            } else {
                let i = u32::try_from(local.len())
                    .ok()
                    .filter(|i| i & LOCAL == 0)
                    .ok_or("more than 2^31 values of one variable were found in one layer")?;
                local.push(x.clone(), h, i);
                LOCAL | i
            }
        };
        row.push(id);
    }
    Ok(Row {
        row,
        hash: whole.finish(),
    })
}

impl<'s> Thread<'s> {
    /// A state no thread has seen: constrained, checked, and offered.
    fn fresh(
        &mut self,
        a: &State,
        f: u32,
        k: u32,
        Row { row, hash }: Row,
        key: Option<Offer>,
        read: &Read<'_>,
        hb: &mut Handback,
    ) -> Result<Admission, String> {
        let spec = self.spec;
        let vars = &spec.vars;
        // Of the values the search holds, which `a`'s are equal to: what is
        // kept of an evaluation is found by the addresses of its inputs.
        let mut env = row_env(vars, &read.ex.tables, &hb.local, &row);
        self.ev.forget_calls();
        self.judged.state.new_state();
        // The disk may hold the state (`--disk`): its filter says so for
        // most states that moved and for a few that did not. Unchecked it
        // is offered, and the merge asks the disk: a state the disk holds
        // was checked when it was found, and one it does not hold is
        // checked by the merge, in the search's order. Checked here when
        // the disk certainly does not hold it: a row over a value of this
        // thread's own never moved.
        let deferred = row.iter().all(|&x| x & LOCAL == 0) && read.ex.may_be_on_disk(&row);
        // A deferred state's values are kept for the merge to check it by.
        let key = match key {
            Some(key) => Some(key),
            None if deferred => Some(values_key(vars, a, hash)?),
            None => None,
        };
        if !deferred {
            for c in &spec.state_constraints {
                if !holds(
                    &mut self.ev,
                    c,
                    &mut env,
                    None,
                    &spec.var_set,
                    "a CONSTRAINT",
                )? {
                    return Ok(Admission::Excluded);
                }
            }
        }
        // Offered before its invariants are read: a step property that
        // fails on the edge to it names it. To the layer as well as to this
        // thread: a thread that finds the state from here on takes its edge
        // here.
        let c = u32::try_from(hb.cands.at.len())
            .map_err(|_| "more than 2^32 states were offered in one layer".to_string())?;
        hb.cands.push(c, &row, (f, k));
        hb.unchecked.push(deferred);
        let mut first = true;
        if let Some(key) = key {
            let mut offers = read.layer.offers.lock().unwrap_or_else(|e| e.into_inner());
            // The first offer stands. Another thread may have offered the
            // state since `admit` looked, and its candidate be an edge's
            // target already: written over, a third thread that steps to the
            // state twice from one of its own would find one offer and then
            // the other, and record two edges for one.
            match offers.by_values.entry(key.clone()) {
                Entry::Occupied(_) => first = false,
                Entry::Vacant(at) => {
                    at.insert((self.w, c));
                }
            }
            // Kept the other way where a fairness clause's step will be
            // read on an edge to the state, and where the merge may have to
            // check the state itself.
            if read.layer.facts || deferred {
                offers.by_ref.insert((self.w, c), key.values);
            }
        }
        if deferred {
            return Ok(Admission::Edge(Target::Pending { w: self.w, c }));
        }
        if first {
            read.layer.found.fetch_add(1, Ordering::Relaxed);
        }
        for (kk, (name, inv)) in spec.invariants.iter().enumerate() {
            if read.layer.skipped[kk] {
                continue;
            }
            // The projection of the state onto what the invariant reads, as
            // the indices of the row; one that names a value of this
            // thread's own is no state's of the layers before.
            let pos = shared_reads(spec, kk);
            let Handback { memo, cands, .. } = &mut *hb;
            let own = |c: u32| cands.row(c);
            let kept = pos.is_some_and(|pos| {
                memo[kk].holds(&row, pos, own)
                    || pos.iter().all(|&p| row[p] & LOCAL == 0)
                        && read.memo[kk].holds(&row, pos, |i| read.ex.rows.row(i as usize))
            });
            let truth = kept
                || holds_kept(
                    &mut self.ev,
                    (&self.checks, &mut self.judged, kk),
                    inv,
                    &mut env,
                    None,
                    &spec.var_set,
                    &format!("`{name}`"),
                )?;
            if let Some(pos) = pos
                && truth
                && !kept
            {
                memo[kk].keep(c, pos, own);
            }
            if !truth {
                hb.events.push(Event::Invariant {
                    f,
                    k,
                    invariant: kk,
                    c,
                });
                return Ok(Admission::Stopped);
            }
        }
        let mut i = self.numbers.states;
        for (kk, sp) in spec.split.iter().enumerate() {
            for p in &sp.states {
                let kept = (&*self.checks, &mut self.judged, i);
                i += 1;
                if !holds_kept(
                    &mut self.ev,
                    kept,
                    p,
                    &mut env,
                    None,
                    &spec.var_set,
                    &sp.name,
                )? {
                    hb.events.push(Event::Stutter {
                        f,
                        k,
                        property: kk,
                        c,
                    });
                    return Ok(Admission::Stopped);
                }
            }
        }
        Ok(Admission::Edge(Target::Pending { w: self.w, c }))
    }
}

/// The verdict of an invariant's failure in the state the merge just found.
fn invariant_failed(spec: &Spec, kk: usize, states: Vec<State>) -> Verdict {
    Verdict::Invariant {
        name: spec.invariants[kk].0.clone(),
        trace: Trace { states },
    }
}

/// The values of an offered state, kept by the layer for the merge to
/// check: a candidate offered unchecked ([`Thread::fresh`]) and found to be
/// new.
fn deferred_env(layer: &Layer<'_>, w: usize, i: usize, vars: &[Name]) -> Result<State, String> {
    let key = layer
        .offers
        .lock()
        .unwrap_or_else(|e| e.into_inner())
        .by_ref
        .get(&(
            u32::try_from(w).map_err(|_| "more than 2^32 threads".to_string())?,
            u32::try_from(i)
                .map_err(|_| "more than 2^32 states were offered in one layer".to_string())?,
        ))
        .cloned()
        .ok_or_else(|| "internal: an unchecked candidate's values were not kept".to_string())?;
    Ok(vars
        .iter()
        .zip(key.iter())
        .map(|(v, x)| (v.clone(), x.clone()))
        .collect())
}

/// What a layer ended in.
enum Merged {
    /// Its states were found: the next frontier, in the order the
    /// one-threaded search would have reached them.
    Layer(Vec<u32>),
    /// The search ends here.
    Stop(Verdict),
}

/// Add to `stats` the steps the one-threaded search generated of a layer it
/// left at successor `stop.1` of state `stop.0`: every state before that one
/// whole, that one up to and with the successor, and none after it. By action
/// too: a state's are in the order of its successors.
fn count_steps(hands: &[Handback], stop: (u32, u32), stats: &mut Stats) {
    let (stop_f, stop_k) = stop;
    let of_stop = stop_k as usize + 1;
    for hb in hands {
        for &(f, g) in &hb.gens {
            if f < stop_f {
                stats.generated += g as usize;
            } else if f == stop_f {
                stats.generated += of_stop.min(g as usize);
            }
        }
        // One thread expands a state, so what is left of it is one thread's.
        let mut left = of_stop;
        for &(f, action, n) in &hb.taken {
            let mut n = n as usize;
            if f > stop_f {
                continue;
            }
            if f == stop_f {
                n = n.min(left);
                left -= n;
            }
            stats.counts[action as usize].1 += n;
        }
    }
}

/// An event, with the thread that found it.
type Found = (usize, (u32, u32), bool);

/// Take what the threads handed back, as the one-threaded search would
/// have found it. `whole` is the specification the search was handed, which
/// holds the properties' formulas where a thread's does not
/// ([`Spec::for_thread`]).
#[allow(clippy::too_many_lines)]
fn merge(
    whole: &Spec,
    main: &mut Thread<'_>,
    opts: &Options,
    stats: &mut Stats,
    ex: &mut Explored,
    memo: &mut Memo,
    facts: &mut Vec<StateFacts>,
    fair_errors: &mut Vec<FairError>,
    layer: &Layer<'_>,
    mut hands: Vec<Handback>,
) -> Result<Merged, String> {
    let spec = main.spec;
    let vars = &spec.vars;
    // ======== the first generation of each offered state ========
    // A thread that found a state another had offered took its edge to the
    // offer and recorded its generation. The one-threaded search reached
    // the state at the earliest generation of it in the layer, so the
    // candidate – and an event in it – take that one's key: its place in
    // the order, its parent.
    let mut first: nixie_tla::Map<(u32, u32), (u32, u32)> = nixie_tla::Map::default();
    for hb in &hands {
        for &(f, k, w, c) in &hb.again {
            let at = first.entry((w, c)).or_insert((f, k));
            *at = (*at).min((f, k));
        }
    }
    for (w, hb) in hands.iter_mut().enumerate() {
        let w = u32::try_from(w).unwrap_or(u32::MAX);
        for (i, cand) in hb.cands.at.iter_mut().enumerate() {
            let i = u32::try_from(i).unwrap_or(u32::MAX);
            if let Some(&at) = first.get(&(w, i)) {
                *cand = at.min(*cand);
            }
        }
        for e in &mut hb.events {
            if let Event::Invariant { f, k, c, .. } | Event::Stutter { f, k, c, .. } = e
                && let Some(&at) = first.get(&(w, *c))
                && at < (*f, *k)
            {
                *f = at.0;
                *k = at.1;
            }
        }
    }
    // ======== the event, and what it lets the layer keep ========
    let stop: Option<Found> = hands
        .iter()
        .enumerate()
        .flat_map(|(w, hb)| hb.events.iter().map(move |e| (w, e)))
        .min_by_key(|(_, e)| e.key())
        .map(|(w, e)| (w, e.key(), e.keeps_its_state()));
    let (stop_f, stop_k, keeps) = stop
        .as_ref()
        .map_or((u32::MAX, u32::MAX, true), |(_, key, k)| (key.0, key.1, *k));
    let within =
        |f: u32, k: u32| (f, k) < (stop_f, stop_k) || (keeps && (f, k) == (stop_f, stop_k));
    // ======== the new values, into the search's tables ========
    // Per thread, per variable: its own index, then the search's.
    let mut remaps: Vec<Vec<Vec<u32>>> = Vec::with_capacity(hands.len());
    for hb in &hands {
        let mut per_var = Vec::with_capacity(hb.local.len());
        for local in &hb.local {
            per_var.push(vec![0; local.len()]);
        }
        remaps.push(per_var);
    }
    for (w, hb) in hands.iter().enumerate() {
        for (v, (local, table)) in hb.local.iter().zip(ex.tables.iter_mut()).enumerate() {
            // In the order they were found: the order of the search's own
            // numbers. No identity finds one, or the thread's lookup had.
            let mut hashes = vec![0; local.len()];
            for (h, i) in local.hashes() {
                hashes[i as usize] = h;
            }
            for (i, h) in (0..).zip(hashes) {
                remaps[w][v][i as usize] = table.intern_hashed(local.get(i), h)?;
            }
        }
    }
    // ======== the rows over the search's tables, in the search's order ========
    let mut order: Vec<(u32, u32, u32, u32)> = Vec::new();
    for (w, hb) in hands.iter_mut().enumerate() {
        let w = u32::try_from(w).map_err(|_| "more than 2^32 threads".to_string())?;
        // The layer's own lookups are over: what they read goes before the
        // search's tables grow.
        hb.memo = Vec::new();
        hb.step_memo = Vec::new();
        hb.local = Vec::new();
        let remap = std::mem::take(&mut remaps[w as usize]);
        hb.cands.respell(|v, x| {
            if *x & LOCAL != 0 {
                *x = remap[v][(*x & !LOCAL) as usize];
            }
        });
        for (i, &(f, k)) in hb.cands.at.iter().enumerate() {
            let i = u32::try_from(i)
                .map_err(|_| "more than 2^32 states were offered in one layer".to_string())?;
            hb.final_id.push(u32::MAX);
            order.push((f, k, w, i));
        }
    }
    order.sort_unstable();
    // ======== the candidates the disk holds ========
    // A state moved to the disk (`--disk`) is in no index in memory, so a
    // thread took it for a candidate like any other; the disk is asked
    // about the layer's candidates at once, here – sorted by row, each run
    // merged against them in one pass – and a candidate the disk holds is
    // known, by the number the run gives it.
    let width = vars.len();
    let mut on_disk: Vec<Vec<Option<u32>>> = hands
        .iter()
        .map(|hb| vec![None; hb.cands.at.len()])
        .collect();
    if ex.disk.is_some() && width > 0 {
        let mut probes: Vec<disk::Probe<'_, (usize, usize)>> = hands
            .iter()
            .enumerate()
            .flat_map(|(w, hb)| {
                hb.cands
                    .rows()
                    .chunks_exact(width)
                    .enumerate()
                    .map(move |(i, row)| disk::Probe {
                        row,
                        found: None,
                        at: (w, i),
                    })
            })
            .collect();
        probes.sort_unstable_by(|a, b| a.row.cmp(b.row));
        ex.probe(&mut probes)?;
        for probe in &probes {
            on_disk[probe.at.0][probe.at.1] = probe.found;
        }
        // The next layer's threads find these again without a candidate.
        let again: Vec<(&[u32], u32)> = hands
            .iter()
            .zip(&on_disk)
            .flat_map(|(hb, found)| {
                hb.cands
                    .rows()
                    .chunks_exact(width)
                    .zip(found)
                    .filter_map(|(row, id)| id.map(|id| (row, id)))
            })
            .collect();
        ex.echo_again(again.into_iter());
    }
    // ======== the states, in order ========
    let mut deeper: Vec<u32> = Vec::new();
    let mut event_state: Option<u32> = None;
    // Where the last new state was found.
    let mut last_new: Option<(u32, u32)> = None;
    let mut evaluations = 0usize;
    let mut kept = 0usize;
    // The invariant the event says fails, and where.
    let failing = stop.as_ref().and_then(|(w, key, _)| {
        match hands[*w].events.iter().find(|e| e.key() == *key) {
            Some(Event::Invariant { invariant, .. }) => Some((*key, *invariant)),
            _ => None,
        }
    });
    let reached_by: nixie_tla::Map<(u32, u32), StepId> = hands
        .iter_mut()
        .flat_map(|hb| std::mem::take(&mut hb.reached_by))
        .collect();
    // A state offered unchecked and not on the disk (`--disk`): the filter
    // said the disk might hold it and was wrong. Checked by the merge as the
    // one-threaded search checked it as it found it, in the same order, so
    // that a violation is the least one and the counts are the search's.
    let mut deferred: Option<Verdict> = None;
    // Where it failed, as the threads' events are keyed: to count the
    // layer's successors up to it, as the one-threaded search did.
    let mut deferred_at: Option<(u32, u32)> = None;
    'states: for &(f, k, w, i) in &order {
        if !within(f, k) {
            break;
        }
        let hb = &mut hands[w as usize];
        let row = hb.cands.row(i);
        let unchecked = hb.unchecked[i as usize];
        let id = match on_disk[w as usize][i as usize].or_else(|| ex.index.find(&ex.rows, row)) {
            Some(t) => t,
            None => {
                let env = if unchecked {
                    Some(deferred_env(layer, w as usize, i as usize, vars)?)
                } else {
                    None
                };
                if let Some(env) = &env {
                    main.ev.forget_calls();
                    let mut env = env.clone();
                    for c in &spec.state_constraints {
                        if !holds(
                            &mut main.ev,
                            c,
                            &mut env,
                            None,
                            &spec.var_set,
                            "a CONSTRAINT",
                        )? {
                            // Outside a `CONSTRAINT`: not a state of the model.
                            hb.final_id[i as usize] = u32::MAX;
                            continue 'states;
                        }
                    }
                }
                if ex.rows.len() >= opts.max_states {
                    // What was found before the budget ends the search.
                    stats.states = ex.rows.len();
                    return Err(format!(
                        "the state space exceeds the budget of {} distinct states",
                        opts.max_states
                    ));
                }
                let id = u32::try_from(ex.rows.len())
                    .map_err(|_| "more than 2^32 states".to_string())?;
                ex.push(id, row, layer.parent(f));
                last_new = Some((f, k));
                if layer.inits.is_some() {
                    ex.initial.push(id);
                }
                deeper.push(id);
                if let Some(&action) = reached_by.get(&(f, k)) {
                    stats.counts[action as usize].0 += 1;
                }
                // The invariants' evaluations, as the one-threaded search
                // counted them: by the projections of the states it found,
                // in its order. A state that fails one ends the count there.
                for (kk, _) in spec.invariants.iter().enumerate() {
                    if layer.skipped[kk] {
                        continue;
                    }
                    let Some(pos) = shared_reads(spec, kk) else {
                        // Nothing to keep it by, or nothing to share it
                        // with: read on every fresh state.
                        evaluations += 1;
                        if let Some(env) = &env
                            && main.deferred_fails(kk, env)?
                        {
                            deferred = Some(invariant_failed(spec, kk, ex.path(vars, id)?));
                            deferred_at = Some((f, k));
                            break;
                        }
                        if failing == Some(((f, k), kk)) && spec.invariant_reads[kk].is_some() {
                            break;
                        }
                        continue;
                    };
                    let row_at = |i: u32| ex.rows.row(i as usize);
                    if memo[kk].holds(row, pos, row_at) {
                        kept += 1;
                        continue;
                    }
                    evaluations += 1;
                    if let Some(env) = &env
                        && main.deferred_fails(kk, env)?
                    {
                        deferred = Some(invariant_failed(spec, kk, ex.path(vars, id)?));
                        deferred_at = Some((f, k));
                        break;
                    }
                    if failing == Some(((f, k), kk)) {
                        break;
                    }
                    memo[kk].keep(id, pos, row_at);
                }
                if deferred.is_none()
                    && let Some(env) = &env
                {
                    main.ev.forget_calls();
                    for ((name, prop), sp) in spec.properties.iter().zip(&spec.split) {
                        for p in &sp.states {
                            if !holds(
                                &mut main.ev,
                                p,
                                &mut env.clone(),
                                None,
                                &spec.var_set,
                                &format!("`{name}`"),
                            )? {
                                deferred = Some(super::implied(
                                    whole,
                                    name,
                                    prop,
                                    ex.path(vars, id)?,
                                    false,
                                )?);
                                break;
                            }
                        }
                        if deferred.is_some() {
                            break;
                        }
                    }
                }
                if deferred.is_some() {
                    deferred_at = Some((f, k));
                    break 'states;
                }
                id
            }
        };
        hb.final_id[i as usize] = id;
        if stop.is_some() && keeps && (f, k) == (stop_f, stop_k) {
            event_state = Some(id);
        }
    }
    if let Some(v) = deferred {
        // The layer's successors, as the event path counts them: every state
        // before the one that found it whole, and that one up to the
        // successor that failed; the states after it, as that search left
        // them, count nothing.
        let (at_f, at_k) = deferred_at.unwrap_or((u32::MAX, 0));
        count_steps(&hands, (at_f, at_k), stats);
        if layer.inits.is_none() {
            stats.stopped = Some((layer.parent(at_f), true));
        }
        stats.states = ex.rows.len();
        stats.invariant_evaluations += evaluations;
        stats.invariant_memo_hits += kept;
        return Ok(Merged::Stop(v));
    }
    // ======== the edges ========
    if let Some(out) = ex.out.as_mut() {
        let mut list: Vec<u32> = Vec::new();
        for hb in &hands {
            let mut targets = &hb.targets[..];
            for (f, n) in &hb.edges {
                let (edges, rest) = targets.split_at(*n as usize);
                targets = rest;
                if *f > stop_f {
                    continue;
                }
                let s = layer.parent(*f);
                if s == u32::MAX {
                    continue;
                }
                // The list as the thread recorded it, whatever it names
                // twice: the state's fairness facts are laid out by it, and
                // `graph_facts` and `to_graph` each make one edge of a
                // repeat. A repeat dropped here moved every fact past it one
                // edge off.
                list.clear();
                list.extend(edges.iter().filter_map(|t| match *t {
                    Target::Known(t) => Some(t),
                    Target::Pending { w, c } => {
                        // No id only past the event that ends the search.
                        let id = hands[w as usize].final_id[c as usize];
                        (id != u32::MAX).then_some(id)
                    }
                }));
                out.set(s as usize, &list);
            }
        }
    }
    // ======== the fairness facts, each by its state ========
    if layer.want_out {
        facts.resize(ex.rows.len(), StateFacts::default());
        for hb in &mut hands {
            for (s, f) in hb.facts.drain(..) {
                facts[s as usize] = f;
            }
        }
    }
    // ======== the counters ========
    // The states up to the event's own were taken as the one-threaded
    // search took them, the event's own up to the event; the rest, by
    // whichever thread got them, are not counted. The event's own may have
    // been expanded past it: its thread found the state offered, with the
    // event left to the thread that had offered it.
    count_steps(&hands, (stop_f, stop_k), stats);
    stats.invariant_evaluations += evaluations;
    stats.invariant_memo_hits += kept;
    for hb in &mut hands {
        fair_errors.append(&mut hb.fair_errors);
    }
    // ======== the event ========
    if let Some((w, key, _)) = &stop {
        stats.states = ex.rows.len();
        if layer.inits.is_none() {
            stats.stopped = Some((layer.parent(key.0), last_new == Some(*key)));
        }
        let w = *w;
        let event = hands[w]
            .events
            .iter()
            .find(|e| e.key() == *key)
            .ok_or_else(|| "internal: an event was published and lost".to_string())?;
        let s = layer.parent(key.0);
        let verdict = match event {
            Event::Invariant { invariant, .. } => Verdict::Invariant {
                name: spec.invariants[*invariant].0.clone(),
                trace: Trace {
                    states: ex.path(vars, event_state.unwrap_or(s))?,
                },
            },
            Event::Stutter { property, .. } => {
                let (name, prop) = &whole.properties[*property];
                let states = ex.path(vars, event_state.unwrap_or(s))?;
                super::implied(whole, name, prop, states, false)?
            }
            Event::StepProperty {
                property, target, ..
            } => {
                let (name, prop) = &whole.properties[*property];
                let t = match *target {
                    Target::Known(t) => t,
                    Target::Pending { w: ow, c } => hands[ow as usize].final_id[c as usize],
                };
                let mut states = ex.path(vars, s)?;
                states.push(ex.state(vars, t)?);
                super::implied(whole, name, prop, states, true)?
            }
            Event::ActionInvariant { name, a, .. } => {
                let mut states = ex.path(vars, s)?;
                states.push(a.clone());
                Verdict::ActionInvariant {
                    name: name.clone(),
                    trace: Trace { states },
                }
            }
            Event::Deadlock { .. } => Verdict::Deadlock {
                trace: Trace {
                    states: ex.path(vars, s)?,
                },
            },
            Event::Error { why, state, .. } => {
                let mut states = if layer.inits.is_some() {
                    Vec::new()
                } else {
                    ex.path(vars, s)?
                };
                states.extend(state.clone());
                stats.failed = states;
                return Err(why.clone());
            }
        };
        return Ok(Merged::Stop(verdict));
    }
    if layer.inits.is_some() {
        if !deeper.is_empty() {
            stats.depth = 1;
        }
    } else if !deeper.is_empty() {
        stats.depth += 1;
    }
    Ok(Merged::Layer(deeper))
}

/// What the threads wait for.
enum Job<'a> {
    Idle,
    Layer(Arc<Layer<'a>>),
    Quit,
}

/// The threads of the search, woken per layer.
struct Pool<'a> {
    job: Mutex<Job<'a>>,
    go: Condvar,
    /// The threads still in the layer.
    active: Mutex<usize>,
    done: Condvar,
    /// Per thread: what it handed back from the layer.
    out: Vec<Mutex<Option<Handback>>>,
}

/// Quits the pool when dropped, whichever way the layer goes.
struct QuitOnDrop<'p, 'a> {
    pool: &'p Pool<'a>,
}

impl Drop for QuitOnDrop<'_, '_> {
    fn drop(&mut self) {
        let mut job = self.pool.job.lock().unwrap_or_else(|e| e.into_inner());
        *job = Job::Quit;
        self.pool.go.notify_all();
    }
}

/// Counted in the pool's active threads until dropped, a panic included.
struct Active<'p, 'a> {
    pool: &'p Pool<'a>,
}

impl Drop for Active<'_, '_> {
    fn drop(&mut self) {
        let mut active = self.pool.active.lock().unwrap_or_else(|e| e.into_inner());
        *active = active.saturating_sub(1);
        self.pool.done.notify_all();
    }
}

/// `ENABLED A`, wherever it is evaluated: one successor of `A` from the
/// state, by the same enumeration `Next` gets.
pub(super) fn enabled_oracle(spec: &Spec) -> nixie_tla::eval::EnabledOracle {
    let (vars, primes) = (Arc::clone(&spec.var_set), Arc::clone(&spec.primes));
    // The enumerator is kept from one asking to the next, for what it knows
    // of the terms; an `ENABLED` met inside another's walk has its own.
    let kept = std::cell::Cell::new(None);
    std::rc::Rc::new(move |a, env| {
        let mut succ = kept
            .take()
            .unwrap_or_else(|| Gen::for_enabled(Arc::clone(&vars), Arc::clone(&primes)));
        let mut env = env.clone();
        let mut found = false;
        let before = succ.work();
        succ.enumerate(Mode::Action, a, &mut env, &mut |_, _| {
            found = true;
            false
        })
        .map_err(|s| format!("`ENABLED`: {}", s.0))?;
        let work = succ.work() - before;
        // One a refusal stopped part way is not kept.
        kept.set(Some(succ));
        Ok((found, work))
    })
}

/// One thread of the pool, from its waking to `Quit`: it takes states of
/// each layer in turn, over the terms the calling thread lowered.
fn pool_thread<'a>(
    w: usize,
    pool: &Pool<'a>,
    ex: &RwLock<Explored>,
    memo: &RwLock<Memo>,
    whole: &Spec,
    kept: Arc<SharedMemo>,
    memory: Option<&Memory>,
    counting: bool,
    checks: Arc<Kept>,
) {
    let _memo = nixie_tla::memo::MemoScope::enter(kept);
    let spec = whole.for_thread();
    // The scopes the calling thread enters in `check`: each thread has its
    // own, a thread-local being what an evaluator reads.
    let _recursive = nixie_tla::RecursiveScope::enter(Arc::clone(&spec.recursive));
    let _enabled = nixie_tla::EnabledScope::enter(enabled_oracle(&spec));
    let number = u32::try_from(w).unwrap_or(u32::MAX) + 1;
    let mut thread = Thread::new(&spec, number, counting, checks);
    // The last layer this thread took. A layer it has already taken is
    // still published until the calling thread has collected it: left alone.
    let mut taken = 0u64;
    loop {
        let layer = {
            let mut job = pool.job.lock().unwrap_or_else(|e| e.into_inner());
            loop {
                match &*job {
                    Job::Quit => return,
                    Job::Idle => {
                        job = pool.go.wait(job).unwrap_or_else(|e| e.into_inner());
                    }
                    Job::Layer(l) => {
                        if l.epoch <= taken {
                            job = pool.go.wait(job).unwrap_or_else(|e| e.into_inner());
                            continue;
                        }
                        taken = l.epoch;
                        break Arc::clone(l);
                    }
                }
            }
        };
        let _active = Active { pool };
        let mut hb = Handback::new(
            thread.spec.vars.len(),
            thread.spec.invariants.len(),
            thread.spec.step_reads.len(),
        );
        {
            let ex = ex.read().unwrap_or_else(|e| e.into_inner());
            let memo = memo.read().unwrap_or_else(|e| e.into_inner());
            let read = Read {
                ex: &ex,
                memo: &memo,
                layer: &layer,
                memory,
            };
            thread.run(&read, &mut hb);
        }
        *pool.out[w].lock().unwrap_or_else(|e| e.into_inner()) = Some(hb);
    }
}

/// Run one layer: on the calling thread alone when it is small, else on
/// every thread. The calling thread is one of them.
#[allow(clippy::too_many_arguments)]
fn layer_of<'a>(
    whole: &Spec,
    main: &mut Thread<'_>,
    opts: &Options,
    stats: &mut Stats,
    ex: &RwLock<Explored>,
    memo: &RwLock<Memo>,
    facts: &mut Vec<StateFacts>,
    fair_errors: &mut Vec<FairError>,
    layer: Arc<Layer<'a>>,
    pool: Option<&Pool<'a>>,
    memory: Option<&Memory>,
) -> Result<Merged, String> {
    let handback = || {
        Handback::new(
            main.spec.vars.len(),
            main.spec.invariants.len(),
            main.spec.step_reads.len(),
        )
    };
    let mut hands = Vec::new();
    let parallel = pool.is_some() && layer.len() >= opts.small_layer;
    stats.shared_layers += usize::from(parallel);
    if let (Some(pool), true) = (pool, parallel) {
        {
            let mut active = pool.active.lock().unwrap_or_else(|e| e.into_inner());
            *active = opts.workers - 1;
        }
        {
            let mut job = pool.job.lock().unwrap_or_else(|e| e.into_inner());
            *job = Job::Layer(Arc::clone(&layer));
        }
        pool.go.notify_all();
    }
    let mut mine = handback();
    {
        let ex = ex.read().unwrap_or_else(|e| e.into_inner());
        let memo = memo.read().unwrap_or_else(|e| e.into_inner());
        let read = Read {
            ex: &ex,
            memo: &memo,
            layer: &layer,
            memory,
        };
        main.run(&read, &mut mine);
    }
    hands.push(mine);
    if let (Some(pool), true) = (pool, parallel) {
        {
            let mut active = pool.active.lock().unwrap_or_else(|e| e.into_inner());
            while *active > 0 {
                active = pool.done.wait(active).unwrap_or_else(|e| e.into_inner());
            }
        }
        {
            let mut job = pool.job.lock().unwrap_or_else(|e| e.into_inner());
            *job = Job::Idle;
        }
        for slot in &pool.out {
            hands.push(
                slot.lock()
                    .unwrap_or_else(|e| e.into_inner())
                    .take()
                    .ok_or_else(|| "a search thread did not come back from a layer".to_string())?,
            );
        }
    }
    // The memory limit within the layer: a thread found it, every thread
    // left the rest, and nothing of the layer is kept – its candidates were
    // not found in the order the search reports them.
    if let Some(m) = memory
        && layer.halted.load(Ordering::Relaxed)
    {
        stats.states = ex.read().unwrap_or_else(|e| e.into_inner()).rows.len();
        return Err(m.reason(
            layer
                .base
                .saturating_add(layer.held.load(Ordering::Relaxed)),
            &format!("within the layer at depth {}", layer.depth),
        ));
    }
    let mut ex = ex.write().unwrap_or_else(|e| e.into_inner());
    let mut memo = memo.write().unwrap_or_else(|e| e.into_inner());
    merge(
        whole,
        main,
        opts,
        stats,
        &mut ex,
        &mut memo,
        facts,
        fair_errors,
        &layer,
        hands,
    )
}

impl Disk {
    /// A test's disk: every row held, when the options say so.
    #[cfg(test)]
    fn pretending(self, opts: &Options) -> Self {
        if opts.pretend_spilled {
            self.with_always_held()
        } else {
            self
        }
    }

    #[cfg(not(test))]
    fn pretending(self, _opts: &Options) -> Self {
        self
    }
}

/// How the search ended.
pub(super) enum End {
    /// Every state was found: the search's record, boxed that the verdict
    /// beside it stay small, and the graph's fairness facts where the
    /// threads read them (`None`: the pass over the graph reads them).
    Done(Box<Explored>, Option<Vec<Facts>>),
    /// A violation.
    Verdict(Verdict),
}

/// How many states a thread takes at a time: enough of them that the
/// taking is not the work, few enough that the layer stays balanced.
fn chunk(n: usize, workers: usize) -> usize {
    (n / (workers * 16)).clamp(1, 256)
}

/// The breadth-first search, on `opts.workers` threads.
pub(super) fn run(
    spec: &Spec,
    opts: &Options,
    stats: &mut Stats,
    inits: &[State],
    want_graph: bool,
    gate: Option<(usize, &mut dyn FnMut(&Spec) -> Vec<Proved>)>,
    memory: Option<&Memory>,
) -> Result<End, String> {
    let vars = &spec.vars;
    // The disk (`--disk`): the states found earliest move there when the
    // memory limit is reached, or as `--disk-after-states` counts. A
    // directory the run cannot make is refused before the first state.
    let disk = match (
        &opts.disk,
        opts.max_memory.is_some() || opts.disk_after_states.is_some(),
    ) {
        (Some(dir), true) => Explored::boxed(
            Disk::new(dir, vars.len())
                .map_err(|e| format!("the disk cannot be used: {e} ({})", dir.display()))?
                .pretending(opts),
        ),
        _ => None,
    };
    let ex = RwLock::new(Explored::new(vars.len(), want_graph, disk));
    let memo = RwLock::new(
        spec.invariants
            .iter()
            .map(|_| Projections::default())
            .collect::<Memo>(),
    );
    let mut facts: Vec<StateFacts> = Vec::new();
    let mut fair_errors: Vec<FairError> = Vec::new();
    // What the memoised subterms were evaluated to, for every thread.
    let kept = Arc::new(SharedMemo::default());
    let _memo = nixie_tla::memo::MemoScope::enter(Arc::clone(&kept));
    let counting = !stats.counts.is_empty();
    // The checks that held, by what each evaluation read, likewise.
    let checks = Arc::new(Kept::new(Numbers::of(spec).len, opts.max_memory));
    let mut main = Thread::new(spec, 0, counting, Arc::clone(&checks));
    main.beat = Beat::of(opts);
    // The threads, woken per layer. Their state outlives the scope they run
    // in, as what they borrow must.
    let pool = Pool {
        job: Mutex::new(Job::Idle),
        go: Condvar::new(),
        active: Mutex::new(0),
        done: Condvar::new(),
        out: (0..opts.workers.saturating_sub(1))
            .map(|_| Mutex::new(None))
            .collect(),
    };
    let threads = (opts.workers > 1).then_some(&pool);
    // The memory limit's first reading: the search's tables as they are
    // before the first state. What the threads and the evaluators build
    // from here on is the process's growth, which the resident size reads.
    if let Some(m) = memory {
        let held = ex.read().unwrap_or_else(|e| e.into_inner()).held()
            + memo_bytes(&memo.read().unwrap_or_else(|e| e.into_inner()));
        m.baseline(held);
    }
    let stopped = std::thread::scope(|scope| -> Result<Option<Verdict>, String> {
        // Whichever way the layers end, the threads are told to go before
        // the scope joins them: the guard lives as long as the scope.
        let _quit = threads.map(|p| QuitOnDrop { pool: p });
        if let Some(p) = threads {
            let (ex, memo) = (&ex, &memo);
            for w in 0..opts.workers - 1 {
                let (kept, checks) = (Arc::clone(&kept), Arc::clone(&checks));
                scope.spawn(move || {
                    pool_thread(w, p, ex, memo, spec, kept, memory, counting, checks)
                });
            }
        }
        let mut frontier: Arc<[u32]> = Arc::from(Vec::new());
        match layers(
            spec,
            &mut main,
            opts,
            stats,
            &ex,
            &memo,
            &mut facts,
            &mut fair_errors,
            inits,
            want_graph,
            threads,
            gate,
            &mut frontier,
            memory,
        )? {
            Merged::Layer(_) => Ok(None),
            Merged::Stop(v) => Ok(Some(v)),
        }
    });
    let ex = ex.into_inner().unwrap_or_else(|e| e.into_inner());
    drop(memo);
    stats.disk_bytes = ex.disk_bytes();
    if opts.shape {
        stats.shape = Some(super::shape(&ex, stats.stopped)?);
    }
    if let Some(v) = stopped? {
        return Ok(End::Verdict(v));
    }
    stats.states = ex.rows.len();
    // A fairness fact that could not be read is the pass's own refusal,
    // reported as the pass would have: the least state, and in it the first.
    if let Some(e) = fair_errors
        .iter()
        .min_by_key(|e| (e.s, e.phase, e.edge, e.instance))
    {
        return Err(e.why.clone());
    }
    let facts = if !want_graph {
        None
    } else if spec.fairness.is_empty() {
        Some(Vec::new())
    } else if spec.fairness.len() > MAX_INSTANCES {
        None
    } else {
        Some(graph_facts(&spec.fairness, &ex, facts))
    };
    Ok(End::Done(Box::new(ex), facts))
}

/// The graph's fairness facts from what the threads read, each edge by the
/// id `to_graph` gives it: a state's successors in the order recorded, then
/// its stuttering step, where no successor is the state itself.
fn graph_facts(instances: &[Instance], ex: &Explored, facts: Vec<StateFacts>) -> Vec<Facts> {
    let n = ex.rows.len();
    let list = |s: usize| ex.out.as_ref().map_or(&[][..], |out| out.list(s));
    let n_instances = instances.len();
    // The graph's edges, as `to_graph` makes them of the record: a target a
    // state's successors name twice is one edge, and the
    // state's stuttering step one more where no successor is the state.
    // The threads name no successor twice since the first offer of a state
    // stands (`Thread::fresh`); when the last one did, two threads offered
    // one state – the lookup in `Thread::admit` and the insert are not one
    // step, the constraints' check sits between them – a third found both,
    // and the merge mapped them to one id. Indexed by the entries as they stand,
    // every `taken` fact past the first of those was read one edge off, and
    // the graph search took lassos for fair that were not: a kernel model's
    // `CallerKeys`, `Unknown` at twenty threads where one thread proves it.
    let mut per: Vec<Facts> = instances
        .iter()
        .map(|i| Facts {
            kind: i.kind,
            assumed: Bits::zeros(n),
            enabled: Bits::zeros(n),
            taken: Bits::default(),
        })
        .collect();
    for (s, f) in facts.into_iter().enumerate().take(n) {
        let ts = list(s);
        // The facts are by the list's own places: a list of another length
        // would give an edge its neighbour's fact, and a lasso that is fair
        // could be passed over as one that is not.
        assert_eq!(
            f.taken.len(),
            ts.len() * n_instances,
            "state {s}: the fairness facts are not of its recorded edges"
        );
        for (i, p) in per.iter_mut().enumerate() {
            if f.assumed >> i & 1 == 1 {
                p.assumed.set(s);
            }
            if f.enabled >> i & 1 == 1 {
                p.enabled.set(s);
            }
        }
        // The thread read the fact at the successor's own place among the
        // state's edges, the repeat included.
        for at in first_occurrences(ts) {
            for (i, p) in per.iter_mut().enumerate() {
                p.taken.push(p.enabled[s] && f.taken[at * n_instances + i]);
            }
        }
        // The stuttering step's edge, where no successor is the state.
        if !ts.contains(&(s as u32)) {
            for p in &mut per {
                p.taken.push(false);
            }
        }
    }
    per
}

/// Where each distinct target of `ts` first stands, in order.
fn first_occurrences(ts: &[u32]) -> Vec<usize> {
    let mut seen = nixie_tla::Set::default();
    ts.iter()
        .enumerate()
        .filter(|(_, t)| seen.insert(**t))
        .map(|(j, _)| j)
        .collect()
}

/// The layers, from the initial states on, until a layer ends the search
/// or the frontier is empty.
#[allow(clippy::too_many_arguments)]
fn layers<'a>(
    whole: &Spec,
    main: &mut Thread<'_>,
    opts: &Options,
    stats: &mut Stats,
    ex: &RwLock<Explored>,
    memo: &RwLock<Memo>,
    facts: &mut Vec<StateFacts>,
    fair_errors: &mut Vec<FairError>,
    inits: &'a [State],
    want_graph: bool,
    pool: Option<&Pool<'a>>,
    mut gate: Option<(usize, &mut dyn FnMut(&Spec) -> Vec<Proved>)>,
    frontier: &mut Arc<[u32]>,
    memory: Option<&Memory>,
) -> Result<Merged, String> {
    let mut inits_layer = true;
    let mut epochs = 0u64;
    // The solver's gate ([`super::check_inductively`]): asked once, when
    // the search has shown itself long; the invariants it proves are not
    // checked from that layer on, as the one-threaded loop did not check
    // them from that state on.
    let mut asked = false;
    let mut skipped = vec![false; main.spec.invariants.len()];
    loop {
        let rows = ex.read().unwrap_or_else(|e| e.into_inner()).rows.len();
        // What the search's tables hold as the layer begins, for the
        // memory limit within it.
        let held_at_start = memory.map_or(0, |_| {
            let ex = ex.read().unwrap_or_else(|e| e.into_inner());
            let memo = memo.read().unwrap_or_else(|e| e.into_inner());
            ex.held() + memo_bytes(&memo) + main.checks.memory()
        });
        if let Some((at, ask)) = gate.as_mut()
            && !asked
            && rows >= *at
        {
            asked = true;
            stats.induction_at = Some(rows);
            for p in ask(main.spec) {
                if let Some(k) = main.spec.invariants.iter().position(|(n, _)| *n == p.name) {
                    skipped[k] = true;
                }
            }
        }
        let n = if inits_layer {
            inits.len()
        } else {
            frontier.len()
        };
        epochs += 1;
        let layer = Arc::new(Layer {
            epoch: epochs,
            frontier: Arc::clone(frontier),
            inits: inits_layer.then_some(inits),
            next: AtomicUsize::new(0),
            stop_at: AtomicUsize::new(usize::MAX),
            chunk: chunk(n, opts.workers),
            depth: stats.depth,
            check_deadlock: opts.check_deadlock,
            want_out: want_graph,
            facts: want_graph
                && !main.spec.fairness.is_empty()
                && main.spec.fairness.len() <= MAX_INSTANCES,
            skipped: skipped.clone(),
            shared: opts.workers > 1,
            offers: Mutex::new(Offers::default()),
            held: AtomicUsize::new(0),
            offers_counted: AtomicUsize::new(0),
            halted: AtomicBool::new(false),
            since: memory.and_then(Memory::resident),
            base: held_at_start,
            room: opts.max_states.saturating_sub(rows),
            found: AtomicUsize::new(0),
        });
        match layer_of(
            whole,
            main,
            opts,
            stats,
            ex,
            memo,
            facts,
            fair_errors,
            layer,
            pool,
            memory,
        )? {
            Merged::Layer(deeper) => {
                // Between the layers: the memory limit read with the
                // layer's work gone, and the earliest states moved to the
                // disk. The frontier's first state is kept in memory: the
                // next layer reads its row.
                super::between_layers(
                    main.spec,
                    opts,
                    stats,
                    ex,
                    memo,
                    memory,
                    main.checks.memory(),
                    deeper.first().copied(),
                    stats.depth,
                )?;
                *frontier = Arc::from(deeper);
                if frontier.is_empty() {
                    return Ok(Merged::Layer(Vec::new()));
                }
                inits_layer = false;
            }
            Merged::Stop(v) => return Ok(Merged::Stop(v)),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::compact::Lists;
    use crate::fairness::Kind;
    use nixie_tla::kera::Kera;

    /// A value of its own allocation.
    fn pair(a: i128, b: i128) -> Value {
        Value::tuple(vec![Value::Int(a), Value::Int(b)])
    }

    /// A value met before is numbered by the table asked, not by the one it
    /// was met in, and found once a table has come to hold it.
    #[test]
    fn a_value_met_before_is_numbered_as_the_table_has_it() {
        let mut tables = [Table::default(), Table::default()];
        let (x, y) = (pair(1, 2), pair(3, 4));
        tables[0].intern(&y).expect("room");
        assert_eq!(tables[0].intern(&x), Ok(1));
        assert_eq!(tables[1].intern(&x), Ok(0));
        let mut met = Met::default();
        // Another allocation, which no table knows by its address.
        let z = pair(1, 2);
        for _ in 0..2 {
            for (v, i) in [(0, 1), (1, 0), (1, 0), (0, 1)] {
                assert_eq!(met.number(v, &z, &tables[v]), (Some(i), hash_value(&z)));
            }
        }
        let new = pair(5, 6);
        for _ in 0..2 {
            assert_eq!(met.number(1, &new, &tables[1]), (None, hash_value(&new)));
        }
        tables[1].intern(&pair(5, 6)).expect("room");
        assert_eq!(met.number(1, &new, &tables[1]).0, Some(1));
        // More values than there are places for: each is still its own.
        let many: Vec<Value> = (0..3 * MET as i128).map(|i| pair(i, 7)).collect();
        for x in &many {
            tables[0].intern(x).expect("room");
        }
        let copies: Vec<Value> = (0..3 * MET as i128).map(|i| pair(i, 7)).collect();
        for x in copies.iter().chain(&copies) {
            let i = met.number(0, x, &tables[0]).0.expect("held");
            assert_eq!(tables[0].values.get(i), x);
        }
    }

    /// Two threads spell one state by numbers of their own, and find each
    /// other's offer of it; and a state that differs in one value is another.
    #[test]
    fn a_row_has_one_hash_on_every_thread() {
        let vars = [Name::from("a"), Name::from("b")];
        let state = |a: &Value, b: &Value| -> State {
            vars.iter().cloned().zip([a.clone(), b.clone()]).collect()
        };
        let mut tables = [Table::default(), Table::default()];
        tables[0].intern(&pair(0, 0)).expect("room");
        let row = |local: &mut [LocalTable], a: &State| {
            row_of(&vars, &tables, local, &mut Met::default(), a).expect("a row")
        };
        let new = || [LocalTable::default(), LocalTable::default()];
        let (mut one, mut two) = (new(), new());
        // The second thread has numbered another value first.
        row(&mut two, &state(&pair(0, 0), &pair(8, 8)));
        let a = row(&mut one, &state(&pair(0, 0), &pair(1, 1)));
        let b = row(&mut two, &state(&pair(0, 0), &pair(1, 1)));
        assert_ne!(a.row, b.row);
        assert_eq!(a.hash, b.hash);
        for other in [
            state(&pair(0, 0), &pair(1, 2)),
            state(&pair(1, 1), &pair(0, 0)),
            state(&pair(1, 1), &pair(1, 1)),
        ] {
            assert_ne!(row(&mut one, &other).hash, a.hash);
        }
    }

    /// A successor a state's record names twice – two threads offered one
    /// state, and the merge mapped both offers to one id – is one edge of the
    /// graph, and the facts of the edges after it stay where they belong.
    /// Indexed by the entries as they stood, every `taken` past the repeat
    /// was read one edge off, and the graph search took lassos for fair that
    /// were not: a kernel model's `CallerKeys`, `Unknown` at twenty threads where one
    /// thread proves it.
    #[test]
    fn a_successor_named_twice_is_one_edge_of_the_facts() {
        let inst = Instance {
            kind: Kind::Weak,
            rendered: String::new(),
            bindings: Vec::new(),
            guards: Vec::new(),
            action: Kera::Bool(true).rc(),
            subscript: Kera::Bool(true).rc(),
            step: Kera::Bool(true).rc(),
        };
        // State 0 names 1 twice; state 2 names itself, so no stuttering
        // edge is added beside it.
        let mut ex = Explored::new(0, true, None);
        for _ in 0..3 {
            ex.rows.push(&[]);
        }
        let mut out = Lists::default();
        for (s, ts) in [&[1, 2, 1][..], &[0], &[2]].into_iter().enumerate() {
            out.push_empty();
            out.set(s, ts);
        }
        ex.out = Some(out);
        let facts = vec![
            StateFacts {
                assumed: 1,
                enabled: 1,
                taken: Bits::from_iter([false, true, false]),
            },
            StateFacts {
                assumed: 1,
                enabled: 1,
                taken: Bits::from_iter([true]),
            },
            StateFacts {
                taken: Bits::from_iter([false]),
                ..StateFacts::default()
            },
        ];
        let per: Vec<Facts> = graph_facts(&[inst], &ex, facts);
        // 0 -> 1, 0 -> 2, 0 -> 0; 1 -> 0, 1 -> 1; 2 -> 2.
        assert_eq!(per.len(), 1);
        let marks = [false, true, false, true, false, false];
        assert_eq!(per[0].taken, Bits::from_iter(marks));
    }

    /// `src` under `Init`, `Next` and the fairness of `Spec`.
    fn prepared(src: &str) -> super::Spec {
        let spec = nixie_tla_syntax::LoadedSpec::single(
            nixie_tla_syntax::parse_file(src).expect("parses"),
        );
        let config = nixie_tla_syntax::parse_config("SPECIFICATION Spec\n").expect("parses");
        let root = spec.root_module().expect("a root module");
        let form = nixie_tla_syntax::safety_form_under(
            &spec,
            root,
            &nixie_tla_syntax::check_spec(&spec),
            "Spec",
            &|_| None,
        )
        .expect("decomposes");
        let roles = crate::roles::SpecRoles {
            init: form.init.clone(),
            next: form.next.clone(),
            inv: &[],
            constraints: &[],
            subscript: None,
        };
        // The fairness is lowered where a property is there to assume it.
        let properties = ["Live".to_string()];
        super::Spec::prepare(
            &spec,
            root,
            &roles,
            &[],
            &properties,
            &form.fairness,
            &config,
        )
        .unwrap_or_else(|e| panic!("prepares: {e}"))
    }

    /// Two threads offer one state, each having looked before the other's
    /// offer, and a third steps to it twice from one state, before the second
    /// offer and after it: one edge, and every fairness fact its own edge's.
    ///
    /// The second offer took the first's place, the third thread recorded two
    /// edges, and each of the two repairs of the facts past them undid the
    /// other: the merge dropped the repeat from the list and not from the
    /// facts, and `graph_facts` looked for it in the list. `CallerKeys` of
    /// a kernel model was `Unknown` at twenty threads, on some runs. The threads are
    /// driven by hand here, in the order that lost.
    #[test]
    fn a_state_two_threads_offer_is_one_edge_and_the_facts_stay_on_theirs() {
        let spec = prepared(
            r"---- MODULE T ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
A == x = 0 /\ x' = 2
Next == (x = 0 /\ x' = 1) \/ A \/ (x = 0 /\ x' = 3)
Spec == Init /\ [][Next]_x /\ WF_x(A)
Live == <>(x = 2)
====",
        );
        let at = |x: i128| -> State { [(Name::from("x"), Value::Int(x))].into_iter().collect() };
        for repeated in [false, true] {
            let mut ex = Explored::new(1, true, None);
            let row = ex.row(&spec.vars, &at(0)).expect("a row");
            ex.push(0, &row, u32::MAX);
            ex.initial.push(0);
            let mut memo: Memo = Vec::new();
            let layer = Layer {
                frontier: Arc::from([0]),
                inits: None,
                epoch: 1,
                next: AtomicUsize::new(0),
                stop_at: AtomicUsize::new(usize::MAX),
                chunk: 1,
                depth: 1,
                check_deadlock: false,
                want_out: true,
                facts: true,
                shared: true,
                offers: Mutex::default(),
                skipped: Vec::new(),
                held: AtomicUsize::new(0),
                offers_counted: AtomicUsize::new(0),
                halted: AtomicBool::new(false),
                since: None,
                base: 0,
                room: usize::MAX,
                found: AtomicUsize::new(0),
            };
            let checks = Arc::new(Kept::new(Numbers::of(&spec).len, None));
            let mut threads: Vec<Thread<'_>> = (0..3)
                .map(|w| Thread::new(&spec, w, false, Arc::clone(&checks)))
                .collect();
            let mut hands: Vec<Handback> = (0..3).map(|_| Handback::new(1, 0, 0)).collect();
            {
                let read = Read {
                    ex: &ex,
                    memo: &memo,
                    layer: &layer,
                    memory: None,
                };
                let edge = |a: Result<Admission, String>| match a {
                    Ok(Admission::Edge(t)) => t,
                    _ => panic!("an edge"),
                };
                // What `admit` does once its lookup has found no offer.
                let offer = |t: &mut Thread<'_>, hb: &mut Handback| {
                    let a = at(1);
                    let row = t.row(&ex, hb, &a).expect("a row");
                    let key = values_key(&spec.vars, &a, row.hash).expect("a key");
                    edge(t.fresh(&a, 0, 0, row, Some(key), &read, hb));
                };
                let (third, others) = threads.split_last_mut().expect("three");
                let (hb, by) = hands.split_last_mut().expect("three");
                offer(&mut others[0], &mut by[0]);
                let before = edge(third.admit(&at(1), 0, 0, &read, hb));
                offer(&mut others[1], &mut by[1]);
                let after = edge(third.admit(&at(1), 0, 1, &read, hb));
                assert!(before == after, "the first offer stands");
                // The merge and the facts, of a record that names the state
                // once and, whatever made it, of one that names it twice.
                let mut edges = vec![before];
                if repeated {
                    edges.push(Target::Pending { w: 1, c: 0 });
                }
                for x in [2, 3] {
                    edges.push(edge(third.admit(&at(x), 0, x as u32, &read, hb)));
                }
                let mut facts = StateFacts {
                    assumed: 1,
                    ..StateFacts::default()
                };
                third.fairness_on(0, &at(0), &edges, &mut facts, &ex, &layer.offers, hb);
                hb.edges.push((0, edges.len() as u32));
                hb.targets = edges;
                hb.facts.push((0, facts));
            }
            let (mut facts, mut errors) = (Vec::new(), Vec::new());
            let mut stats = Stats::default();
            let merged = merge(
                &spec,
                &mut threads[0],
                &Options::default(),
                &mut stats,
                &mut ex,
                &mut memo,
                &mut facts,
                &mut errors,
                &layer,
                hands,
            );
            assert!(matches!(merged, Ok(Merged::Layer(next)) if next == [1, 2, 3]));
            assert!(errors.is_empty());
            let per = graph_facts(&spec.fairness, &ex, facts);
            // 0 -> 1, 0 -> 2 by `A`, 0 -> 3, and each state's stutter.
            assert_eq!(
                per[0].taken,
                Bits::from_iter([false, true, false, false, false, false, false]),
                "a repeat recorded: {repeated}"
            );
        }
    }
}

#[cfg(test)]
mod deferred {
    use super::{Options, Stats};
    use crate::Spec;
    use crate::roles::SpecRoles;
    use nixie_tla_syntax::{BehaviorSpec, LoadedSpec, TlcConfig};

    /// A grid of positions with a corner that violates an invariant
    /// (`tests/disk.rs`'s `GRID`): TLC 2.19 reports `Invariant Corner is
    /// violated` at 75 states, 169 generated.
    const GRID: &str = r#"
---- MODULE Grid ----
EXTENDS Naturals
CONSTANTS N
VARIABLES x, y, z
Init == x = 0 /\ y = 0 /\ z = 0
Next == \/ (x < N /\ x' = x + 1 /\ UNCHANGED <<y, z>>)
        \/ (y < N /\ y' = y + 1 /\ UNCHANGED <<x, z>>)
        \/ (z < 2 /\ z' = z + 1 /\ UNCHANGED <<x, y>>)
Spec == Init /\ [][Next]_<<x, y, z>>
TypeOK == x \in 0..N /\ y \in 0..N /\ z \in 0..2
Corner == ~(x = N /\ y = N /\ z = 2)
====
"#;

    /// The grid under `cfg`.
    fn prepared(spec: &LoadedSpec, cfg: &str) -> Spec {
        let module = spec.root_module().expect("a root module");
        let config: TlcConfig = nixie_tla_syntax::parse_config(cfg).expect("config parses");
        let BehaviorSpec::Temporal(name) = &config.behavior else {
            panic!("the configuration names a SPECIFICATION");
        };
        let form = nixie_tla_syntax::safety_form_under(
            spec,
            module,
            &nixie_tla_syntax::check_spec(spec),
            name,
            &|_| None,
        )
        .expect("decomposes");
        let roles = SpecRoles {
            init: form.init.clone(),
            next: form.next.clone(),
            inv: &[],
            constraints: &[],
            subscript: None,
        };
        crate::Spec::prepare(spec, module, &roles, &config.invariants, &[], &[], &config)
            .expect("prepares")
    }

    /// What a run says: the verdict with its trace, and every count.
    fn said(prepared: &Spec, opts: &Options) -> String {
        let mut stats = Stats::default();
        let verdict = crate::check(prepared, opts, &mut stats);
        format!(
            "{verdict:?}; {} {} {} {} {} {:?} {:?}",
            stats.states,
            stats.generated,
            stats.depth,
            stats.invariant_evaluations,
            stats.invariant_memo_hits,
            stats.counts,
            stats.shape
        )
    }

    /// Every successor offered unchecked, as one the disk may hold: the
    /// merge asks the disk about each, checks the ones the disk does not
    /// hold itself – in the search's order – and what it says is what the
    /// search in memory says, trace and counts included, on every number of
    /// threads. With the corner violated, a proof, and a deadlock.
    #[test]
    fn an_unchecked_candidate_is_checked_by_the_merge_as_one_thread_would() {
        let spec = LoadedSpec::single(nixie_tla_syntax::parse_file(GRID).expect("parses"));
        for cfg in [
            "CONSTANTS N = 5\nSPECIFICATION Spec\nINVARIANTS TypeOK Corner\n",
            "CONSTANTS N = 5\nSPECIFICATION Spec\nINVARIANTS TypeOK\n",
        ] {
            let prepared = prepared(&spec, cfg);
            for workers in [1, 2, 3, 8] {
                let in_memory = said(
                    &prepared,
                    &Options {
                        workers,
                        small_layer: 0,
                        coverage: true,
                        shape: true,
                        ..Options::default()
                    },
                );
                let dir = tempfile::tempdir().expect("a scratch directory");
                let on_disk = said(
                    &prepared,
                    &Options {
                        workers,
                        small_layer: 0,
                        coverage: true,
                        shape: true,
                        disk: Some(dir.path().to_path_buf()),
                        disk_after_states: Some(0),
                        pretend_spilled: true,
                        ..Options::default()
                    },
                );
                assert_eq!(on_disk, in_memory, "{workers} thread(s), {cfg}");
            }
        }
    }

    /// The budget leaves the rest of a layer, and what the search says is
    /// what it says with every layer expanded whole: that of the loop that
    /// takes one state at a time (`--dump`'s), at every budget there is, on
    /// every number of threads – the last budgets have room for the
    /// violation, and for the whole grid.
    #[test]
    fn a_budget_met_within_a_layer_says_what_the_whole_layer_would() {
        let spec = LoadedSpec::single(nixie_tla_syntax::parse_file(GRID).expect("parses"));
        for cfg in [
            "CONSTANTS N = 3\nSPECIFICATION Spec\nINVARIANTS TypeOK Corner\n",
            "CONSTANTS N = 3\nSPECIFICATION Spec\nINVARIANTS TypeOK\n",
        ] {
            let prepared = prepared(&spec, cfg);
            let verdict = |opts: &Options| {
                let mut stats = Stats::default();
                let verdict = crate::check(&prepared, opts, &mut stats);
                format!("{verdict:?}; {}", stats.states)
            };
            let dir = tempfile::tempdir().expect("a scratch directory");
            for max_states in 0..=49 {
                let whole = verdict(&Options {
                    max_states,
                    dump: Some(dir.path().join("grid.dot")),
                    ..Options::default()
                });
                for workers in [1, 2, 3, 8] {
                    let left = verdict(&Options {
                        max_states,
                        workers,
                        small_layer: 0,
                        ..Options::default()
                    });
                    assert_eq!(left, whole, "{workers} thread(s), {max_states}, {cfg}");
                }
            }
        }
    }

    /// A search says how far it is between the chunks it takes, as often as
    /// it was asked to, and nothing when it was not.
    #[test]
    fn a_search_says_how_far_it_is() {
        use std::sync::Mutex;
        static SAID: Mutex<Vec<crate::Progress>> = Mutex::new(Vec::new());
        let spec = LoadedSpec::single(nixie_tla_syntax::parse_file(GRID).expect("parses"));
        let prepared = prepared(
            &spec,
            "CONSTANTS N = 3\nSPECIFICATION Spec\nINVARIANTS TypeOK\n",
        );
        let run = |every: std::time::Duration| {
            SAID.lock().expect("not poisoned").clear();
            let opts = Options {
                check_deadlock: false,
                progress: Some((every, |p| SAID.lock().expect("not poisoned").push(*p))),
                ..Options::default()
            };
            let _ = crate::check(&prepared, &opts, &mut Stats::default());
            SAID.lock().expect("not poisoned").clone()
        };
        let said = run(std::time::Duration::ZERO);
        assert!(said.len() > 9, "{said:?}");
        assert!(said.iter().all(|p| p.expanded <= p.layer), "{said:?}");
        assert!(
            said.windows(2)
                .all(|w| w[0].states <= w[1].states && w[0].depth <= w[1].depth),
            "{said:?}"
        );
        assert_eq!(said.last().map(|p| p.states), Some(48));
        assert_eq!(run(std::time::Duration::from_secs(3600)), []);
    }
}
