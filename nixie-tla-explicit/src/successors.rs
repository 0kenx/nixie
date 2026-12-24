//! The states an action allows: TLC's way of enumerating them.
//!
//! An action is read left to right as a conjunction over a **partial**
//! successor. A conjunct that names an unassigned variable on one side of
//! `=` – `x' = e` in `Next`, `x = e` in `Init` – assigns it; `x' \in S`
//! assigns each member of `S` in turn; `\/`, `\E` and an `IF` whose
//! condition reads what is not yet assigned branch; anything else is a
//! guard, evaluated on what is assigned so far. A guard that reads an
//! unassigned variable is an error naming it, as it is in TLC: the action
//! does not determine the successor in the order it is written.
//!
//! The search is exhaustive by construction, which is what a proof needs:
//! every branch of every disjunction and every member of every quantified
//! set is taken, and a successor is emitted only when every variable is
//! assigned and every guard on the way held.

use super::names::{Actions, Role, StepId};
use super::steps::{Mine, Place, Steps, Successor, hash_of};
use nixie_tla::{EvalErrorKind, Evaluator, Kera, KeraRef, Name, Value};
type HashMap<K, V> = nixie_tla::Map<K, V>;
type HashSet<T> = nixie_tla::Set<T>;
use std::sync::Arc;
use std::sync::atomic::{AtomicU32, Ordering};

/// An assignment of the state variables, complete or not.
pub(crate) type Assignment = nixie_tla::Env;

/// Whether the action is read as `Init` (unprimed variables are the ones
/// assigned) or as an action (primed ones are).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) enum Mode {
    /// `Init`: a state predicate whose unprimed variables are assigned.
    Init,
    /// `Next` (or a fairness step, or `ENABLED`'s operand): primed
    /// variables are assigned, unprimed ones read the current state.
    Action,
}

/// Why an action could not be enumerated.
#[derive(Debug, Clone)]
pub(crate) struct Stuck(pub(crate) String);

impl From<EvalErrorKind> for Stuck {
    fn from(e: EvalErrorKind) -> Self {
        Self(e.to_string())
    }
}

/// Whether each node of a specification's terms mentions `'`, for the
/// enumerator's asking: read once off the prepared terms ([`Self::of`]) and
/// by every thread. An entry is one word – the node's address, whose lowest
/// bit an aligned node leaves free, and the answer in it – and a node that
/// answers for itself has none.
///
/// The terms asked about are held: one that was gone – an invariant proved
/// and left out, a term made on the way – would leave its address to another,
/// which its answer is not of.
#[derive(Default)]
pub(crate) struct Primes {
    answers: hashbrown::HashTable<usize>,
    held: Vec<KeraRef>,
}

impl Primes {
    fn hash(at: usize) -> u64 {
        use std::hash::BuildHasher as _;
        nixie_tla::BuildHasher::default().hash_one(at)
    }

    /// What is known of `t`.
    fn get(&self, t: &KeraRef) -> Option<bool> {
        if matches!(t.as_ref(), Kera::Prime(_)) {
            return Some(true);
        }
        if t.children().next().is_none() {
            return Some(false);
        }
        let at = Arc::as_ptr(t) as usize;
        self.answers
            .find(Self::hash(at), |e| e & !1 == at)
            .map(|e| e & 1 == 1)
    }

    /// The answers for every node of `terms`.
    pub(crate) fn of<'a>(terms: impl IntoIterator<Item = &'a KeraRef>) -> Self {
        let mut primes = Self::default();
        for t in terms {
            primes.read(t, &Self::default());
        }
        primes.answers.shrink_to_fit(|e| Self::hash(e & !1));
        primes
    }

    /// Record the answers for `t` and the nodes below it that neither this
    /// nor `known` has, and give `t`'s.
    fn read(&mut self, t: &KeraRef, known: &Self) -> bool {
        if let Some(b) = known.get(t).or_else(|| self.get(t)) {
            return b;
        }
        self.held.push(Arc::clone(t));
        // Post-order with an explicit stack: a lowered term is
        // user-controlled, and its depth is not this function's to bound.
        let mut stack: Vec<(&KeraRef, bool)> = vec![(t, false)];
        while let Some((x, expanded)) = stack.pop() {
            if known.get(x).or_else(|| self.get(x)).is_some() {
                continue;
            }
            let mut kids = x.as_ref().children();
            if expanded {
                let b = kids.any(|c| known.get(c).or_else(|| self.get(c)).unwrap_or(false));
                self.insert(x, b);
            } else {
                stack.push((x, true));
                stack.extend(kids.map(|c| (c, false)));
            }
        }
        known.get(t).or_else(|| self.get(t)).unwrap_or(false)
    }

    /// Record the answer for `t`, of which nothing is known.
    fn insert(&mut self, t: &KeraRef, mentions: bool) {
        const { assert!(std::mem::align_of::<Kera>() > 1) };
        let at = Arc::as_ptr(t) as usize;
        self.answers
            .insert_unique(Self::hash(at), at | usize::from(mentions), |e| {
                Self::hash(e & !1)
            });
    }
}

/// How deep the walk of one action's structure may go: a guard against a
/// term nested past reason, as the evaluator has one.
const MAX_NESTING: usize = 10_000;

/// Enumerates the assignments an action allows.
pub(crate) struct Gen {
    ev: Evaluator,
    /// The state variables, by name.
    vars: Arc<HashSet<Name>>,
    nesting: usize,
    /// The variables assigned on the current branch, in the order they
    /// were: a branch point remembers the length and, when the branch is
    /// done, unassigns what was added after it – a SAT solver's trail.
    trail: Vec<Name>,
    /// Whether a node of the specification mentions `'` anywhere below it.
    known: Arc<Primes>,
    /// The same of the nodes the walk makes itself.
    primes: Primes,
    /// Whether the walk stops at the first branch instead of taking it:
    /// enabledness only, no successor built. Set by [`Gen::enabled`].
    probe: bool,
    /// Whether a successor must assign every variable, as `Next` must. An
    /// `ENABLED` oracle asks only whether a successor exists, and one the
    /// action leaves free exists: `ENABLED (x' = 1)` is true whatever the
    /// other variables are ([`Gen::for_enabled`]).
    complete: bool,
    /// TLC's split of `Next` into actions, when the search names its steps
    /// ([`Gen::with_actions`]); `None` when it does not.
    actions: Option<Arc<Actions>>,
    /// The action in force: the name TLC gives the step, set as each pending
    /// conjunct is taken, and read when a successor is emitted.
    action: Option<StepId>,
    /// Whether a node reads a bound name, per node and name: what
    /// [`Gen::hoist`] asks of a quantifier's body.
    mentions: HashMap<(*const Kera, u32), (KeraRef, bool)>,
    /// Each `IF` whose condition could not be read yet, as the disjunction
    /// it means.
    splits: HashMap<*const Kera, (KeraRef, KeraRef)>,
    /// A quantifier's conjunction with its first conjuncts decided, per
    /// node and count: what its members are walked with.
    rest: HashMap<(*const Kera, usize), KeraRef>,
    /// The variable the last evaluation found unassigned, by name: the one
    /// a guard's refusal names, rather than the first the action leaves.
    unassigned: Option<String>,
    /// Counts the actions of the split walked into, one per instance: two
    /// members of an `\E` the split goes through are two actions to TLC,
    /// under one name. For a reader of the enumeration that must tell them
    /// apart ([`super::replay`]).
    taken: Option<Arc<AtomicU32>>,
    /// The steps kept by what the actions read ([`Self::keeping_steps`]).
    steps: Option<Box<Mine>>,
    /// Whether the enumeration is one whose steps are kept, and stands above
    /// the action it is to keep.
    above_leaf: bool,
    /// The successors of the action being recorded.
    listing: Option<Vec<Successor>>,
    /// The binders entered above the leaf, their values and the hashes of
    /// both.
    under: Vec<(Name, Value, u64)>,
    /// The state `Next` is enumerated from, as a successor to be.
    from: Assignment,
}

/// One pending piece of the conjunction: the term; the action in force where
/// it was pushed, which is the step's name unless a role at the term says
/// otherwise; and whether it is inside one action's leaf, where no role is
/// read – a shared body reached below a leaf keeps the leaf's name, whatever
/// name it took where it was split.
#[derive(Clone)]
struct Pending {
    /// The term.
    t: KeraRef,
    /// The action in force where it was pushed.
    action: Option<StepId>,
    /// Whether it is below the root of one action.
    inside: bool,
    /// For a quantifier pushed as a member's body: how many of its
    /// conjunction's leading conjuncts the quantifier around it decided
    /// ([`Gen::hoist`]). `None` for every other conjunct.
    ///
    /// It travels with the piece, not in a table by the node: a walk that
    /// ends before the quantifier is reached – a guard that decides the
    /// enclosing `\E` without its body, an `emit` that stops, a refusal –
    /// leaves nothing behind for the next state's walk to read. A table
    /// did: the next state expanded on the thread skipped those conjuncts
    /// of a quantifier they were not decided for, and lost successors.
    above: Option<usize>,
}

type Todo = Vec<Pending>;

/// What the enumeration hands back for a successor: the assignment, and the
/// action in force – TLC's name for the step ([`Gen::with_actions`]), `None`
/// when the walk names none.
pub(crate) type Emit<'e> = dyn FnMut(&Assignment, Option<StepId>) -> bool + 'e;

impl Gen {
    pub(crate) fn new(vars: Arc<HashSet<Name>>, known: Arc<Primes>) -> Self {
        Self {
            ev: Evaluator::new().with_max_depth(100_000),
            vars,
            nesting: 0,
            trail: Vec::new(),
            known,
            primes: Primes::default(),
            probe: false,
            complete: true,
            actions: None,
            action: None,
            mentions: HashMap::default(),
            splits: HashMap::default(),
            rest: HashMap::default(),
            unassigned: None,
            taken: None,
            steps: None,
            above_leaf: false,
            listing: None,
            under: Vec::new(),
            from: Assignment::default(),
        }
    }

    /// The terms the walks so far evaluated ([`Evaluator::work`]).
    pub(crate) fn work(&self) -> u64 {
        self.ev.work()
    }

    /// Keep in `steps` what the actions of [`Self::enumerate_next`] allow.
    pub(crate) fn keeping_steps(mut self, steps: Arc<Steps>) -> Self {
        self.steps = Some(Box::new(Mine::new(steps, &self.vars)));
        self
    }

    /// [`Self::enumerate`] of `Next`, from a state and nothing else in `env`:
    /// what an action allows is known where an earlier walk of it read the
    /// same.
    pub(crate) fn enumerate_next(
        &mut self,
        next: &KeraRef,
        env: &mut nixie_tla::Env,
        emit: &mut Emit<'_>,
    ) -> Result<bool, Stuck> {
        // The actions walked into are counted by walking into them.
        self.above_leaf = self.steps.is_some() && self.taken.is_none();
        self.under.clear();
        if self.above_leaf {
            self.from.clone_from(env);
            if let Some(s) = &mut self.steps {
                s.new_state();
            }
        }
        let out = self.enumerate(Mode::Action, next, env, emit);
        self.above_leaf = false;
        out
    }

    /// Whether `t` is a choice the walk goes through to the actions below.
    fn is_choice(&mut self, t: &KeraRef) -> bool {
        matches!(t.as_ref(), Kera::Or(_) | Kera::Exists { .. }) && self.has_prime(t)
    }

    /// Whether the action `t`'s steps are to be looked up, as this thread
    /// judges it.
    fn leaf_on(&mut self, t: &KeraRef) -> bool {
        let at = Arc::as_ptr(t) as usize;
        let action = self.has_prime(t);
        self.steps
            .as_mut()
            .is_some_and(|s| action && s.nodes.entry(at).or_default().on())
    }

    /// Walk the action `p`, or take the steps an earlier walk found that read
    /// the same.
    fn walk_leaf(
        &mut self,
        p: Pending,
        env: &mut nixie_tla::Env,
        next: &mut Assignment,
        emit: &mut Emit<'_>,
    ) -> Result<bool, Stuck> {
        let t = Arc::clone(&p.t);
        let at = Arc::as_ptr(&t) as usize;
        let (mentioned, hash) = self.mentioned(&t);
        let place = Place {
            t: &t,
            action: p.action,
            inside: p.inside,
            under: &mentioned,
            hash,
        };
        let mut todo = vec![p];
        // Out of the way of what else is this walk's to change.
        let Some(mut steps) = self.steps.take() else {
            return self.walk_inner(Mode::Action, &mut todo, env, next, emit);
        };
        let Some(leaf) = steps.leaf(&place) else {
            self.steps = Some(steps);
            return self.walk_inner(Mode::Action, &mut todo, env, next, emit);
        };
        let (found, tests) = steps.find(leaf, env);
        let saved = found.map(super::steps::Taken::work);
        if let Some(found) = found {
            // Each successor is the state with what the step assigns put in,
            // and taken out again.
            let mut to = std::mem::take(&mut self.from);
            let mut set: Vec<Name> = Vec::new();
            let mut again = Vec::new();
            let go_on = steps.successors(found, env, &mut |action, vars| {
                for (n, v) in vars {
                    to.insert(n.clone(), v);
                    set.push(n.clone());
                }
                if super::reads::debug() {
                    let vars = set
                        .iter()
                        .filter_map(|n| Some((n.clone(), to.get(n)?.clone(), None)));
                    again.push(Successor {
                        action,
                        vars: vars.collect(),
                    });
                }
                let go_on = emit(&to, action);
                for n in set.drain(..) {
                    if let Some(v) = env.get(&n) {
                        to.insert(n, v.clone());
                    }
                }
                go_on
            });
            self.from = to;
            if let Some(g) = steps.nodes.get_mut(&at) {
                g.looked_up(tests, saved);
            }
            self.steps = Some(steps);
            let go_on = go_on.ok_or_else(|| {
                Stuck("internal: a step kept does not apply to a state that reads the same".into())
            })?;
            if go_on && super::reads::debug() {
                self.recheck(todo, env, next, &again)?;
            }
            return Ok(go_on);
        }
        if let Some(g) = steps.nodes.get_mut(&at) {
            g.looked_up(tests, None);
        }
        self.steps = Some(steps);
        let before = self.ev.work();
        self.ev.record_walk();
        let to = self.walk_listing(&mut todo, env, next, emit);
        let reads = self.ev.recorded();
        let work = self.ev.work() - before;
        let (go_on, to) = to?;
        let kept = reads.as_ref().map_or(0, Vec::len);
        if let Some(g) = self.gauge(at) {
            g.recorded(work, kept);
        }
        // A walk that was stopped did not find all there is.
        if go_on
            && let Some(reads) = reads
            && let Some(steps) = &mut self.steps
        {
            steps.keep(leaf, &reads, env, work, &to);
        }
        Ok(go_on)
    }

    /// The binders entered above the action that `t` mentions, with their
    /// values and the hashes together: only those tell its places apart.
    fn mentioned(&mut self, t: &KeraRef) -> (Vec<(Name, Value)>, u64) {
        let under = std::mem::take(&mut self.under);
        let mut mentioned = Vec::with_capacity(under.len());
        let mut hash = 0u64;
        for (n, v, h) in &under {
            if self.mentions(t, n) {
                mentioned.push((n.clone(), v.clone()));
                hash = hash.rotate_left(5).wrapping_add(*h);
            }
        }
        self.under = under;
        (mentioned, hash)
    }

    /// The set a choice above the actions is made from: evaluated, or the one
    /// an earlier evaluation found that read the same.
    ///
    /// There `env` holds the state and the binders of [`Self::under`], and
    /// nothing is assigned: the set is a function of its place and its reads,
    /// as an action's steps are.
    fn domain(
        &mut self,
        set: &KeraRef,
        env: &mut nixie_tla::Env,
        next: &mut Assignment,
    ) -> Result<Option<Value>, Stuck> {
        let at = Arc::as_ptr(set) as usize;
        if !self
            .steps
            .as_mut()
            .is_some_and(|s| s.nodes.entry(at).or_default().on())
        {
            return self.eval(Mode::Action, set, env, next);
        }
        let (mentioned, hash) = self.mentioned(set);
        let place = Place {
            t: set,
            action: None,
            inside: false,
            under: &mentioned,
            hash,
        };
        let Some(leaf) = self.steps.as_mut().and_then(|s| s.leaf(&place)) else {
            return self.eval(Mode::Action, set, env, next);
        };
        let mut found = None;
        if let Some(steps) = &mut self.steps {
            let (kept, tests) = steps.find(leaf, env);
            let saved = kept.map(super::steps::Taken::work);
            found = kept.and_then(|k| steps.set(k)).cloned();
            if let Some(g) = steps.nodes.get_mut(&at) {
                g.looked_up(tests, saved);
            }
        }
        if let Some(found) = found {
            // `NIXIE_TLA_DEBUG_READS=1`: evaluated all the same.
            if super::reads::debug()
                && self.eval(Mode::Action, set, env, next)?.as_ref() != Some(&found)
            {
                return Err(Stuck(
                    "internal: the set kept of a choice is not the one it is made from".to_string(),
                ));
            }
            return Ok(Some(found));
        }
        let before = self.ev.work();
        self.ev.record_walk();
        let out = self.eval(Mode::Action, set, env, next);
        let reads = self.ev.recorded();
        let work = self.ev.work() - before;
        let out = out?;
        let kept = reads.as_ref().map_or(0, Vec::len);
        if let Some(g) = self.gauge(at) {
            g.recorded(work, kept);
        }
        if let Some(set) = &out
            && let Some(reads) = reads
            && let Some(steps) = &mut self.steps
        {
            steps.keep_set(leaf, &reads, env, work, set);
        }
        Ok(out)
    }

    fn gauge(&mut self, at: usize) -> Option<&mut super::reads::Gauge> {
        self.steps.as_mut()?.nodes.get_mut(&at)
    }

    /// Walk an action being recorded, and list what it emits.
    fn walk_listing(
        &mut self,
        todo: &mut Todo,
        env: &mut nixie_tla::Env,
        next: &mut Assignment,
        emit: &mut Emit<'_>,
    ) -> Result<(bool, Vec<Successor>), Stuck> {
        let outer = self.listing.replace(Vec::new());
        let go_on = self.walk_inner(Mode::Action, todo, env, next, emit);
        let to = std::mem::replace(&mut self.listing, outer).unwrap_or_default();
        Ok((go_on?, to))
    }

    /// `NIXIE_TLA_DEBUG_READS=1`: the walk made all the same, and a refusal
    /// where it finds other steps.
    fn recheck(
        &mut self,
        mut todo: Todo,
        env: &mut nixie_tla::Env,
        next: &mut Assignment,
        found: &[Successor],
    ) -> Result<(), Stuck> {
        self.ev.record_walk();
        let out = self.walk_listing(&mut todo, env, next, &mut |_, _| true);
        self.ev.recorded();
        let (_, to) = out?;
        let value = |s: &Successor, n: &Name| {
            s.vars
                .iter()
                .find(|(m, ..)| m == n)
                .map(|(_, v, _)| v)
                .or_else(|| env.get(n))
                .cloned()
        };
        let same = to.len() == found.len()
            && to.iter().zip(found).all(|(a, b)| {
                a.action == b.action && self.vars.iter().all(|n| value(a, n) == value(b, n))
            });
        if same {
            Ok(())
        } else {
            Err(Stuck(
                "internal: the steps kept of an action are not those it takes".to_string(),
            ))
        }
    }

    /// Count the actions walked into in `taken`.
    pub(crate) fn counting_actions(mut self, taken: Arc<AtomicU32>) -> Self {
        self.taken = Some(taken);
        self
    }

    /// The walk is at the root of one action.
    fn count_action(&self) {
        if let Some(n) = &self.taken {
            n.fetch_add(1, Ordering::Relaxed);
        }
    }

    /// The enumerator of an `ENABLED` oracle: as [`Self::new`], but a
    /// successor need not assign every variable. `ENABLED A` asks whether a
    /// state `t` has `A(s, t)`, and a variable `A` leaves free takes any
    /// value in one – `K!Spawn` alone leaves the box's `b_got` to itself,
    /// and `HubIsNeverRefused` asks `ENABLED K!Spawn => ENABLED Plain(K!Spawn)`
    /// of the hub's action on its own, as TLC reads it. A guard that reads
    /// a variable before the action assigns it is still refused: that is
    /// the order of the action, not a free variable.
    pub(crate) fn for_enabled(vars: Arc<HashSet<Name>>, known: Arc<Primes>) -> Self {
        Self {
            complete: false,
            ..Self::new(vars, known)
        }
    }

    /// The enumerator with TLC's split of `Next` into actions
    /// ([`Actions`]): every successor is handed to `emit` under the name
    /// TLC gives its step. Without it, under `None`.
    pub(crate) fn with_actions(
        vars: Arc<HashSet<Name>>,
        known: Arc<Primes>,
        actions: Arc<Actions>,
    ) -> Self {
        Self {
            actions: Some(actions),
            ..Self::new(vars, known)
        }
    }

    /// Whether the action allows a successor from `env`, without building
    /// one.
    ///
    /// The walk is the enumeration's own, conjunct by conjunct and
    /// assignment by assignment, and it stops where the enumeration would
    /// branch: every conjunct before that point held, so a successor may
    /// exist (`Some(true)`, which the enumeration then settles). A guard
    /// that is false, or a choice with no member, ends the walk with
    /// nothing reached: `Some(false)`, and no successor exists.
    ///
    /// `Err` is the enumeration's own refusal – a guard reading a variable
    /// the action has not assigned, a domain that is not a set – and the
    /// caller decides by enumerating, which raises it again.
    ///
    /// # Errors
    ///
    /// [`Stuck`] for every reason [`Self::enumerate`] returns it.
    pub(crate) fn enabled(
        &mut self,
        action: &KeraRef,
        env: &mut nixie_tla::Env,
    ) -> Result<Option<bool>, Stuck> {
        self.probe = true;
        let out = self.enumerate(Mode::Action, action, env, &mut |_, _| false);
        self.probe = false;
        Ok(match out {
            // The walk reached its end and asked for the successor: enabled.
            Ok(false) => Some(true),
            Ok(true) => Some(false),
            Err(e) => return Err(e),
        })
    }

    /// Whether `t` mentions `'`.
    fn has_prime(&mut self, t: &KeraRef) -> bool {
        match self.known.get(t).or_else(|| self.primes.get(t)) {
            Some(b) => b,
            None => self.primes.read(t, &self.known),
        }
    }

    /// Whether a disjunction or an existential is first read as a guard:
    /// in an action, when it mentions no `'` – then the reading is exact
    /// and never stops at an unassigned variable; in `Init`, always, as
    /// what it reads cannot be known from the term alone.
    fn guard_first(&mut self, mode: Mode, t: &KeraRef) -> bool {
        mode == Mode::Init || !self.has_prime(t)
    }

    /// Every assignment `action` allows from `current` (empty for `Init`),
    /// handed to `emit` as it is found. `emit` returns `false` to stop the
    /// enumeration early (`ENABLED` needs one witness, not all).
    ///
    /// `env` holds the current state's variables (in [`Mode::Action`]) and
    /// any binders the caller has in scope, such as a fairness instance's.
    pub(crate) fn enumerate(
        &mut self,
        mode: Mode,
        action: &KeraRef,
        env: &mut nixie_tla::Env,
        emit: &mut Emit<'_>,
    ) -> Result<bool, Stuck> {
        let mut next = Assignment::default();
        let todo: Todo = vec![Pending {
            t: Arc::clone(action),
            action: None,
            inside: false,
            above: None,
        }];
        self.nesting = 0;
        self.trail.clear();
        self.action = None;
        // A recursive call's value is kept for the state being expanded –
        // never in `Init`, whose partial state changes under it.
        self.ev.set_call_memo(mode == Mode::Action);
        let out = self.walk(mode, todo, env, &mut next, emit);
        // `Init` assigns into the caller's environment: leave it as found.
        self.restore(mode, env, &mut next, 0);
        out
    }

    /// Process the conjunction `todo` (its last element first) over the
    /// partial assignment `next`. Returns `false` when `emit` asked to stop.
    fn walk(
        &mut self,
        mode: Mode,
        mut todo: Todo,
        env: &mut nixie_tla::Env,
        next: &mut Assignment,
        emit: &mut Emit<'_>,
    ) -> Result<bool, Stuck> {
        nixie_base::stack_guard!(Err(Stuck("stack budget exhausted".to_string())));
        self.nesting += 1;
        if self.nesting > MAX_NESTING {
            return Err(Stuck(format!(
                "the action nests deeper than {MAX_NESTING} conjuncts and branches"
            )));
        }
        // Above the actions there are choices alone. From an action down
        // nothing is looked up: a `LET` entered on the way, or an assignment
        // made, is not in what tells the places apart.
        let action =
            self.above_leaf && !matches!(todo.as_slice(), [p] if self.is_choice(&Arc::clone(&p.t)));
        self.above_leaf &= !action;
        let out = if action
            && todo.len() == 1
            && next.is_empty()
            && self.leaf_on(&Arc::clone(&todo[0].t))
            && let Some(p) = todo.pop()
        {
            self.walk_leaf(p, env, next, emit)
        } else {
            self.walk_inner(mode, &mut todo, env, next, emit)
        };
        self.above_leaf |= action;
        self.nesting -= 1;
        out
    }

    fn walk_inner(
        &mut self,
        mode: Mode,
        todo: &mut Todo,
        env: &mut nixie_tla::Env,
        next: &mut Assignment,
        emit: &mut Emit<'_>,
    ) -> Result<bool, Stuck> {
        nixie_base::stack_guard!(Err(Stuck("stack budget exhausted".to_string())));
        // Conjuncts that only shape the work (`/\`, `TRUE`) are consumed in
        // a loop; the first that branches or assigns recurses.
        loop {
            let Some(p) = todo.pop() else {
                // Every conjunct held. A probe reports the action enabled
                // and asks nothing of the assignment; an `ENABLED` oracle
                // asks whether one exists, complete or not.
                if self.probe || !self.complete {
                    return Ok(emit(next, self.action));
                }
                // A successor, if it is complete.
                if let Some(missing) = self.unassigned(mode, env, next) {
                    return Err(Stuck(format!(
                        "the action does not determine `{missing}`{}: every variable must \
                         be assigned on every branch, as TLC requires",
                        if mode == Mode::Action { "'" } else { "" }
                    )));
                }
                let full = match mode {
                    Mode::Action => {
                        if let Some(to) = &mut self.listing {
                            let ev = &mut self.ev;
                            let mut vars = Vec::with_capacity(next.len());
                            for (n, v) in next.iter() {
                                if !ev.is_as_it_was(n) {
                                    let changes = ev.updates(n);
                                    vars.push((n.clone(), v.clone(), changes));
                                }
                            }
                            to.push(Successor {
                                action: self.action,
                                vars,
                            });
                        }
                        next.clone()
                    }
                    Mode::Init => self
                        .vars
                        .iter()
                        .filter_map(|v| env.get(v).map(|x| (v.clone(), x.clone())))
                        .collect(),
                };
                return Ok(emit(&full, self.action));
            };
            // The action in force at this conjunct, and whether it is below
            // the root of one action: the role of the term under TLC's split
            // of `Next` says, unless the conjunct is already inside one.
            let Pending {
                t, action, inside, ..
            } = p;
            // What this conjunct reads unassigned, if it does: forgotten
            // at the next conjunct.
            self.unassigned = None;
            let mut inside = inside;
            if !inside && let Some(roles) = &self.actions {
                self.action = match roles.role(&t) {
                    Some(Role::Split(Some(n))) => Some(*n),
                    Some(Role::Leaf(n)) => {
                        inside = true;
                        self.count_action();
                        Some(*n)
                    }
                    // Split or whole is decided when the `\E` is read, under
                    // its binders' values; either way the name is this one.
                    Some(Role::Binder { name, .. }) => Some(*name),
                    Some(Role::Split(None)) | None => action,
                };
            } else {
                self.action = action;
            }
            match t.as_ref() {
                Kera::And(xs) => {
                    // Source order: the first conjunct is processed first, so
                    // it goes on top.
                    todo.extend(xs.iter().rev().map(|x| Pending {
                        t: Arc::clone(x),
                        action: self.action,
                        inside,
                        above: None,
                    }));
                }
                Kera::Bool(true) => {}
                Kera::Bool(false) => return Ok(true),
                // A disjunction or an existential is first read as a
                // **guard**, left to right with short-circuit, as TLC reads
                // `P => Q` (lowered to `~P \/ Q`): `o # "none" => Valid(<<t,
                // o>>)` must not evaluate `Valid` where `o` is "none". Only
                // when that reading needs a variable the action has not
                // assigned yet is it a choice of branches – and then each
                // branch assigns. A guard that decides without reading one
                // allows exactly the successors its branches would.
                Kera::Or(xs) => {
                    if self.guard_first(mode, &t) {
                        match self.decided(mode, &t, env, next)? {
                            Some(true) => continue,
                            Some(false) => return Ok(true),
                            None => {}
                        }
                    }
                    if self.probe {
                        return Ok(emit(next, self.action));
                    }
                    for x in xs {
                        let mut branch = todo.clone();
                        branch.push(Pending {
                            t: Arc::clone(x),
                            action: self.action,
                            inside,
                            above: None,
                        });
                        let saved = self.snapshot(mode, env, next);
                        let go_on = self.walk(mode, branch, env, next, emit);
                        self.restore(mode, env, next, saved);
                        if !go_on? {
                            return Ok(false);
                        }
                    }
                    return Ok(true);
                }
                // `LET var == value IN body`, kept: the binding entered, its
                // value forced where the body first reads it, and the body
                // walked like any other conjunct.
                Kera::Let { var, value, body } => {
                    self.ev.bind_lazy(var, value, env, mode == Mode::Action);
                    todo.push(Pending {
                        t: Arc::clone(body),
                        action: self.action,
                        inside,
                        above: None,
                    });
                }
                Kera::Exists { var, set, body } => {
                    if self.guard_first(mode, &t) {
                        match self.decided(mode, &t, env, next)? {
                            Some(true) => continue,
                            Some(false) => return Ok(true),
                            None => {}
                        }
                    }
                    let set_of = if self.above_leaf {
                        self.domain(set, env, next)?
                    } else {
                        self.eval(mode, set, env, next)?
                    };
                    let members = match set_of {
                        Some(Value::Set(s)) => s,
                        Some(other) => {
                            return Err(Stuck(format!(
                                "`\\E {var} \\in …`: the domain is {}, not a set",
                                other.kind()
                            )));
                        }
                        None => {
                            return Err(Stuck(format!(
                                "`\\E {var} \\in …`: the domain reads a variable the action \
                                 has not assigned yet"
                            )));
                        }
                    };
                    if self.probe {
                        // A choice with no member has no successor; one with
                        // a member may.
                        return if members.is_empty() {
                            Ok(true)
                        } else {
                            Ok(emit(next, self.action))
                        };
                    }
                    // TLC enumerates a bound that reads a binder with no
                    // state, under each binding; where it cannot, the whole
                    // `\E` is one action and nothing below it is split.
                    if let Some(roles) = &self.actions
                        && matches!(roles.role(&t), Some(Role::Binder { .. }))
                        && !roles.enumerable(&t, set, env)
                    {
                        inside = true;
                        self.count_action();
                    }
                    // The conjunction's leading conjuncts that read none
                    // of the quantifiers they sit under are the
                    // quantifier's own guards: decided once here, not once
                    // per member. One that is false ends the quantifier.
                    // An empty domain decides nothing: no member's walk
                    // would read a conjunct, and neither does the
                    // quantifier. Nor does one whose members would be
                    // walked under a name: the rest of the conjunction is
                    // a new node, and the role read at the term as it was
                    // lowered would be lost with it.
                    let Some((body, decided)) = (if members.is_empty() || self.actions.is_some() {
                        Some((Arc::clone(body), None))
                    } else {
                        self.hoist(var, body, mode, env, next, p.above)?
                    }) else {
                        return Ok(true);
                    };
                    for m in members.iter().cloned() {
                        let mut branch = todo.clone();
                        branch.push(Pending {
                            t: Arc::clone(&body),
                            action: self.action,
                            inside,
                            above: decided,
                        });
                        let named = self.above_leaf;
                        if named {
                            self.under.push((var.clone(), m.clone(), hash_of(var, &m)));
                        }
                        let prev = env.insert(var.clone(), m);
                        let of = self.ev.shadow(var);
                        let saved = self.snapshot(mode, env, next);
                        let go_on = self.walk(mode, branch, env, next, emit);
                        self.restore(mode, env, next, saved);
                        if named {
                            self.under.pop();
                        }
                        match prev {
                            Some(p) => env.insert(var.clone(), p),
                            None => env.remove(var),
                        };
                        self.ev.unshadow(var, of);
                        if !go_on? {
                            return Ok(false);
                        }
                    }
                    return Ok(true);
                }
                Kera::Ite(c, a, b) => match self.eval(mode, c, env, next)? {
                    Some(Value::Bool(true)) => todo.push(Pending {
                        t: Arc::clone(a),
                        action: self.action,
                        inside,
                        above: None,
                    }),
                    Some(Value::Bool(false)) => todo.push(Pending {
                        t: Arc::clone(b),
                        action: self.action,
                        inside,
                        above: None,
                    }),
                    Some(other) => {
                        return Err(Stuck(format!(
                            "an `IF` condition is {}, not a boolean",
                            other.kind()
                        )));
                    }
                    // The condition reads what is not assigned yet: both
                    // branches, each under its condition – `(c /\ a) \/ (~c
                    // /\ b)`, which is what `IF` means at action level.
                    None => {
                        if self.probe {
                            return Ok(emit(next, self.action));
                        }
                        let split = self.splits.entry(Arc::as_ptr(&t)).or_insert_with(|| {
                            let left = Kera::And(vec![Arc::clone(c), Arc::clone(a)]).rc();
                            let not = Kera::Not(Arc::clone(c)).rc();
                            let right = Kera::And(vec![not, Arc::clone(b)]).rc();
                            (Arc::clone(&t), Kera::Or(vec![left, right]).rc())
                        });
                        todo.push(Pending {
                            t: Arc::clone(&split.1),
                            action: self.action,
                            inside,
                            above: None,
                        });
                    }
                },
                Kera::Eq(l, r) => {
                    // `x' = e` (or `e = x'`): an assignment when `x'` is not
                    // yet assigned; otherwise a guard.
                    if let Some(done) = self.try_assign(mode, l, r, todo, env, next, emit)? {
                        return Ok(done);
                    }
                    if let Some(done) = self.try_assign(mode, r, l, todo, env, next, emit)? {
                        return Ok(done);
                    }
                    if !self.guard(mode, &t, env, next)? {
                        return Ok(true);
                    }
                }
                Kera::In(x, s) if self.assignable(mode, x, env, next).is_some() => {
                    let Some(name) = self.assignable(mode, x, env, next) else {
                        return Ok(true);
                    };
                    let members = match self.eval(mode, s, env, next)? {
                        Some(Value::Set(m)) => m,
                        Some(other) => {
                            return Err(Stuck(format!(
                                "`{name} \\in …`: the right side is {}, not a set",
                                other.kind()
                            )));
                        }
                        None => {
                            return Err(Stuck(format!(
                                "`{name} \\in …`: the set reads a variable the action has not \
                                 assigned yet"
                            )));
                        }
                    };
                    if self.probe {
                        return if members.is_empty() {
                            Ok(true)
                        } else {
                            Ok(emit(next, self.action))
                        };
                    }
                    for m in members.iter().cloned() {
                        let saved = self.snapshot(mode, env, next);
                        self.set(mode, &name, m, env, next);
                        let go_on = self.walk(mode, todo.clone(), env, next, emit);
                        self.restore(mode, env, next, saved);
                        if !go_on? {
                            return Ok(false);
                        }
                    }
                    return Ok(true);
                }
                _ => {
                    if !self.guard(mode, &t, env, next)? {
                        return Ok(true);
                    }
                }
            }
        }
    }

    /// A quantifier's body with its leading conjuncts decided: those of
    /// the conjunction it ends in – its own, or the one a quantifier inside
    /// it ends in – that read none of the quantifiers from this one down,
    /// are state predicates (`Init` assigns its variables, and nothing is
    /// hoisted there), and are not a `LET` (forced where its body reads it)
    /// or a recursive call (its body reads what it likes). Each is decided
    /// once, on what is assigned here, as it would be per member; one that
    /// is false leaves the quantifier with nothing to walk (`None`). The
    /// second of the pair is what a quantifier inside is told was decided
    /// here, for the member being walked.
    ///
    /// A conjunct that reads what is not assigned is left to the members:
    /// nothing is decided that a member's walk would not read the same way.
    fn hoist(
        &mut self,
        var: &Name,
        body: &KeraRef,
        mode: Mode,
        env: &mut nixie_tla::Env,
        next: &mut Assignment,
        above: Option<usize>,
    ) -> Result<Option<(KeraRef, Option<usize>)>, Stuck> {
        if mode != Mode::Action {
            return Ok(Some((Arc::clone(body), None)));
        }
        // The quantifiers from this one down to the conjunction.
        let mut chain = vec![var.clone()];
        let mut inner = body;
        while let Kera::Exists {
            var: v, body: b, ..
        } = inner.as_ref()
        {
            chain.push(v.clone());
            inner = b;
        }
        let Kera::And(xs) = inner.as_ref() else {
            return Ok(Some((Arc::clone(body), None)));
        };
        let mut skip = above.unwrap_or(0);
        while skip < xs.len() {
            let c = &xs[skip];
            if self.has_prime(c)
                || matches!(
                    c.as_ref(),
                    Kera::Let { .. } | Kera::RecCall { .. } | Kera::Opaque(..)
                )
                || chain.iter().any(|b| self.mentions(c, b))
            {
                break;
            }
            match self.decided(mode, c, env, next)? {
                Some(true) => skip += 1,
                Some(false) => return Ok(None),
                None => break,
            }
        }
        if skip == 0 {
            return Ok(Some((Arc::clone(body), None)));
        }
        if std::ptr::eq(inner.as_ref(), body.as_ref()) {
            // This quantifier's own conjunction: its members walk the rest.
            let key = (Arc::as_ptr(body), skip);
            let make = || {
                if skip == xs.len() {
                    Kera::Bool(true).rc()
                } else {
                    Kera::And(xs[skip..].to_vec()).rc()
                }
            };
            let steps = &self.steps;
            let rest = self.rest.entry(key).or_insert_with(|| match steps {
                Some(s) => s.all.rest((key.0 as usize, skip), make),
                None => make(),
            });
            Ok(Some((Arc::clone(rest), None)))
        } else {
            // A quantifier inside: its members are told, per member, what
            // was decided here.
            Ok(Some((Arc::clone(body), Some(skip))))
        }
    }

    /// Whether `t` reads the name `n`: cached per node and name. A
    /// recursive call reads what its body reads, which is not known here.
    fn mentions(&mut self, t: &KeraRef, n: &Name) -> bool {
        let key = (Arc::as_ptr(t), n.index());
        if let Some((_, b)) = self.mentions.get(&key) {
            return *b;
        }
        let mut out = false;
        let mut stack = vec![t];
        while let Some(x) = stack.pop() {
            match x.as_ref() {
                Kera::Var(v) if v == n => {
                    out = true;
                    break;
                }
                Kera::RecCall { .. } => {
                    out = true;
                    break;
                }
                Kera::Var(_) => {}
                other => stack.extend(other.children()),
            }
        }
        self.mentions.insert(key, (Arc::clone(t), out));
        out
    }

    /// `pattern = value_term` as an assignment: `pattern` is an unassigned
    /// variable (primed in an action), or a tuple of such (`UNCHANGED
    /// <<x, <<y, z>>>>` lowers to `<<y, z>>' = <<y, z>>`). `None` when it is
    /// not one, and the conjunct is to be read as a guard.
    #[allow(clippy::too_many_arguments)]
    fn try_assign(
        &mut self,
        mode: Mode,
        pattern: &KeraRef,
        value_term: &KeraRef,
        todo: &mut Todo,
        env: &mut nixie_tla::Env,
        next: &mut Assignment,
        emit: &mut Emit<'_>,
    ) -> Result<Option<bool>, Stuck> {
        nixie_base::stack_guard!(Err(Stuck("stack budget exhausted".to_string())));
        let targets = self.targets(mode, pattern, env, next);
        let Some(targets) = targets else {
            return Ok(None);
        };
        if targets.iter().all(Option::is_none) {
            // Every component already assigned: a guard.
            return Ok(None);
        }
        // `UNCHANGED x`: `x' = x`, nothing to evaluate.
        if let (Mode::Action, Kera::Prime(of)) = (mode, pattern.as_ref())
            && targets.iter().all(Option::is_some)
            && of == value_term
        {
            let saved = self.snapshot(mode, env, next);
            for n in targets.iter().flatten() {
                let Some(v) = env.get(n).cloned() else {
                    self.restore(mode, env, next, saved);
                    return Ok(None);
                };
                if !next.contains_key(n) {
                    self.set(mode, n, v, env, next);
                    self.ev.left_as_it_was(n);
                }
            }
            let go_on = self.walk(mode, std::mem::take(todo), env, next, emit);
            self.restore(mode, env, next, saved);
            return Ok(Some(go_on?));
        }
        // One variable's whole value may be what it was with a few entries
        // replaced: the rest of it is then not read.
        let whole = match pattern.as_ref() {
            Kera::Prime(x) if mode == Mode::Action => match x.as_ref() {
                Kera::Var(n) => Some(n),
                _ => None,
            },
            _ => None,
        };
        let value = if let Some(n) = whole {
            let vars = &self.vars;
            let out = self.ev.eval_to_assign(n, value_term, env, Some(next), vars);
            self.known(mode, out)?
        } else {
            self.eval(mode, value_term, env, next)?
        };
        let Some(value) = value else {
            // The value reads an unassigned variable; perhaps the other
            // side is the assignable one (the caller tries it), else the
            // guard reports the read.
            return Ok(None);
        };
        let saved = self.snapshot(mode, env, next);
        let ok = self.bind_pattern(mode, pattern, &value, env, next)?;
        if !ok {
            self.restore(mode, env, next, saved);
            return Ok(Some(true));
        }
        let go_on = self.walk(mode, std::mem::take(todo), env, next, emit);
        self.restore(mode, env, next, saved);
        Ok(Some(go_on?))
    }

    /// The variables a pattern assigns, `None` per component already
    /// assigned; `None` overall when the pattern is not an assignable shape.
    fn targets(
        &self,
        mode: Mode,
        pattern: &KeraRef,
        env: &nixie_tla::Env,
        next: &Assignment,
    ) -> Option<Vec<Option<Name>>> {
        match (mode, pattern.as_ref()) {
            (Mode::Action, Kera::Prime(inner)) => {
                self.plain_targets(inner, |n| (!next.contains_key(n)).then(|| n.clone()))
            }
            (Mode::Init, _) => {
                self.plain_targets(pattern, |n| (!env.contains_key(n)).then(|| n.clone()))
            }
            _ => None,
        }
    }

    /// A variable, or a tuple of variables and tuples, under a prime:
    /// `free(n)` says whether `n` is still to be assigned.
    fn plain_targets(
        &self,
        t: &KeraRef,
        free: impl Fn(&Name) -> Option<Name> + Copy,
    ) -> Option<Vec<Option<Name>>> {
        match t.as_ref() {
            Kera::Var(nm) if self.vars.contains(nm) => Some(vec![free(nm)]),
            Kera::Tuple(xs) => {
                let mut out = Vec::new();
                for x in xs {
                    out.extend(self.plain_targets(x, free)?);
                }
                Some(out)
            }
            _ => None,
        }
    }

    /// Bind `pattern` to `value`, component-wise; an already assigned
    /// component is compared instead. `false` when a comparison fails or
    /// the shapes differ (the conjunct is false on this branch).
    fn bind_pattern(
        &mut self,
        mode: Mode,
        pattern: &KeraRef,
        value: &Value,
        env: &mut nixie_tla::Env,
        next: &mut Assignment,
    ) -> Result<bool, Stuck> {
        let inner = match (mode, pattern.as_ref()) {
            (Mode::Action, Kera::Prime(inner)) => inner,
            _ => pattern,
        };
        self.bind_plain(mode, inner, value, env, next)
    }

    fn bind_plain(
        &mut self,
        mode: Mode,
        t: &KeraRef,
        value: &Value,
        env: &mut nixie_tla::Env,
        next: &mut Assignment,
    ) -> Result<bool, Stuck> {
        nixie_base::stack_guard!(Err(Stuck("stack budget exhausted".to_string())));
        match t.as_ref() {
            Kera::Var(n) => {
                let have = match mode {
                    Mode::Action => next.get(n),
                    Mode::Init => env.get(n),
                };
                match have {
                    Some(v) => Ok(v == value),
                    None => {
                        self.set(mode, n, value.clone(), env, next);
                        Ok(true)
                    }
                }
            }
            Kera::Tuple(xs) => {
                let parts: Vec<Value> = match value {
                    Value::Tuple(vs) => (**vs).clone(),
                    _ => return Ok(false),
                };
                if parts.len() != xs.len() {
                    return Ok(false);
                }
                for (x, v) in xs.iter().zip(parts.iter()) {
                    if !self.bind_plain(mode, x, v, env, next)? {
                        return Ok(false);
                    }
                }
                Ok(true)
            }
            _ => Ok(false),
        }
    }

    /// `x \in S`'s `x` when it is an unassigned variable (primed in an
    /// action).
    fn assignable(
        &self,
        mode: Mode,
        x: &KeraRef,
        env: &nixie_tla::Env,
        next: &Assignment,
    ) -> Option<Name> {
        match (mode, x.as_ref()) {
            (Mode::Action, Kera::Prime(inner)) => match inner.as_ref() {
                Kera::Var(nm) if self.vars.contains(nm) && !next.contains_key(nm) => {
                    Some(nm.clone())
                }
                _ => None,
            },
            (Mode::Init, Kera::Var(nm)) if self.vars.contains(nm) && !env.contains_key(nm) => {
                Some(nm.clone())
            }
            _ => None,
        }
    }

    fn set(
        &mut self,
        mode: Mode,
        name: &Name,
        v: Value,
        env: &mut nixie_tla::Env,
        next: &mut Assignment,
    ) {
        self.trail.push(name.clone());
        match mode {
            Mode::Action => {
                next.insert(name.clone(), v);
            }
            Mode::Init => {
                env.insert(name.clone(), v);
            }
        }
    }

    /// Where the trail stands: what a branch restores to.
    fn snapshot(&self, _mode: Mode, _env: &nixie_tla::Env, _next: &Assignment) -> usize {
        self.trail.len()
    }

    /// Unassign everything assigned since `mark`.
    fn restore(
        &mut self,
        mode: Mode,
        env: &mut nixie_tla::Env,
        next: &mut Assignment,
        mark: usize,
    ) {
        while self.trail.len() > mark {
            let Some(name) = self.trail.pop() else {
                break;
            };
            match mode {
                Mode::Action => {
                    next.remove(&name);
                    self.ev.unassigned(&name);
                }
                Mode::Init => {
                    env.remove(&name);
                }
            }
        }
    }

    /// The first variable not assigned, if any.
    fn unassigned(&self, mode: Mode, env: &nixie_tla::Env, next: &Assignment) -> Option<String> {
        let mut missing: Vec<&Name> = self
            .vars
            .iter()
            .filter(|v| match mode {
                Mode::Action => !next.contains_key(*v),
                Mode::Init => !env.contains_key(*v),
            })
            .collect();
        missing.sort();
        missing.first().map(|s| s.to_string())
    }

    /// Evaluate a term over what is assigned. `None` when it reads a
    /// variable the action has not assigned yet.
    fn eval(
        &mut self,
        mode: Mode,
        t: &KeraRef,
        env: &mut nixie_tla::Env,
        next: &mut Assignment,
    ) -> Result<Option<Value>, Stuck> {
        let out = match mode {
            Mode::Action => self.ev.eval_in(t, env, Some(next), &self.vars),
            Mode::Init => self.ev.eval_in(t, env, None, &self.vars),
        };
        self.known(mode, out)
    }

    /// `out`, or `None` where it reads a variable not assigned yet.
    fn known(
        &mut self,
        mode: Mode,
        out: Result<Value, EvalErrorKind>,
    ) -> Result<Option<Value>, Stuck> {
        match out {
            Ok(v) => Ok(Some(v)),
            // The first the conjunct read stays: the one a later evaluation
            // of the same conjunct reads is not more informative.
            Err(EvalErrorKind::Unassigned(n)) => {
                self.unassigned.get_or_insert(n);
                Ok(None)
            }
            // In `Init`, an unassigned variable is a free name.
            Err(EvalErrorKind::FreeName(n))
                if mode == Mode::Init && self.vars.contains(&Name::from(&n)) =>
            {
                self.unassigned.get_or_insert(n);
                Ok(None)
            }
            Err(e) => Err(e.into()),
        }
    }

    /// A conjunct's truth over what is assigned, or `None` when deciding it
    /// reads a variable the action has not assigned.
    fn decided(
        &mut self,
        mode: Mode,
        t: &KeraRef,
        env: &mut nixie_tla::Env,
        next: &mut Assignment,
    ) -> Result<Option<bool>, Stuck> {
        match self.eval(mode, t, env, next)? {
            Some(Value::Bool(b)) => Ok(Some(b)),
            Some(other) => Err(Stuck(format!(
                "a conjunct of the action is {}, not a boolean",
                other.kind()
            ))),
            None => Ok(None),
        }
    }

    /// A conjunct read as a guard: its truth over what is assigned.
    fn guard(
        &mut self,
        mode: Mode,
        t: &KeraRef,
        env: &mut nixie_tla::Env,
        next: &mut Assignment,
    ) -> Result<bool, Stuck> {
        match self.eval(mode, t, env, next)? {
            Some(Value::Bool(b)) => Ok(b),
            Some(other) => Err(Stuck(format!(
                "a conjunct of the action is {}, not a boolean",
                other.kind()
            ))),
            None => {
                // The variable the term read, where the evaluator named it;
                // else the first the action still leaves.
                let which = self
                    .unassigned
                    .clone()
                    .or_else(|| self.unassigned(mode, env, next))
                    .unwrap_or_default();
                Err(Stuck(format!(
                    "the conjunct `{}` reads `{which}{}` before the action assigns it; TLC \
                     requires each variable to be assigned (`x' = e`, `x' \\in S`) before \
                     it is read",
                    nixie_tla::describe(t),
                    if mode == Mode::Action { "'" } else { "" }
                )))
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::{Arc, Primes};
    use nixie_tla::{Kera, KeraRef, Name};

    /// An answer is the node's own, either way, and a node that answers for
    /// itself is known without one.
    /// A term that is gone leaves its address to the next one made.
    #[test]
    fn an_answer_is_of_the_term_asked_about_and_not_of_its_address() {
        let x = Kera::Var(Name::from("x")).rc();
        let primed = Kera::Prime(Arc::clone(&x)).rc();
        let mut g = super::Gen::new(Arc::default(), Arc::default());
        for i in 0..64 {
            let t = Kera::Not(Arc::clone(if i % 2 == 0 { &x } else { &primed })).rc();
            assert_eq!(g.has_prime(&t), i % 2 == 1);
            let y = Kera::Var(Name::from("y")).rc();
            let t = Kera::Not(if i % 2 == 0 { y } else { Arc::clone(&x) }).rc();
            assert_eq!(g.mentions(&t, &Name::from("x")), i % 2 == 1);
            // Nor of one the specification no longer has.
            let gone = Kera::Not(Arc::clone(if i % 2 == 0 { &x } else { &primed })).rc();
            let known = super::Primes::of([&gone]);
            drop(gone);
            let t = Kera::Not(Arc::clone(if i % 2 == 0 { &primed } else { &x })).rc();
            assert_ne!(known.get(&t), Some(i % 2 == 1));
        }
    }

    #[test]
    fn a_node_s_answer_is_its_own() {
        let x = Kera::Var(Name::from("x")).rc();
        let primed = Kera::Prime(Arc::clone(&x)).rc();
        let mut primes = Primes::default();
        assert_eq!(primes.get(&x), Some(false));
        assert_eq!(primes.get(&primed), Some(true));
        let nodes: Vec<KeraRef> = (0..200)
            .map(|i| Kera::Not(Arc::clone(if i % 3 == 0 { &primed } else { &x })).rc())
            .collect();
        for (i, t) in nodes.iter().enumerate() {
            assert_eq!(primes.get(t), None);
            primes.insert(t, i % 3 == 0);
        }
        for (i, t) in nodes.iter().enumerate() {
            assert_eq!(primes.get(t), Some(i % 3 == 0));
        }
    }
}
