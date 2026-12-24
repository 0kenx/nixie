//! The steps of the search, kept by what the action that takes them read
//! ([`nixie_tla::reads`]).
//!
//! `Next` is walked down its disjunctions and quantifiers to **leaves**, each
//! an action under the values its binders have. What a leaf allows – its
//! successors, or none – is a function of what its walk read of the state, so
//! a state that answers those reads the same way takes the same steps, and
//! the walk is not made again. An action reads the few variables its guard
//! and its assignments name and leaves the rest as they are; most states a
//! search expands differ from one before them elsewhere, and most actions are
//! found disabled for a reason already seen.
//!
//! `UNCHANGED x` is no read of `x`: the successor is kept as having `x` as it
//! was, whatever that is. A walk that reads `x'` after it has read `x`.
//!
//! Nor is `[x EXCEPT ![i] = e]` a read of the rest of `x`: where a step makes
//! of `x` an update of what it was, what it changes is kept, and changed in
//! the `x` of the state that takes it. A specification that keeps its state in
//! one record writes every step this way, and read whole that record is
//! another in every state.
//!
//! The sets the quantifiers above the leaves choose from are kept the same
//! way, each a leaf of its own: a state is asked for all of them, and most
//! read little of it.
//!
//! What is kept only grows and is shared by the search's threads. Whether an
//! action's leaves are looked up at all is each thread's to judge, by trials
//! of it ([`super::reads::Gauge`]).

use super::names::StepId;
use super::reads::Gauge;
use nixie_tla::memo::Ident;
use nixie_tla::reads::{Distinct, Hashes, Read, Tree, Trees, Updates};
use nixie_tla::{Env, KeraRef, Map, Name, Value};
use std::cell::RefCell;
use std::hash::BuildHasher as _;
use std::sync::{Arc, Mutex, MutexGuard};

/// An action under its binders' values: what a walk of it depends on besides
/// the state.
pub(super) struct Place<'a> {
    /// The action, held so that its address is its own.
    pub(super) t: &'a KeraRef,
    /// The step's name in force there, and whether it is inside one action.
    pub(super) action: Option<StepId>,
    pub(super) inside: bool,
    /// The binders the action mentions, and the values' hashes together.
    pub(super) under: &'a [(Name, Value)],
    pub(super) hash: u64,
}

impl Place<'_> {
    fn hash(&self) -> u64 {
        let at = Arc::as_ptr(self.t) as usize;
        nixie_tla::BuildHasher::default().hash_one((at, self.inside, self.hash))
    }
}

/// The hash of a binder's value.
pub(super) fn hash_of(n: &Name, v: &Value) -> u64 {
    nixie_tla::BuildHasher::default().hash_one((n.index(), v))
}

/// What the walks of one [`Place`] found.
pub(super) struct Leaf {
    hash: u64,
    t: KeraRef,
    action: Option<StepId>,
    inside: bool,
    under: Box<[(Name, Value)]>,
    tree: Tree<Taken>,
}

impl Leaf {
    fn is(&self, p: &Place<'_>) -> bool {
        Arc::ptr_eq(&self.t, p.t)
            && self.action == p.action
            && self.inside == p.inside
            && *self.under == *p.under
    }
}

/// What one walk found: the terms it evaluated, and its successors in order,
/// as numbers. A successor is its action, under [`ACTION`], and then each
/// variable the step assigns and does not leave as it was, by its place among
/// the variables, with the number of its value. Of a set a choice is made
/// from it is the set, under [`SET`].
pub(super) struct Taken {
    work: u32,
    to: Box<[(u32, u32)]>,
}

const ACTION: u32 = u32::MAX;

/// Before the number of a set a choice is made from, which is all its
/// [`Taken`] holds. No variable has this place.
const SET: u32 = u32::MAX - 1;

/// Of a variable's place: what follows is no value but how many entries of
/// the variable's are replaced, and then the numbers of each one's path, a
/// tuple, and value.
const CHANGED: u32 = 1 << 31;

/// A successor. The variables are those the step assigns and does not leave
/// as they were.
pub(super) struct Successor {
    pub(super) action: Option<StepId>,
    /// With what it changes of the variable, where it is an update of it.
    pub(super) vars: Vec<(Name, Value, Option<Updates>)>,
}

impl Taken {
    pub(super) fn work(&self) -> u64 {
        u64::from(self.work)
    }
}

/// The steps kept, for every thread of a search.
pub(crate) struct Steps {
    leaves: Mutex<hashbrown::HashTable<Arc<Leaf>>>,
    /// A quantifier's conjunction with its first conjuncts decided, by node
    /// and count: one term for the threads, whose leaves are then the same.
    rest: Mutex<Map<(usize, usize), KeraRef>>,
    /// The branches of the leaves' trees, and the values read and assigned.
    of: Trees<Taken>,
}

fn locked<T>(m: &Mutex<T>) -> MutexGuard<'_, T> {
    m.lock().unwrap_or_else(|e| e.into_inner())
}

impl Steps {
    pub(super) fn new(values: Arc<Distinct>) -> Self {
        Self {
            leaves: Mutex::default(),
            rest: Mutex::default(),
            of: Trees::new(values),
        }
    }

    /// The conjunction `at` with its first `skip` conjuncts left out, as the
    /// first thread to ask made it.
    pub(super) fn rest(&self, at: (usize, usize), make: impl FnOnce() -> KeraRef) -> KeraRef {
        Arc::clone(locked(&self.rest).entry(at).or_insert_with(make))
    }

    /// The leaf at `p`, made if there is room.
    fn leaf(&self, p: &Place<'_>, hash: u64) -> Option<Arc<Leaf>> {
        let mut leaves = locked(&self.leaves);
        if let Some(l) = leaves.find(hash, |l| l.hash == hash && l.is(p)) {
            return Some(Arc::clone(l));
        }
        if self.of.values().full() {
            return None;
        }
        let leaf = Arc::new(Leaf {
            hash,
            t: Arc::clone(p.t),
            action: p.action,
            inside: p.inside,
            under: p.under.into(),
            tree: Tree::default(),
        });
        self.of
            .values()
            .add(size_of::<Leaf>() + size_of_val::<[_]>(&leaf.under));
        leaves.insert_unique(hash, Arc::clone(&leaf), |l| l.hash);
        Some(leaf)
    }
}

/// The values a thread made last of others by a kept step's changes. A
/// variable of few values is given the same one again for state after state,
/// and one allocation of it need not be read to be told from another.
struct Changed(Box<[Option<Made>]>);

struct Made {
    /// What was changed, held for its address to stay its own.
    from: Value,
    /// Where the changes are kept: they stay there while the search runs.
    by: usize,
    to: Value,
}

/// How many values a [`Changed`] holds.
const CHANGED_HELD: usize = 1 << 12;

impl Default for Changed {
    fn default() -> Self {
        Self((0..CHANGED_HELD).map(|_| None).collect())
    }
}

impl Changed {
    /// `from` with `changes` made: the numbers of each one's path and value
    /// among `values`.
    fn of(&mut self, from: &Value, changes: &[(u32, u32)], values: &Distinct) -> Option<Value> {
        let id = Ident::of(from);
        let by = changes.as_ptr() as usize;
        let slot = id.map_or(0, |id| id.hash64()) ^ Ident::At(by).hash64().rotate_left(7);
        let slot = &mut self.0[(slot >> 32) as usize % CHANGED_HELD];
        if let Some(made) = slot
            && made.by == by
            && id.is_some()
            && Ident::of(&made.from) == id
        {
            return Some(made.to.clone());
        }
        let mut to = from.clone();
        for (path, v) in changes {
            let Value::Tuple(path) = values.value(*path)? else {
                return None;
            };
            nixie_tla::eval::update_at(&mut to, path, values.value(*v)?.clone()).ok()?;
        }
        *slot = Some(Made {
            from: from.clone(),
            by,
            to: to.clone(),
        });
        Some(to)
    }
}

/// One thread's view of the [`Steps`].
pub(super) struct Mine {
    pub(super) all: Arc<Steps>,
    /// The variables, in the order their places number them.
    vars: Box<[Name]>,
    /// The leaves this thread has met, and where by hash.
    leaves: Vec<Arc<Leaf>>,
    by_hash: hashbrown::HashTable<usize>,
    /// Per action, by its node: whether keeping its steps pays.
    pub(super) nodes: Map<usize, Gauge>,
    /// The answers of the state expanded.
    hashes: RefCell<Hashes>,
    changed: RefCell<Changed>,
}

impl Mine {
    pub(super) fn new(all: Arc<Steps>, vars: &nixie_tla::Set<Name>) -> Self {
        Self {
            all,
            vars: vars.iter().cloned().collect(),
            leaves: Vec::new(),
            by_hash: hashbrown::HashTable::new(),
            nodes: Map::default(),
            hashes: RefCell::default(),
            changed: RefCell::default(),
        }
    }

    /// The steps of another state are asked for from here on.
    pub(super) fn new_state(&mut self) {
        self.hashes.get_mut().new_state();
    }

    /// The leaf at `p`, by its place among this thread's.
    pub(super) fn leaf(&mut self, p: &Place<'_>) -> Option<usize> {
        let hash = p.hash();
        let leaves = &self.leaves;
        if let Some(i) = self
            .by_hash
            .find(hash, |i| leaves[*i].hash == hash && leaves[*i].is(p))
        {
            return Some(*i);
        }
        let i = self.leaves.len();
        self.leaves.push(self.all.leaf(p, hash)?);
        let leaves = &self.leaves;
        self.by_hash.insert_unique(hash, i, |i| leaves[*i].hash);
        Some(i)
    }

    /// What a walk of `leaf` that read of `env` what one made here would has
    /// found, and how many reads were tried.
    pub(super) fn find(&self, leaf: usize, env: &Env) -> (Option<&Taken>, usize) {
        let tree = &self.leaves[leaf].tree;
        self.all
            .of
            .find(tree, env, None, &mut self.hashes.borrow_mut())
    }

    /// The action of the first of the successors `to`, what it assigns, and
    /// the successors after it.
    #[allow(clippy::type_complexity)]
    fn first(to: &[(u32, u32)]) -> Option<(Option<StepId>, &[(u32, u32)], &[(u32, u32)])> {
        let ((_, action), rest) = to.split_first()?;
        let n = rest
            .iter()
            .position(|(at, _)| *at == ACTION)
            .unwrap_or(rest.len());
        let (vars, rest) = rest.split_at(n);
        Some(((*action != ACTION).then_some(*action), vars, rest))
    }

    /// Each successor of `taken`: its action, and what it assigns. Stops where
    /// `each` returns `false`, and returns that.
    pub(super) fn successors<'s>(
        &'s self,
        taken: &'s Taken,
        env: &Env,
        each: &mut dyn FnMut(Option<StepId>, &mut dyn Iterator<Item = (&'s Name, Value)>) -> bool,
    ) -> Option<bool> {
        let mut to = &*taken.to;
        while let Some((action, vars, rest)) = Self::first(to) {
            let mut left = vars;
            let mut one = || {
                let ((at, v), rest) = left.split_first()?;
                let values = self.all.of.values();
                if at & CHANGED == 0 {
                    left = rest;
                    return Some((self.vars.get(*at as usize)?, values.value(*v)?.clone()));
                }
                let n = self.vars.get((at & !CHANGED) as usize)?;
                let (changes, rest) = rest.split_at_checked(*v as usize)?;
                let to = self.changed.borrow_mut().of(env.get(n)?, changes, values)?;
                left = rest;
                Some((n, to))
            };
            let go_on = each(action, &mut std::iter::from_fn(&mut one));
            if !left.is_empty() {
                return None;
            }
            if !go_on {
                return Some(false);
            }
            to = rest;
        }
        Some(true)
    }

    /// Keep that a walk of `leaf` in `env` evaluated `work` terms, read
    /// `reads` and found `to`.
    #[allow(clippy::cast_possible_truncation)]
    pub(super) fn keep(
        &mut self,
        leaf: usize,
        reads: &[Arc<Read>],
        env: &Env,
        work: u64,
        to: &[Successor],
    ) {
        let values = self.all.of.values();
        if values.full() {
            return;
        }
        let mut numbers = Vec::with_capacity(to.iter().map(|s| 1 + s.vars.len()).sum());
        for s in to {
            numbers.push((ACTION, s.action.unwrap_or(ACTION)));
            for (n, v, changes) in &s.vars {
                let Some(at) = self.vars.iter().position(|m| m == n) else {
                    return;
                };
                if let Some(changes) = changes {
                    numbers.push((at as u32 | CHANGED, changes.len() as u32));
                    for (path, v) in changes {
                        let path = values.number(&Value::tuple(path.clone()));
                        let (Some(path), Some(v)) = (path, values.number(v)) else {
                            return;
                        };
                        numbers.push((path, v));
                    }
                } else if let Some(v) = values.number(v) {
                    numbers.push((at as u32, v));
                } else {
                    return;
                }
            }
        }
        self.put(leaf, reads, env, work, numbers);
    }

    /// The set kept as `taken`, by [`Self::keep_set`].
    pub(super) fn set(&self, taken: &Taken) -> Option<&Value> {
        match *taken.to {
            [(SET, v)] => self.all.of.values().value(v),
            _ => None,
        }
    }

    /// Keep that `leaf`, a set a choice is made from, was found to be `set` in
    /// `env` by evaluating `work` terms that read `reads`.
    pub(super) fn keep_set(
        &mut self,
        leaf: usize,
        reads: &[Arc<Read>],
        env: &Env,
        work: u64,
        set: &Value,
    ) {
        let values = self.all.of.values();
        if values.full() {
            return;
        }
        if let Some(v) = values.number(set) {
            self.put(leaf, reads, env, work, vec![(SET, v)]);
        }
    }

    fn put(&mut self, leaf: usize, reads: &[Arc<Read>], env: &Env, work: u64, to: Vec<(u32, u32)>) {
        let own = size_of_val::<[_]>(&to);
        let taken = Taken {
            work: u32::try_from(work).unwrap_or(u32::MAX),
            to: to.into(),
        };
        let tree = &self.leaves[leaf].tree;
        if self
            .all
            .of
            .keep(tree, reads, taken, env, None, self.hashes.get_mut())
        {
            self.all.of.values().add(own);
        }
    }
}
