//! Hash-consing for an evaluating consumer: a term lowered twice is one
//! term ([`Lowerer::with_shared_terms`]).
//!
//! Inlining lowers a definition's body at every use, and most of a large
//! model's nodes are the same few reads and records again: `cap[c].rights`
//! under a hundred operators. Whoever walks the lowered terms next – the
//! folder, the memo planner, the search – keeps something per node, so a
//! node made once is saved several times over.
//!
//! The table compares a node with those it holds by its children's
//! addresses, as decision-diagram packages do, which is enough because
//! children are shared before their parents. It holds a count of each node,
//! and forgets those nothing else holds as it grows.
//!
//! **Binders are named by height as their node is made**
//! ([`Lowerer::name_binders_by_height`]). Inlining names each binder apart,
//! which would keep two copies of one body from being one node. A name made
//! while lowering carries its number (`x#17`), and no name bound inside a
//! binder is older than the binder's own; so once its node is made, a
//! binder's occurrences are below the nodes whose newest free name is no
//! older than it, and only those are made again. The binder takes the name
//! `%h`, `h` one more than the highest bound below it. No `%h` is free in a
//! finished term, so none is captured where the term is spliced in. What
//! keeps its name is in [`super::Canonical`], which names what is left once
//! the whole is lowered.

use super::Lowerer;
use crate::kera::{Kera, KeraRef, Name};
use std::hash::{BuildHasher as _, Hash as _, Hasher as _};
use std::sync::Arc;

/// How far below a node just built others may be that were built with it:
/// the lowering makes a few nodes at a time (`a # b` is a negation of an
/// equality), and what is deeper was built, and shared, before.
const BUILT_WITH: usize = 8;
/// The size under which the table is not swept.
const SMALL: usize = 1 << 12;

/// What is asked of a node again and again, read once from its children's.
#[derive(Clone, Copy, Default)]
struct Facts {
    /// The number of the newest name free in it ([`number`]), or more; 0 for
    /// none.
    newest: u32,
    /// Above the two bits of [`PRIME`] and [`KEEPS`], the height of the
    /// highest binder in it.
    rest: u32,
}

/// The node mentions `'`.
const PRIME: u32 = 1;
/// A binder over the node keeps its name: it mentions `'` or `ENABLED`, or
/// calls a recursive operator, whose body may read the name.
const KEEPS: u32 = 2;

impl Facts {
    /// Whether it mentions `'`.
    fn prime(self) -> bool {
        self.rest & PRIME != 0
    }

    /// Whether a binder over it keeps its name.
    fn keeps(self) -> bool {
        self.rest & KEEPS != 0
    }

    /// The height of the highest binder in it.
    fn height(self) -> u32 {
        self.rest >> 2
    }

    /// Of `t`, whose children's are `of`.
    fn read(t: &Kera, mut of: impl FnMut(&KeraRef) -> Self) -> Self {
        let (mut newest, mut height, mut flags) = (0, 0, 0);
        match t {
            Kera::Var(n) => newest = number(n).unwrap_or(0),
            Kera::Prime(_) => flags = PRIME | KEEPS,
            Kera::Enabled(_) | Kera::RecCall { .. } => flags = KEEPS,
            _ => {}
        }
        for c in t.children() {
            let c = of(c);
            newest = newest.max(c.newest);
            height = height.max(c.height());
            flags |= c.rest & (PRIME | KEEPS);
        }
        #[allow(clippy::cast_possible_truncation)]
        let bound = t.binders().len() as u32;
        Self {
            newest,
            rest: (height + bound) << 2 | flags,
        }
    }
}

/// The number of a name made while lowering ([`Lowerer::fresh_name`]).
fn number(n: &Name) -> Option<u32> {
    n.as_str().rsplit_once('#')?.1.parse().ok()
}

/// The nodes lowered so far, one of each.
#[derive(Default)]
pub(crate) struct Shared {
    nodes: hashbrown::HashTable<(KeraRef, Facts)>,
    /// The size the table is swept at.
    sweep_at: usize,
    /// Whether the facts of a node are read as it is made.
    facts: bool,
    /// Whether binders are named by height.
    pub(crate) by_height: bool,
}

impl Shared {
    /// The facts of `t`, the table's if it is there.
    fn facts(&self, t: &KeraRef) -> Facts {
        let known = |t: &KeraRef| match t.as_ref() {
            Kera::Value(_) => Some(Facts::default()),
            _ => self
                .nodes
                .find(Self::hash(t), |(k, _)| Arc::ptr_eq(k, t))
                .map(|(_, f)| *f),
        };
        if let Some(f) = known(t) {
            return f;
        }
        let mut read: crate::eval::Map<*const Kera, Facts> = crate::eval::Map::default();
        let mut stack = vec![(t, false)];
        while let Some((t, below)) = stack.pop() {
            let at = Arc::as_ptr(t);
            if read.contains_key(&at) {
                continue;
            }
            if let Some(f) = known(t) {
                read.insert(at, f);
            } else if below {
                let of = |c: &KeraRef| read.get(&Arc::as_ptr(c)).copied().unwrap_or_default();
                let f = Facts::read(t, of);
                read.insert(at, f);
            } else {
                stack.push((t, true));
                stack.extend(t.children().map(|c| (c, false)));
            }
        }
        read.get(&Arc::as_ptr(t)).copied().unwrap_or_default()
    }

    /// `t` with what it binds named by height, where nothing but evaluation
    /// reads the name. `t`'s children are of the table.
    fn close(&mut self, t: KeraRef) -> KeraRef {
        let bound = t.binders();
        let Some(oldest) = bound.iter().map(|b| number(b)).min().flatten() else {
            return t;
        };
        let facts = self.facts(&t);
        if facts.keeps() {
            return t;
        }
        #[allow(clippy::cast_possible_truncation)]
        let below = facts.height() - bound.len() as u32;
        let renames: super::HashMap<Name, Name> = bound
            .into_iter()
            .zip(below + 1..)
            .map(|(b, h)| (b.clone(), Name::by_height(h)))
            .collect();
        let mut went: crate::eval::Map<*const Kera, KeraRef> = crate::eval::Map::default();
        let mut stack: Vec<(&KeraRef, bool)> = t.children().map(|c| (c, false)).collect();
        let to = |went: &crate::eval::Map<*const Kera, KeraRef>, c: &KeraRef| {
            Arc::clone(went.get(&Arc::as_ptr(c)).unwrap_or(c))
        };
        while let Some((c, below)) = stack.pop() {
            let at = Arc::as_ptr(c);
            if went.contains_key(&at) {
                continue;
            }
            let new = if let Kera::Var(n) = c.as_ref() {
                match renames.get(n) {
                    Some(to) => self.one(Kera::Var(to.clone()).rc()),
                    None => Arc::clone(c),
                }
            } else if below {
                let kids: Vec<KeraRef> = c.children().map(|k| to(&went, k)).collect();
                if kids
                    .iter()
                    .zip(c.children())
                    .all(|(a, b)| Arc::ptr_eq(a, b))
                {
                    Arc::clone(c)
                } else {
                    self.one(super::rebuild(c, true, &kids))
                }
            } else if self.facts(c).newest < oldest {
                Arc::clone(c)
            } else {
                stack.push((c, true));
                stack.extend(c.children().map(|k| (k, false)));
                continue;
            };
            went.insert(at, new);
        }
        let kids: Vec<KeraRef> = t.children().map(|c| to(&went, c)).collect();
        super::rebuild_renamed(&t, &kids, &renames)
    }

    /// Hold `t` as itself, whatever it is equal to: an action, which is
    /// marked by its identity.
    fn apart(&mut self, t: &KeraRef) {
        let hash = Self::hash(t);
        if self.nodes.find(hash, |(k, _)| Arc::ptr_eq(k, t)).is_none() {
            let facts = self.facts(t);
            self.insert(hash, Arc::clone(t), facts);
        }
    }

    /// Forget the nodes nothing else holds, and with each those only it held.
    /// The table does not grow before it is swept, and then only if more than
    /// half of it is held.
    fn sweep(&mut self) {
        let mut dead: Vec<KeraRef> = self
            .nodes
            .extract_if(|(k, _)| Arc::strong_count(k) == 1)
            .map(|(k, _)| k)
            .collect();
        while let Some(t) = dead.pop() {
            let kids: Vec<KeraRef> = t.children().cloned().collect();
            drop(t);
            for c in kids {
                // Held here, and by the table if it is there.
                match Arc::strong_count(&c) {
                    1 => dead.push(c),
                    2 => {
                        let at = |(k, _): &(KeraRef, Facts)| Arc::ptr_eq(k, &c);
                        if let Ok(e) = self.nodes.find_entry(Self::hash(&c), at) {
                            drop(e.remove());
                            dead.push(c);
                        }
                    }
                    _ => {}
                }
            }
        }
        let room = self.nodes.capacity();
        self.sweep_at = if self.nodes.len() > room / 2 {
            self.nodes
                .reserve(room - self.nodes.len() + 1, |(k, _)| Self::hash(k));
            self.nodes.capacity()
        } else {
            room
        };
    }

    fn insert(&mut self, hash: u64, t: KeraRef, facts: Facts) {
        if self.nodes.len() >= self.sweep_at.max(SMALL) {
            self.sweep();
        }
        self.nodes
            .insert_unique(hash, (t, facts), |(k, _)| Self::hash(k));
    }

    /// By what the node is and its children's addresses. The names a node
    /// binds and a leaf's text are in it; what else tells two nodes apart –
    /// which operator, which fields – only the comparison reads.
    fn hash(t: &Kera) -> u64 {
        let mut h = crate::eval::BuildHasher::default().build_hasher();
        std::mem::discriminant(t).hash(&mut h);
        match t {
            Kera::Var(n) | Kera::Str(n) => n.hash(&mut h),
            Kera::Int(d) => d.hash(&mut h),
            Kera::Bool(b) => b.hash(&mut h),
            _ => {
                for c in t.children() {
                    Arc::as_ptr(c).hash(&mut h);
                }
                for n in t.binders() {
                    n.hash(&mut h);
                }
            }
        }
        h.finish()
    }

    /// Whether two nodes with one hash are one: their children the same
    /// nodes first, so that the rest is read without going below them.
    fn same(a: &KeraRef, b: &KeraRef) -> bool {
        Arc::ptr_eq(a, b)
            || (a.children().len() == b.children().len()
                && a.children()
                    .zip(b.children())
                    .all(|(x, y)| Arc::ptr_eq(x, y))
                && a == b)
    }

    /// The node equal to `t` that the table holds: `t` itself if it is the
    /// first.
    #[cfg(test)]
    pub(crate) fn share(&mut self, t: KeraRef) -> KeraRef {
        self.share_below(t, BUILT_WITH, false)
    }

    /// `marking`: while the actions are marked. A quantifier may then be one
    /// that the splitting of `Next` crosses, and keeps its name.
    fn share_below(&mut self, t: KeraRef, depth: usize, marking: bool) -> KeraRef {
        // A value already computed stands as it is: a record and the function
        // it denotes are equal values of two spellings, and a trace writes
        // each by its own.
        if matches!(t.as_ref(), Kera::Value(_)) {
            return t;
        }
        // A child nothing but `t` holds was built with it and is not in the
        // table, which would hold it too.
        let fresh = |c: &KeraRef| Arc::strong_count(c) == 1;
        let t = if depth > 0 && t.children().any(fresh) {
            let kids: Vec<KeraRef> = t
                .children()
                .map(|c| {
                    if fresh(c) {
                        self.share_below(Arc::clone(c), depth - 1, marking)
                    } else {
                        Arc::clone(c)
                    }
                })
                .collect();
            if kids
                .iter()
                .zip(t.children())
                .all(|(k, c)| Arc::ptr_eq(k, c))
            {
                t
            } else {
                super::rebuild(&t, true, &kids)
            }
        } else {
            t
        };
        let crossed = marking && matches!(t.as_ref(), Kera::Exists { .. });
        let t = if self.by_height && !crossed {
            self.close(t)
        } else {
            t
        };
        self.one(t)
    }

    /// The node equal to `t` that the table holds, `t`'s children being of
    /// the table already.
    pub(crate) fn one(&mut self, t: KeraRef) -> KeraRef {
        if matches!(t.as_ref(), Kera::Value(_)) {
            return t;
        }
        let hash = Self::hash(&t);
        if let Some((known, _)) = self.nodes.find(hash, |(k, _)| Self::same(k, &t)) {
            return Arc::clone(known);
        }
        let facts = if self.facts {
            Facts::read(&t, |c| self.facts(c))
        } else {
            Facts::default()
        };
        self.insert(hash, Arc::clone(&t), facts);
        t
    }
}

/// Whether a node is a value's by its kind, and so no action: the marks a
/// step is named by ([`super::ActionMark`]) are read at the disjuncts of
/// `Next`, each its own node wherever another reads the same.
fn is_a_value_s(t: &Kera) -> bool {
    matches!(
        t,
        Kera::Var(_)
            | Kera::Int(_)
            | Kera::Str(_)
            | Kera::FunApp(..)
            | Kera::Tuple(_)
            | Kera::Record(_)
            | Kera::SetEnum(_)
            | Kera::SetBin(..)
            | Kera::Filter { .. }
            | Kera::Map { .. }
            | Kera::FunDef { .. }
            | Kera::Except { .. }
            | Kera::Domain(_)
            | Kera::Range(..)
            | Kera::Arith(..)
            | Kera::Neg(_)
    )
}

impl Lowerer<'_> {
    /// Make each distinct node once: for a consumer that evaluates the
    /// terms (the explicit-state engine). Not for one that infers a type
    /// per node – the SMT encoder's `{}` is a set of integers in one place
    /// and of strings in another.
    #[must_use]
    pub fn with_shared_terms(mut self) -> Self {
        self.shared = Some(Shared {
            facts: true,
            ..Shared::default()
        });
        self
    }

    /// Whether the binders of what is lowered next are named by height as
    /// their nodes are made, where terms are shared: copies of one body are
    /// then not kept until [`super::Canonical`] merges them. Not for an
    /// `Init`, whose binders are enumerated.
    pub fn name_binders_by_height(&mut self, on: bool) {
        if let Some(s) = self.shared.as_mut() {
            s.by_height = on;
        }
    }

    /// Whether `t` mentions `'`, where terms are shared.
    pub(crate) fn known_prime(&self, t: &KeraRef) -> Option<bool> {
        self.shared.as_ref().map(|s| s.facts(t).prime())
    }

    /// Whether a mark on `t` could name a step: a node known to mention
    /// neither `'` nor `ENABLED` is no action.
    pub(crate) fn may_be_a_step(&self, t: &KeraRef) -> bool {
        self.shared.as_ref().is_none_or(|s| s.facts(t).keeps())
    }

    /// The one node equal to `t`, where terms are shared. While the actions
    /// are marked, only for a node that is a value's or mentions no `'`.
    pub(crate) fn share(&mut self, t: KeraRef) -> KeraRef {
        let marking = self.action_marks.is_some();
        let Some(s) = self.shared.as_mut() else {
            return t;
        };
        if marking && !is_a_value_s(&t) && s.facts(&t).keeps() {
            s.apart(&t);
            return t;
        }
        s.share_below(t, BUILT_WITH, marking)
    }
}

#[cfg(test)]
mod tests {
    use super::Shared;
    use crate::kera::{Kera, KeraRef, Name};
    use std::sync::Arc;

    fn read(f: &str, k: &str) -> KeraRef {
        Kera::FunApp(Kera::Var(Name::from(f)).rc(), Kera::Str(Name::from(k)).rc()).rc()
    }

    /// Two builds of one term are one node, down to the leaves built with
    /// them; another term is another.
    #[test]
    fn a_term_built_twice_is_one_node() {
        let mut s = Shared::default();
        let a = s.share(Kera::Not(Kera::Eq(read("r", "x"), read("r", "y")).rc()).rc());
        let b = s.share(Kera::Not(Kera::Eq(read("r", "x"), read("r", "y")).rc()).rc());
        assert!(Arc::ptr_eq(&a, &b));
        let x = s.share(read("r", "x"));
        let Kera::Not(eq) = a.as_ref() else {
            panic!("not the negation");
        };
        assert!(eq.children().any(|c| Arc::ptr_eq(c, &x)));
        assert!(!Arc::ptr_eq(&x, &s.share(read("r", "y"))));
        // One operand order is not another, nor one operator another.
        let sum = |op| Kera::Cmp(op, Arc::clone(&x), Arc::clone(&x)).rc();
        let lt = s.share(sum(crate::kera::CmpOp::Lt));
        assert!(!Arc::ptr_eq(&lt, &s.share(sum(crate::kera::CmpOp::Le))));
        assert!(Arc::ptr_eq(&lt, &s.share(sum(crate::kera::CmpOp::Lt))));
    }

    /// A record and the function it denotes are equal and spelled apart: a
    /// value of the one is not handed out for the other.
    #[test]
    fn a_value_keeps_its_spelling() {
        use crate::value::{Fields, Value};
        let mut fields = Fields::new();
        fields.insert(Name::from("a"), Value::Int(1));
        let record = Value::Record(Arc::new(fields));
        let map = Value::fun([(Value::str("a"), Value::Int(1))].into_iter().collect());
        assert_eq!(record, map);
        let mut s = Shared::default();
        let first = s.share(Kera::Value(Box::new(record)).rc());
        let second = s.share(Kera::Value(Box::new(map)).rc());
        assert!(!Arc::ptr_eq(&first, &second));
    }

    /// What nothing else holds is forgotten as the table grows.
    #[test]
    fn a_node_nobody_holds_is_forgotten() {
        let mut s = Shared::default();
        let kept = s.share(read("kept", "x"));
        for i in 0..4 * super::SMALL {
            s.share(Kera::Int(i.to_string()).rc());
        }
        assert!(s.nodes.len() <= 2 * super::SMALL);
        assert!(Arc::ptr_eq(&kept, &s.share(read("kept", "x"))));
    }

    fn exists(v: &str, body: KeraRef) -> KeraRef {
        let set = Kera::SetEnum(vec![Kera::Int("1".into()).rc()]).rc();
        Kera::Exists {
            var: Name::from(v),
            set,
            body,
        }
        .rc()
    }

    fn by_height() -> Shared {
        Shared {
            facts: true,
            by_height: true,
            ..Shared::default()
        }
    }

    /// Two copies of a body inlined under names of their own are one node as
    /// soon as they are made, whatever free name they read; one over a `'` or
    /// a recursive call keeps its name, and so does what is around it.
    #[test]
    fn a_binder_is_named_by_height_as_it_is_made() {
        let var = |n: &str| Kera::Var(Name::from(n)).rc();
        let mut s = by_height();
        let mut copy = |a: &str, b: &str| {
            let eq = s.share(Kera::Eq(var(a), var(b)).rc());
            let read = s.share(Kera::Eq(var(b), var("k#1")).rc());
            let inner = s.share(exists(b, Kera::And(vec![eq, read]).rc()));
            s.share(exists(a, inner))
        };
        let first = copy("a#2", "b#3");
        assert!(Arc::ptr_eq(&first, &copy("a#14", "b#15")));
        assert_eq!(first.binders(), [&Name::from("%2")]);
        assert_eq!(s.facts(&first).newest, 1);
        // The one it reads is bound in its turn, above both.
        let outer = s.share(exists("k#1", Arc::clone(&first)));
        assert_eq!(outer.binders(), [&Name::from("%3")]);
        assert_eq!(s.facts(&outer).newest, 0);

        let call = Kera::RecCall {
            name: Name::from("F"),
            args: vec![].into(),
        };
        for keeps in [Kera::Prime(var("x")), call] {
            let inner = s.share(exists("c#20", keeps.rc()));
            assert_eq!(inner.binders(), [&Name::from("c#20")]);
            let outer = s.share(exists("d#19", inner));
            assert_eq!(outer.binders(), [&Name::from("d#19")]);
        }
    }

    /// What only a forgotten node held is forgotten with it: a table swept
    /// one layer at a time held most of what a large model's lowering had
    /// dropped.
    #[test]
    fn a_dropped_term_is_forgotten_to_its_leaves() {
        let mut s = Shared::default();
        let mut t = s.share(read("deep", "x"));
        for _ in 0..200 {
            t = s.share(Kera::Not(t).rc());
        }
        let kept = s.share(read("kept", "x"));
        drop(t);
        s.sweep();
        // `kept[x]` and its two leaves.
        assert_eq!(s.nodes.len(), 3);
        assert!(Arc::ptr_eq(&kept, &s.share(read("kept", "x"))));
    }
}
