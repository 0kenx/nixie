//! Binders named by their height, so that two copies of a term are one
//! ([`Canonical`]).
//!
//! The lowering gives every binder a name of its own, which makes inlining
//! free of capture and keeps the copies of an inlined body apart: they are
//! the same but for `x_12` and `x_57`, and hash-consing finds nothing equal
//! in them. On a large model five nodes in six were such copies.
//!
//! Once a term is lowered and nothing more is substituted into it, a binder
//! can be called by its **height**: one more than the highest binder in what
//! it binds over. A binder around another is then the higher of the two, so
//! no name is bound twice on one path, and an occurrence below several
//! binders names the one it did. That is all evaluation asks – an
//! environment is a stack of scopes – and copies are then equal.
//!
//! # What keeps its name
//!
//! * A binder over a `'` or an `ENABLED`. The successor enumeration walks
//!   what follows a conjunct inside it, once per member: a `LET` or an `\E`
//!   there that took the name would be read by the next member.
//! * In a next-state action, a quantifier that its splitting into instances
//!   crosses ([`Canonical::apart`]): two alike, and it splits nothing.
//! * A name free in the term, whoever binds it elsewhere.
//! * What the body of a recursive operator reads beyond its parameters: the
//!   names bound around the call, which the term with the call binds.
//! * Everything in such a body ([`Canonical::share`]): a `LET` among those
//!   names is evaluated inside the body, under its binders.
//!
//! An initial predicate is enumerated with no `'` to tell by, and is not to
//! be passed through here.

use super::shared::Shared;
use super::{HashMap, rebuild_renamed};
use crate::eval::{Map, Set, is_leaf, merged, no_names, with_name, without};
use crate::kera::{Kera, KeraRef, Name, RecDef};
use std::sync::Arc;

/// How often the heights are read over again before the names are left as
/// they are: a name bound at two nodes takes the higher of two heights, which
/// can raise what is around the other. A name bound within itself never
/// settles.
const ROUNDS: usize = 8;

/// The terms of one consumer, each distinct node of them made once.
pub struct Canonical {
    nodes: Shared,
    /// The names read by a recursive operator's body and bound around its
    /// calls.
    dynamic: Set<Name>,
}

/// What is read of a node before anything is renamed.
struct Read {
    /// Its free names, in [`Analysis::lists`].
    names: u32,
    /// The highest binder at or below it, and in the lowest bit whether it
    /// mentions `'` or `ENABLED`.
    height: u32,
}

/// The nodes of a term that are no leaves, each read once.
#[derive(Default)]
struct Analysis {
    nodes: Map<*const Kera, Read>,
    lists: Vec<Arc<[Name]>>,
    by_list: Map<Arc<[Name]>, u32>,
    /// The height of each bound name.
    heights: Map<Name, u32>,
    /// The names bound over a `'`.
    kept: Set<Name>,
    /// Whether the heights settled.
    settled: bool,
}

impl Analysis {
    fn of(term: &KeraRef) -> Self {
        let mut a = Self::default();
        for _ in 0..ROUNDS {
            a.nodes.clear();
            if !a.round(term) {
                a.settled = true;
                break;
            }
        }
        a
    }

    /// Keep the names of the quantifiers that the splitting of an action into
    /// its instances crosses: those reached through conjunctions,
    /// disjunctions, `IF`s and one another, over a `'` or not.
    fn keep_crossed(&mut self, action: &KeraRef) {
        let mut seen: Set<*const Kera> = Set::default();
        let mut stack = vec![action];
        while let Some(t) = stack.pop() {
            if !seen.insert(Arc::as_ptr(t)) {
                continue;
            }
            match t.as_ref() {
                Kera::And(_) | Kera::Or(_) | Kera::Ite(..) => stack.extend(t.children()),
                Kera::Exists { var, body, .. } => {
                    self.kept.insert(var.clone());
                    stack.push(body);
                }
                _ => {}
            }
        }
    }

    /// The free names of `t`.
    fn free(&self, t: &KeraRef) -> Arc<[Name]> {
        match t.as_ref() {
            Kera::Var(n) => with_name(no_names(), n),
            _ => self
                .nodes
                .get(&Arc::as_ptr(t))
                .map_or_else(no_names, |r| Arc::clone(&self.lists[r.names as usize])),
        }
    }

    /// Read every node of `term` with the heights as they are; whether one
    /// was raised.
    #[allow(clippy::cast_possible_truncation)]
    fn round(&mut self, term: &KeraRef) -> bool {
        let mut raised = false;
        let mut stack: Vec<(&KeraRef, bool)> = vec![(term, false)];
        while let Some((t, below)) = stack.pop() {
            let at = Arc::as_ptr(t);
            if is_leaf(t) || self.nodes.contains_key(&at) {
                continue;
            }
            if !below {
                stack.push((t, true));
                stack.extend(t.children().map(|c| (c, false)));
                continue;
            }
            let mut names = no_names();
            let mut height = 0;
            let mut primed = matches!(t.as_ref(), Kera::Prime(_) | Kera::Enabled(_));
            for c in t.children() {
                if let Kera::Var(n) = c.as_ref() {
                    names = with_name(names, n);
                } else if let Some(r) = self.nodes.get(&Arc::as_ptr(c)) {
                    names = merged(&names, &self.lists[r.names as usize]);
                    height = height.max(r.height >> 1);
                    primed |= r.height & 1 == 1;
                }
            }
            let bound = t.binders();
            if !bound.is_empty() {
                names = without(names, &bound);
                for b in bound {
                    if primed {
                        self.kept.insert(b.clone());
                        continue;
                    }
                    // Raised, it may be that a node read before is around
                    // another that binds the name; new, none is.
                    let known = self.heights.entry(b.clone()).or_insert(0);
                    if *known < height + 1 {
                        raised |= *known > 0;
                        *known = height + 1;
                    }
                    height = *known;
                }
            }
            let lists = &mut self.lists;
            let names = *self.by_list.entry(names).or_insert_with_key(|n| {
                lists.push(Arc::clone(n));
                lists.len() as u32 - 1
            });
            self.nodes.insert(
                at,
                Read {
                    names,
                    height: height << 1 | u32::from(primed),
                },
            );
        }
        raised
    }
}

impl Canonical {
    /// Nothing made yet, for terms that call the operators of `recursive`
    /// and no others.
    #[must_use]
    pub fn new<'d>(recursive: impl IntoIterator<Item = &'d RecDef>) -> Self {
        let mut dynamic: Set<Name> = Set::default();
        for d in recursive {
            let free = Analysis::of(&d.body).free(&d.body);
            dynamic.extend(free.iter().filter(|n| !d.params.contains(n)).cloned());
        }
        Self {
            nodes: Shared::default(),
            dynamic,
        }
    }

    /// `term` with its binders named by their heights, and each node of it
    /// that an earlier term has the earlier one's.
    pub fn name(&mut self, term: &KeraRef) -> KeraRef {
        self.renamed(term, Analysis::of(term), &Set::default()).0
    }

    /// As [`Self::name`], for a term read by the identity of its nodes: one
    /// that mentions `'` is made for this term alone, and where those of
    /// `asked` went is answered. Of the others of `asked` nothing is said:
    /// one node may stand for several.
    pub fn apart(
        &mut self,
        term: &KeraRef,
        asked: &Set<*const Kera>,
    ) -> (KeraRef, Map<*const Kera, KeraRef>) {
        let mut read = Analysis::of(term);
        read.keep_crossed(term);
        self.renamed(term, read, asked)
    }

    fn renamed(
        &mut self,
        term: &KeraRef,
        read: Analysis,
        asked: &Set<*const Kera>,
    ) -> (KeraRef, Map<*const Kera, KeraRef>) {
        let mut renames: HashMap<Name, Name> = HashMap::default();
        if read.settled {
            let free = read.free(term);
            for (n, h) in &read.heights {
                if !read.kept.contains(n) && !free.contains(n) && !self.dynamic.contains(n) {
                    renames.insert(n.clone(), Name::from(format!("%{h}")));
                }
            }
        }
        let primed: Set<*const Kera> = read
            .nodes
            .iter()
            .filter(|(_, r)| r.height & 1 == 1)
            .map(|(at, _)| *at)
            .collect();
        // Its table is as large as the one the term is made with.
        drop(read);
        self.make(term, &renames, &primed, asked)
    }

    /// `term` with every name as it is, and each node an earlier term has
    /// the earlier one's: for the body of a recursive operator.
    pub fn share(&mut self, term: &KeraRef) -> KeraRef {
        let none = HashMap::default();
        self.make(term, &none, &Set::default(), &Set::default()).0
    }

    fn make(
        &mut self,
        term: &KeraRef,
        renames: &HashMap<Name, Name>,
        alone: &Set<*const Kera>,
        asked: &Set<*const Kera>,
    ) -> (KeraRef, Map<*const Kera, KeraRef>) {
        let mut went: Map<*const Kera, KeraRef> = Map::default();
        let mut stack: Vec<(&KeraRef, bool)> = vec![(term, false)];
        while let Some((t, below)) = stack.pop() {
            let at = Arc::as_ptr(t);
            if went.contains_key(&at) {
                continue;
            }
            if !below && !is_leaf(t) {
                stack.push((t, true));
                stack.extend(t.children().map(|c| (c, false)));
                continue;
            }
            let new = match t.as_ref() {
                Kera::Var(n) => match renames.get(n) {
                    Some(to) => Kera::Var(to.clone()).rc(),
                    None => Arc::clone(t),
                },
                _ => {
                    let to = |c: &KeraRef| Arc::clone(went.get(&Arc::as_ptr(c)).unwrap_or(c));
                    let same = t.children().all(|c| Arc::ptr_eq(&to(c), c))
                        && !t.binders().into_iter().any(|b| renames.contains_key(b));
                    if same {
                        Arc::clone(t)
                    } else {
                        let kids: Vec<KeraRef> = t.children().map(to).collect();
                        rebuild_renamed(t, &kids, renames)
                    }
                }
            };
            let new = if alone.contains(&at) {
                new
            } else {
                self.nodes.one(new)
            };
            went.insert(at, new);
        }
        let root = Arc::clone(went.get(&Arc::as_ptr(term)).unwrap_or(term));
        went.retain(|at, _| asked.contains(at) && alone.contains(at));
        (root, went)
    }
}

#[cfg(test)]
mod tests {
    use super::Canonical;
    use crate::eval::{Env, Evaluator, RecursiveScope};
    use crate::kera::{Kera, KeraRef, Name, RecDef};
    use crate::value::Value;
    use std::sync::Arc;

    fn var(n: &str) -> KeraRef {
        Kera::Var(Name::from(n)).rc()
    }

    fn set(xs: &[i64]) -> KeraRef {
        Kera::SetEnum(xs.iter().map(|x| Kera::Int(x.to_string()).rc()).collect()).rc()
    }

    fn exists(v: &str, s: KeraRef, body: KeraRef) -> KeraRef {
        Kera::Exists {
            var: Name::from(v),
            set: s,
            body,
        }
        .rc()
    }

    fn eval(t: &KeraRef) -> Value {
        let vars = Arc::new(std::iter::once(Name::from("x")).collect());
        let mut env: Env = [(Name::from("x"), Value::Int(2))].into_iter().collect();
        match Evaluator::new().eval_in(t, &mut env, None, &vars) {
            Ok(v) => v,
            Err(e) => panic!("{e:?}"),
        }
    }

    /// `\E a \in {1, 2} : \E b \in {2, 3} : a = b`, under other names.
    fn nested(a: &str, b: &str) -> KeraRef {
        let eq = Kera::Eq(var(a), var(b)).rc();
        exists(a, set(&[1, 2]), exists(b, set(&[2, 3]), eq))
    }

    /// Two copies of a term under other names are one, and a binder keeps
    /// apart from the one it is around.
    #[test]
    fn copies_are_one_term() {
        let mut one = Canonical::new([]);
        let first = one.name(&nested("a_1", "b_2"));
        assert!(Arc::ptr_eq(&first, &one.name(&nested("a_7", "b_9"))));
        assert_eq!(eval(&first), Value::Bool(true));
        let Kera::Exists { var, body, .. } = first.as_ref() else {
            panic!("not the quantifier");
        };
        assert!(!body.binders().contains(&var));
        // The outer's occurrence is the outer's: another term.
        let eq = Kera::Eq(self::var("b"), self::var("b")).rc();
        let other = exists("a", set(&[1, 2]), exists("b", set(&[2, 3]), eq));
        assert!(!Arc::ptr_eq(&first, &one.name(&other)));
    }

    /// A `LET` and its occurrences move together.
    #[test]
    fn a_let_is_renamed_with_what_reads_it() {
        let term = |v: &str| {
            Kera::Let {
                var: Name::from(v),
                value: var("x"),
                body: exists("m", set(&[2]), Kera::Eq(var("m"), var(v)).rc()),
            }
            .rc()
        };
        let mut one = Canonical::new([]);
        let first = one.name(&term("v_1"));
        assert_eq!(eval(&first), Value::Bool(true));
        assert!(Arc::ptr_eq(&first, &one.name(&term("v_2"))));
    }

    /// A binder over a `'` keeps its name, and one free in the term.
    #[test]
    fn an_action_s_binder_keeps_its_name() {
        let step = Kera::Eq(Kera::Prime(var("x")).rc(), var("a")).rc();
        let guard = exists("g", set(&[1]), Kera::Eq(var("g"), var("a")).rc());
        let action = exists("a", set(&[1]), Kera::And(vec![guard, step]).rc());
        let mut one = Canonical::new([]);
        let named = one.name(&action);
        assert_eq!(named.binders(), [&Name::from("a")]);
        let Kera::Exists { body, .. } = named.as_ref() else {
            panic!("not the quantifier");
        };
        let guard = body.children().next().expect("the guard");
        assert_ne!(guard.binders(), [&Name::from("g")]);
        // `y = 1 /\ \E y \in {1} : y = 1`: one name, free and bound.
        let is = |v: &str| Kera::Eq(var(v), Kera::Int("1".into()).rc()).rc();
        let both = Kera::And(vec![is("y"), exists("y", set(&[1]), is("y"))]).rc();
        assert_eq!(one.name(&both), both);
    }

    /// A guard's quantifier in an action is crossed when the action is split
    /// into instances, and keeps its name; the same guard elsewhere does not.
    #[test]
    fn a_quantifier_an_action_is_split_by_keeps_its_name() {
        let guard = exists("g", set(&[2]), Kera::Eq(var("g"), var("x")).rc());
        let step = Kera::Eq(Kera::Prime(var("x")).rc(), var("x")).rc();
        let action = Kera::And(vec![Arc::clone(&guard), step]).rc();
        let mut one = Canonical::new([]);
        let (named, _) = one.apart(&action, &crate::eval::Set::default());
        assert_eq!(named, action);
        assert_ne!(one.name(&guard), guard);
    }

    /// What a recursive operator's body reads around its call is there for
    /// it: `\E k \in {2} : F(0) = 2`, with `F(n) == k`.
    #[test]
    fn a_name_read_by_a_recursive_body_is_kept() {
        let def = RecDef {
            name: Name::from("F"),
            params: vec![Name::from("n")],
            body: var("k"),
            closed: false,
        };
        let call = Kera::RecCall {
            name: Name::from("F"),
            args: vec![Kera::Int("0".into()).rc()].into(),
        }
        .rc();
        let term = exists("k", set(&[2]), Kera::Eq(call, var("x")).rc());
        let named = Canonical::new([&def]).name(&term);
        let _scope =
            RecursiveScope::enter(Arc::new(std::iter::once(("F".to_string(), def)).collect()));
        assert_eq!(eval(&named), Value::Bool(true));
    }
}
