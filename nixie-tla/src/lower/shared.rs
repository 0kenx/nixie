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

use super::Lowerer;
use crate::kera::{Kera, KeraRef};
use std::hash::{BuildHasher as _, Hash as _, Hasher as _};
use std::sync::Arc;

/// How far below a node just built others may be that were built with it:
/// the lowering makes a few nodes at a time (`a # b` is a negation of an
/// equality), and what is deeper was built, and shared, before.
const BUILT_WITH: usize = 8;
/// The size under which the table is not swept.
const SMALL: usize = 1 << 12;

/// The nodes lowered so far, one of each.
#[derive(Default)]
pub(crate) struct Shared {
    nodes: hashbrown::HashTable<KeraRef>,
    /// The size the table is swept at.
    sweep_at: usize,
}

impl Shared {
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
    pub(crate) fn share(&mut self, t: KeraRef) -> KeraRef {
        self.share_below(t, BUILT_WITH)
    }

    fn share_below(&mut self, t: KeraRef, depth: usize) -> KeraRef {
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
                        self.share_below(Arc::clone(c), depth - 1)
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
        self.one(t)
    }

    /// The node equal to `t` that the table holds, `t`'s children being of
    /// the table already.
    pub(crate) fn one(&mut self, t: KeraRef) -> KeraRef {
        if matches!(t.as_ref(), Kera::Value(_)) {
            return t;
        }
        let hash = Self::hash(&t);
        if let Some(known) = self.nodes.find(hash, |k| Self::same(k, &t)) {
            return Arc::clone(known);
        }
        if self.nodes.len() >= self.sweep_at.max(SMALL) {
            self.nodes.retain(|k| Arc::strong_count(k) > 1);
            self.sweep_at = 2 * self.nodes.len();
        }
        self.nodes
            .insert_unique(hash, Arc::clone(&t), |k| Self::hash(k));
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
        self.shared = Some(Shared::default());
        self
    }

    /// The one node equal to `t`, where terms are shared. While the actions
    /// are marked, only for a node that is a value's.
    pub(crate) fn share(&mut self, t: KeraRef) -> KeraRef {
        match self.shared.as_mut() {
            Some(s) if self.action_marks.is_none() || is_a_value_s(&t) => s.share(t),
            _ => t,
        }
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
}
