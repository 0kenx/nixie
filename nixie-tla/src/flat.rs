//! A lowered term as a flat array, for a thread that cannot be handed it.
//!
//! The lowered terms are `Rc` and carry memo tables of their own, so they
//! do not cross a thread: a search's threads each lowered the
//! specification again, at the whole cost of the first time. A
//! [`FlatTerm`] is the same nodes in an array, each after its children and
//! pointing to them by index – the order a thread rebuilds them in, as its
//! own `Rc`s and its own memo tables, at the cost of the copies and
//! nothing of the lowering. A node the terms share is one entry, so the
//! copy shares it as the original did.
//!
//! The two matches, [`Encoder::push`]'s over the kernel and
//! `Flat::to_kera`'s over the array, are exhaustive over the kernel: a
//! variant added to [`Kera`] stops the build here until it crosses, which
//! is the point of a closed kernel.

use crate::kera::{ArithOp, CmpOp, FoldOver, Kera, KeraRef, Name, SetOp};
use crate::memo::{MemoTable, SharedMemo};
use crate::value::Value;
use std::rc::Rc;

/// One node of a lowered term, its children by their index in the array.
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub enum Flat {
    /// A variable.
    Var(Name),
    /// The successor `x'`.
    Prime(u32),
    /// An integer, as written.
    Int(String),
    /// A string.
    Str(Name),
    /// `TRUE` or `FALSE`.
    Bool(bool),
    /// Negation.
    Not(u32),
    /// A conjunction.
    And(Vec<u32>),
    /// A disjunction.
    Or(Vec<u32>),
    /// `IF a THEN b ELSE c`.
    Ite(u32, u32, u32),
    /// `\A var \in set: body`.
    Forall {
        /// The bound variable.
        var: Name,
        /// The set.
        set: u32,
        /// The body.
        body: u32,
    },
    /// `\E var \in set: body`.
    Exists {
        /// The bound variable.
        var: Name,
        /// The set.
        set: u32,
        /// The body.
        body: u32,
    },
    /// `CHOOSE var: body`.
    ChooseUnbounded {
        /// The bound variable.
        var: Name,
        /// The body.
        body: u32,
    },
    /// `CHOOSE var \in set: body`.
    Choose {
        /// The bound variable.
        var: Name,
        /// The set.
        set: u32,
        /// The body.
        body: u32,
    },
    /// Equality.
    Eq(u32, u32),
    /// Membership.
    In(u32, u32),
    /// A set as written.
    SetEnum(Vec<u32>),
    /// `{var \in set: pred}`.
    Filter {
        /// The bound variable.
        var: Name,
        /// The set.
        set: u32,
        /// The predicate.
        pred: u32,
    },
    /// `{var \in set: expr}`.
    Map {
        /// The bound variable.
        var: Name,
        /// The set.
        set: u32,
        /// The image.
        expr: u32,
    },
    /// A set operation.
    SetBin(SetOp, u32, u32),
    /// `SUBSET a`.
    Powerset(u32),
    /// `UNION a`.
    BigUnion(u32),
    /// `a .. b`.
    Range(u32, u32),
    /// A Cartesian product.
    Times(Vec<u32>),
    /// `[var \in set |-> body]`.
    FunDef {
        /// The bound variable.
        var: Name,
        /// The set.
        set: u32,
        /// The body.
        body: u32,
    },
    /// A recursive function definition.
    RecFun {
        /// The name.
        name: Name,
        /// The bound variable.
        var: Name,
        /// The set.
        set: u32,
        /// The body.
        body: u32,
    },
    /// `f[a]`.
    FunApp(u32, u32),
    /// `DOMAIN f`.
    Domain(u32),
    /// `[f EXCEPT ![i] = v]`.
    Except {
        /// The function.
        fun: u32,
        /// The index.
        index: u32,
        /// The value.
        value: u32,
    },
    /// `[set -> cod]`.
    FunSet {
        /// The set.
        set: u32,
        /// The codomain.
        cod: u32,
    },
    /// A tuple.
    Tuple(Vec<u32>),
    /// A record, its fields in order.
    Record(Vec<(Name, u32)>),
    /// A set of records.
    RecordSet(Vec<(Name, u32)>),
    /// A variant value.
    Variant {
        /// The tag.
        tag: String,
        /// The value.
        value: u32,
    },
    /// A variant's tag.
    VariantTag(u32),
    /// A variant's value by tag, or a default.
    VariantGet {
        /// The tag.
        tag: String,
        /// The value.
        value: u32,
        /// The default, if any.
        or_else: Option<u32>,
    },
    /// The members of a set with a tag.
    VariantFilter {
        /// The tag.
        tag: String,
        /// The set.
        set: u32,
    },
    /// An arithmetic operation.
    Arith(ArithOp, u32, u32),
    /// Unary minus.
    Neg(u32),
    /// A comparison.
    Cmp(CmpOp, u32, u32),
    /// A fold over a set or a sequence.
    Fold {
        /// What is folded over.
        over: FoldOver,
        /// The accumulator.
        acc: Name,
        /// The element.
        elem: Name,
        /// The base case.
        base: u32,
        /// The set or sequence folded over.
        collection: u32,
        /// The body.
        body: u32,
    },
    /// An uninterpreted symbol applied.
    Opaque(Name, Vec<u32>),
    /// A recursive call.
    RecCall {
        /// The name.
        name: Name,
        /// The arguments.
        args: Vec<u32>,
    },
    /// `LET var == value IN body`.
    Let {
        /// The bound variable.
        var: Name,
        /// The value.
        value: u32,
        /// The body.
        body: u32,
    },
    /// A value computed ahead of time.
    Value(Value),
    /// A [`Kera::Memo`]: its variables and its body, and none of its table,
    /// which is each thread's own and starts empty – asking the threads'
    /// ([`SharedMemo`]) where the build is given one for the node.
    Memo {
        /// The memo's variables.
        vars: Box<[Name]>,
        /// The body.
        body: u32,
    },
    /// `ENABLED a`.
    Enabled(u32),
}

/// A lowered term in the order a thread rebuilds it: every node after its
/// children, by index.
#[derive(Debug, Default, Clone, PartialEq)]
pub struct FlatTerm {
    /// The nodes, each after its children.
    nodes: Vec<Flat>,
}

/// Appends to a [`FlatTerm`], remembering what it holds by the node's
/// address: on one thread, the one that lowers, and dropped before the
/// array crosses.
///
/// Two nodes that say the same are one entry: a definition with parameters
/// is lowered at every application, and what does not read the parameters
/// comes out alike each time. A thread builds a copy of the array, and
/// evaluates every copy of a memoised subterm into a table of its own, so
/// one entry for them saves each thread the rest. What a consumer tells
/// apart by its identity is kept apart ([`Self::keeping`]).
#[derive(Debug, Default)]
pub struct Encoder {
    /// What it has appended.
    term: FlatTerm,
    /// Per node it holds, by its address: its index.
    seen: crate::eval::Map<*const Kera, u32>,
    /// The entries another node may stand for, by what they say.
    alike: hashbrown::HashTable<u32>,
    /// The nodes with an entry of their own, by their addresses.
    apart: crate::eval::Set<*const Kera>,
}

/// What became of a lowered term at an index: itself when nothing below
/// it changed. A node not in the table went nowhere.
#[derive(Debug, Default)]
pub struct Decoded {
    /// Per index: the thread's own node.
    pub nodes: Vec<KeraRef>,
}

impl Encoder {
    /// An encoder with nothing in it.
    #[must_use]
    pub fn new() -> Self {
        Self::default()
    }

    /// An encoder that keeps the nodes at the addresses in `apart` apart:
    /// each is an entry of its own, whatever others say the same. The nodes
    /// must outlive the encoder's use of them.
    #[must_use]
    pub fn keeping(apart: crate::eval::Set<*const Kera>) -> Self {
        Self {
            apart,
            ..Self::default()
        }
    }

    /// The index of `flat`: of the entry that says the same, or of a new one.
    fn entry(&mut self, flat: Flat, apart: bool) -> Result<u32, String> {
        use std::hash::BuildHasher as _;
        let hash = |f: &Flat| crate::eval::BuildHasher::default().hash_one(f);
        let nodes = &mut self.term.nodes;
        let i = u32::try_from(nodes.len())
            .map_err(|_| "more than 2^32 nodes in the lowered terms".to_string())?;
        if !apart {
            let h = hash(&flat);
            if let Some(&at) = self.alike.find(h, |&j| nodes[j as usize] == flat) {
                return Ok(at);
            }
            self.alike
                .insert_unique(h, i, |&j| hash(&nodes[j as usize]));
        }
        nodes.push(flat);
        Ok(i)
    }

    /// `t`'s index, appending what of it the array does not hold yet.
    /// Post-order over the nodes not yet in it, with an explicit stack: a
    /// lowered term is user-controlled, and its depth is deep.
    pub fn push(&mut self, t: &KeraRef) -> Result<u32, String> {
        if let Some(&i) = self.seen.get(&Rc::as_ptr(t)) {
            return Ok(i);
        }
        let mut stack: Vec<(&KeraRef, bool)> = vec![(t, false)];
        while let Some((x, expanded)) = stack.pop() {
            let key = Rc::as_ptr(x);
            if self.seen.contains_key(&key) {
                continue;
            }
            if !expanded {
                stack.push((x, true));
                for c in x.children() {
                    if !self.seen.contains_key(&Rc::as_ptr(c)) {
                        stack.push((c, false));
                    }
                }
                continue;
            }
            // Post-order: every child is in the array by now.
            let at = |c: &KeraRef| self.seen[&Rc::as_ptr(c)];
            let flat = match x.as_ref() {
                Kera::Var(n) => Flat::Var(n.clone()),
                Kera::Prime(a) => Flat::Prime(at(a)),
                Kera::Int(s) => Flat::Int(s.clone()),
                Kera::Str(n) => Flat::Str(n.clone()),
                Kera::Bool(b) => Flat::Bool(*b),
                Kera::Not(a) => Flat::Not(at(a)),
                Kera::And(xs) => Flat::And(xs.iter().map(at).collect()),
                Kera::Or(xs) => Flat::Or(xs.iter().map(at).collect()),
                Kera::Ite(a, b, c) => Flat::Ite(at(a), at(b), at(c)),
                Kera::Forall { var, set, body } => Flat::Forall {
                    var: var.clone(),
                    set: at(set),
                    body: at(body),
                },
                Kera::Exists { var, set, body } => Flat::Exists {
                    var: var.clone(),
                    set: at(set),
                    body: at(body),
                },
                Kera::ChooseUnbounded { var, body } => Flat::ChooseUnbounded {
                    var: var.clone(),
                    body: at(body),
                },
                Kera::Choose { var, set, body } => Flat::Choose {
                    var: var.clone(),
                    set: at(set),
                    body: at(body),
                },
                Kera::Eq(a, b) => Flat::Eq(at(a), at(b)),
                Kera::In(a, b) => Flat::In(at(a), at(b)),
                Kera::SetEnum(xs) => Flat::SetEnum(xs.iter().map(at).collect()),
                Kera::Filter { var, set, pred } => Flat::Filter {
                    var: var.clone(),
                    set: at(set),
                    pred: at(pred),
                },
                Kera::Map { var, set, expr } => Flat::Map {
                    var: var.clone(),
                    set: at(set),
                    expr: at(expr),
                },
                Kera::SetBin(op, a, b) => Flat::SetBin(*op, at(a), at(b)),
                Kera::Powerset(a) => Flat::Powerset(at(a)),
                Kera::BigUnion(a) => Flat::BigUnion(at(a)),
                Kera::Range(a, b) => Flat::Range(at(a), at(b)),
                Kera::Times(xs) => Flat::Times(xs.iter().map(at).collect()),
                Kera::FunDef { var, set, body } => Flat::FunDef {
                    var: var.clone(),
                    set: at(set),
                    body: at(body),
                },
                Kera::RecFun {
                    name,
                    var,
                    set,
                    body,
                } => Flat::RecFun {
                    name: name.clone(),
                    var: var.clone(),
                    set: at(set),
                    body: at(body),
                },
                Kera::FunApp(f, a) => Flat::FunApp(at(f), at(a)),
                Kera::Domain(a) => Flat::Domain(at(a)),
                Kera::Except { fun, index, value } => Flat::Except {
                    fun: at(fun),
                    index: at(index),
                    value: at(value),
                },
                Kera::FunSet { set, cod } => Flat::FunSet {
                    set: at(set),
                    cod: at(cod),
                },
                Kera::Tuple(xs) => Flat::Tuple(xs.iter().map(at).collect()),
                Kera::Record(fs) => {
                    Flat::Record(fs.iter().map(|(n, v)| (n.clone(), at(v))).collect())
                }
                Kera::RecordSet(fs) => {
                    Flat::RecordSet(fs.iter().map(|(n, v)| (n.clone(), at(v))).collect())
                }
                Kera::Variant { tag, value } => Flat::Variant {
                    tag: tag.clone(),
                    value: at(value),
                },
                Kera::VariantTag(v) => Flat::VariantTag(at(v)),
                Kera::VariantGet {
                    tag,
                    value,
                    or_else,
                } => Flat::VariantGet {
                    tag: tag.clone(),
                    value: at(value),
                    or_else: or_else.as_ref().map(at),
                },
                Kera::VariantFilter { tag, set } => Flat::VariantFilter {
                    tag: tag.clone(),
                    set: at(set),
                },
                Kera::Arith(op, a, b) => Flat::Arith(*op, at(a), at(b)),
                Kera::Neg(a) => Flat::Neg(at(a)),
                Kera::Cmp(op, a, b) => Flat::Cmp(*op, at(a), at(b)),
                Kera::Fold {
                    over,
                    acc,
                    elem,
                    base,
                    collection,
                    body,
                } => Flat::Fold {
                    over: *over,
                    acc: acc.clone(),
                    elem: elem.clone(),
                    base: at(base),
                    collection: at(collection),
                    body: at(body),
                },
                Kera::Opaque(n, args) => Flat::Opaque(n.clone(), args.iter().map(at).collect()),
                Kera::RecCall { name, args } => Flat::RecCall {
                    name: name.clone(),
                    args: args.iter().map(at).collect(),
                },
                Kera::Let { var, value, body } => Flat::Let {
                    var: var.clone(),
                    value: at(value),
                    body: at(body),
                },
                Kera::Value(v) => Flat::Value(v.clone()),
                Kera::Memo { vars, body, .. } => Flat::Memo {
                    vars: vars.to_vec().into_boxed_slice(),
                    body: at(body),
                },
                Kera::Enabled(a) => Flat::Enabled(at(a)),
            };
            let i = self.entry(flat, self.apart.contains(&key))?;
            self.seen.insert(key, i);
        }
        Ok(self.seen[&Rc::as_ptr(t)])
    }

    /// The array, done; the encoder is not used again.
    #[must_use]
    pub fn finish(self) -> FlatTerm {
        self.term
    }
}

impl Flat {
    /// The node, given the array's nodes built so far: its children are
    /// before it. A memo node takes the shared table it is handed.
    fn to_kera(
        &self,
        nodes: &[KeraRef],
        shared: Option<&std::sync::Arc<SharedMemo>>,
    ) -> Result<Kera, String> {
        let at = |i: u32| -> Result<KeraRef, String> {
            nodes.get(i as usize).cloned().ok_or_else(|| {
                format!("a lowered node points at {i}, which the array does not hold")
            })
        };
        let all =
            |is: &[u32]| -> Result<Vec<KeraRef>, String> { is.iter().map(|&i| at(i)).collect() };
        Ok(match self {
            Flat::Var(n) => Kera::Var(n.clone()),
            Flat::Prime(a) => Kera::Prime(at(*a)?),
            Flat::Int(s) => Kera::Int(s.clone()),
            Flat::Str(n) => Kera::Str(n.clone()),
            Flat::Bool(b) => Kera::Bool(*b),
            Flat::Not(a) => Kera::Not(at(*a)?),
            Flat::And(xs) => Kera::And(all(xs)?),
            Flat::Or(xs) => Kera::Or(all(xs)?),
            Flat::Ite(a, b, c) => Kera::Ite(at(*a)?, at(*b)?, at(*c)?),
            Flat::Forall { var, set, body } => Kera::Forall {
                var: var.clone(),
                set: at(*set)?,
                body: at(*body)?,
            },
            Flat::Exists { var, set, body } => Kera::Exists {
                var: var.clone(),
                set: at(*set)?,
                body: at(*body)?,
            },
            Flat::ChooseUnbounded { var, body } => Kera::ChooseUnbounded {
                var: var.clone(),
                body: at(*body)?,
            },
            Flat::Choose { var, set, body } => Kera::Choose {
                var: var.clone(),
                set: at(*set)?,
                body: at(*body)?,
            },
            Flat::Eq(a, b) => Kera::Eq(at(*a)?, at(*b)?),
            Flat::In(a, b) => Kera::In(at(*a)?, at(*b)?),
            Flat::SetEnum(xs) => Kera::SetEnum(all(xs)?),
            Flat::Filter { var, set, pred } => Kera::Filter {
                var: var.clone(),
                set: at(*set)?,
                pred: at(*pred)?,
            },
            Flat::Map { var, set, expr } => Kera::Map {
                var: var.clone(),
                set: at(*set)?,
                expr: at(*expr)?,
            },
            Flat::SetBin(op, a, b) => Kera::SetBin(*op, at(*a)?, at(*b)?),
            Flat::Powerset(a) => Kera::Powerset(at(*a)?),
            Flat::BigUnion(a) => Kera::BigUnion(at(*a)?),
            Flat::Range(a, b) => Kera::Range(at(*a)?, at(*b)?),
            Flat::Times(xs) => Kera::Times(all(xs)?),
            Flat::FunDef { var, set, body } => Kera::FunDef {
                var: var.clone(),
                set: at(*set)?,
                body: at(*body)?,
            },
            Flat::RecFun {
                name,
                var,
                set,
                body,
            } => Kera::RecFun {
                name: name.clone(),
                var: var.clone(),
                set: at(*set)?,
                body: at(*body)?,
            },
            Flat::FunApp(f, a) => Kera::FunApp(at(*f)?, at(*a)?),
            Flat::Domain(a) => Kera::Domain(at(*a)?),
            Flat::Except { fun, index, value } => Kera::Except {
                fun: at(*fun)?,
                index: at(*index)?,
                value: at(*value)?,
            },
            Flat::FunSet { set, cod } => Kera::FunSet {
                set: at(*set)?,
                cod: at(*cod)?,
            },
            Flat::Tuple(xs) => Kera::Tuple(all(xs)?),
            Flat::Record(fs) => Kera::Record(
                fs.iter()
                    .map(|(n, i)| Ok((n.clone(), at(*i)?)))
                    .collect::<Result<_, String>>()?,
            ),
            Flat::RecordSet(fs) => Kera::RecordSet(
                fs.iter()
                    .map(|(n, i)| Ok((n.clone(), at(*i)?)))
                    .collect::<Result<_, String>>()?,
            ),
            Flat::Variant { tag, value } => Kera::Variant {
                tag: tag.clone(),
                value: at(*value)?,
            },
            Flat::VariantTag(v) => Kera::VariantTag(at(*v)?),
            Flat::VariantGet {
                tag,
                value,
                or_else,
            } => Kera::VariantGet {
                tag: tag.clone(),
                value: at(*value)?,
                or_else: or_else.map(at).transpose()?,
            },
            Flat::VariantFilter { tag, set } => Kera::VariantFilter {
                tag: tag.clone(),
                set: at(*set)?,
            },
            Flat::Arith(op, a, b) => Kera::Arith(*op, at(*a)?, at(*b)?),
            Flat::Neg(a) => Kera::Neg(at(*a)?),
            Flat::Cmp(op, a, b) => Kera::Cmp(*op, at(*a)?, at(*b)?),
            Flat::Fold {
                over,
                acc,
                elem,
                base,
                collection,
                body,
            } => Kera::Fold {
                over: *over,
                acc: acc.clone(),
                elem: elem.clone(),
                base: at(*base)?,
                collection: at(*collection)?,
                body: at(*body)?,
            },
            Flat::Opaque(n, args) => Kera::Opaque(n.clone(), all(args)?),
            Flat::RecCall { name, args } => Kera::RecCall {
                name: name.clone(),
                args: all(args)?,
            },
            Flat::Let { var, value, body } => Kera::Let {
                var: var.clone(),
                value: at(*value)?,
                body: at(*body)?,
            },
            Flat::Value(v) => Kera::Value(v.clone()),
            Flat::Memo { vars, body } => Kera::Memo {
                vars: Rc::from(vars.clone()),
                body: at(*body)?,
                table: Rc::new(match shared {
                    None => MemoTable::default(),
                    Some(shared) => MemoTable::default().with_shared(std::sync::Arc::clone(shared)),
                }),
            },
            Flat::Enabled(a) => Kera::Enabled(at(*a)?),
        })
    }
}

impl FlatTerm {
    /// The memo nodes of the array, by index: one shared table apiece is
    /// what the threads holding copies of the term need ([`SharedMemo`]).
    #[must_use]
    pub fn memo_nodes(&self) -> Vec<u32> {
        self.nodes
            .iter()
            .enumerate()
            .filter(|(_, f)| matches!(f, Flat::Memo { .. }))
            .filter_map(|(i, _)| u32::try_from(i).ok())
            .collect()
    }

    /// The array's nodes as a thread's own terms, in index order: each
    /// built after its children, shared where the array shares, with no
    /// shared memo tables.
    pub fn build(&self) -> Result<Decoded, String> {
        self.build_shared(&[])
    }

    /// As [`Self::build`], the memo nodes at the given indices asking the
    /// given shared tables (`memos` sorted by index).
    pub fn build_shared(
        &self,
        memos: &[(u32, std::sync::Arc<SharedMemo>)],
    ) -> Result<Decoded, String> {
        let mut nodes: Vec<KeraRef> = Vec::with_capacity(self.nodes.len());
        let mut next = 0;
        for (i, f) in self.nodes.iter().enumerate() {
            let shared = if memos.get(next).is_some_and(|(at, _)| *at as usize == i) {
                let shared = &memos[next].1;
                next += 1;
                Some(shared)
            } else {
                None
            };
            nodes.push(f.to_kera(&nodes, shared)?.rc());
        }
        Ok(Decoded { nodes })
    }
}

impl Decoded {
    /// The thread's node for the array's index.
    pub fn get(&self, i: u32) -> Result<KeraRef, String> {
        self.nodes
            .get(i as usize)
            .cloned()
            .ok_or_else(|| format!("a lowered term points at {i}, which the array does not hold"))
    }
}

#[cfg(test)]
mod tests {
    use super::Encoder;
    use crate::kera::{ArithOp, CmpOp, FoldOver, Kera, KeraRef, Name, SetOp};
    use crate::value::Value;
    use std::rc::Rc;

    fn var(n: &str) -> KeraRef {
        Kera::Var(Name::from(n)).rc()
    }

    fn name(n: &str) -> Name {
        Name::from(n)
    }

    /// Every kind of node, one of each, over one shared leaf; the copy is
    /// the original node for node, each equal to the original by
    /// `Debug`, and the leaf one node in the copy as in the original.
    #[test]
    fn every_kind_of_node_crosses_and_comes_back_as_its_own() {
        let leaf = var("x");
        // A second leaf, so that a kind's children are told apart: a
        // swap on the way over or back is a difference.
        let other = var("y");
        let l = |k: Kera| k.rc();
        let kinds: Vec<KeraRef> = vec![
            l(Kera::Var(name("v"))),
            l(Kera::Prime(Rc::clone(&leaf))),
            l(Kera::Int("7".to_string())),
            l(Kera::Str(name("s"))),
            l(Kera::Bool(true)),
            l(Kera::Not(Rc::clone(&leaf))),
            l(Kera::And(vec![Rc::clone(&leaf)])),
            l(Kera::Or(vec![Rc::clone(&leaf)])),
            l(Kera::Ite(
                Rc::clone(&leaf),
                Rc::clone(&other),
                Rc::clone(&leaf),
            )),
            l(Kera::Forall {
                var: name("i"),
                set: Rc::clone(&leaf),
                body: Rc::clone(&other),
            }),
            l(Kera::Exists {
                var: name("i"),
                set: Rc::clone(&leaf),
                body: Rc::clone(&other),
            }),
            l(Kera::ChooseUnbounded {
                var: name("i"),
                body: Rc::clone(&leaf),
            }),
            l(Kera::Choose {
                var: name("i"),
                set: Rc::clone(&leaf),
                body: Rc::clone(&other),
            }),
            l(Kera::Eq(Rc::clone(&leaf), Rc::clone(&other))),
            l(Kera::In(Rc::clone(&leaf), Rc::clone(&other))),
            l(Kera::SetEnum(vec![Rc::clone(&leaf)])),
            l(Kera::Filter {
                var: name("i"),
                set: Rc::clone(&leaf),
                pred: Rc::clone(&other),
            }),
            l(Kera::Map {
                var: name("i"),
                set: Rc::clone(&leaf),
                expr: Rc::clone(&other),
            }),
            l(Kera::SetBin(
                SetOp::Union,
                Rc::clone(&leaf),
                Rc::clone(&other),
            )),
            l(Kera::Powerset(Rc::clone(&leaf))),
            l(Kera::BigUnion(Rc::clone(&leaf))),
            l(Kera::Range(Rc::clone(&leaf), Rc::clone(&other))),
            l(Kera::Times(vec![Rc::clone(&leaf)])),
            l(Kera::FunDef {
                var: name("i"),
                set: Rc::clone(&leaf),
                body: Rc::clone(&other),
            }),
            l(Kera::RecFun {
                name: name("f"),
                var: name("i"),
                set: Rc::clone(&leaf),
                body: Rc::clone(&other),
            }),
            l(Kera::FunApp(Rc::clone(&leaf), Rc::clone(&other))),
            l(Kera::Domain(Rc::clone(&leaf))),
            l(Kera::Except {
                fun: Rc::clone(&leaf),
                index: Rc::clone(&other),
                value: Rc::clone(&leaf),
            }),
            l(Kera::FunSet {
                set: Rc::clone(&leaf),
                cod: Rc::clone(&other),
            }),
            l(Kera::Tuple(vec![Rc::clone(&leaf)])),
            l(Kera::Record(vec![
                (name("a"), Rc::clone(&leaf)),
                (name("b"), Rc::clone(&other)),
            ])),
            l(Kera::RecordSet(vec![
                (name("a"), Rc::clone(&leaf)),
                (name("b"), Rc::clone(&other)),
            ])),
            l(Kera::Variant {
                tag: "T".to_string(),
                value: Rc::clone(&leaf),
            }),
            l(Kera::VariantTag(Rc::clone(&leaf))),
            l(Kera::VariantGet {
                tag: "T".to_string(),
                value: Rc::clone(&leaf),
                or_else: Some(Rc::clone(&other)),
            }),
            l(Kera::VariantGet {
                tag: "T".to_string(),
                value: Rc::clone(&leaf),
                or_else: None,
            }),
            l(Kera::VariantFilter {
                tag: "T".to_string(),
                set: Rc::clone(&leaf),
            }),
            l(Kera::Arith(
                ArithOp::Add,
                Rc::clone(&leaf),
                Rc::clone(&other),
            )),
            l(Kera::Neg(Rc::clone(&leaf))),
            l(Kera::Cmp(CmpOp::Lt, Rc::clone(&leaf), Rc::clone(&other))),
            l(Kera::Fold {
                over: FoldOver::SeqLeft,
                acc: name("a"),
                elem: name("e"),
                base: Rc::clone(&leaf),
                collection: Rc::clone(&other),
                body: Rc::clone(&leaf),
            }),
            l(Kera::Opaque(
                name("o"),
                vec![Rc::clone(&leaf), Rc::clone(&other)],
            )),
            l(Kera::RecCall {
                name: name("r"),
                args: vec![Rc::clone(&leaf), Rc::clone(&other)],
            }),
            l(Kera::Let {
                var: name("v"),
                value: Rc::clone(&other),
                body: Rc::clone(&leaf),
            }),
            l(Kera::Value(Value::Int(3))),
            l(Kera::Memo {
                vars: Rc::from(vec![name("v")]),
                body: Rc::clone(&leaf),
                table: Rc::new(crate::memo::MemoTable::default()),
            }),
            l(Kera::Enabled(Rc::clone(&leaf))),
        ];
        let mut enc = Encoder::new();
        let root: Vec<u32> = kinds
            .iter()
            .map(|k| enc.push(k))
            .collect::<Result<_, _>>()
            .unwrap();
        let flat = enc.finish();
        let own = flat.build().unwrap();
        assert_eq!(own.nodes.len(), flat.nodes.len());
        for (i, k) in kinds.iter().enumerate() {
            let back = own.get(root[i]).unwrap();
            assert_eq!(format!("{back:?}"), format!("{k:?}"), "kind {i}");
            assert!(
                !Rc::ptr_eq(&back, k) && !Rc::ptr_eq(&own.nodes[0], &leaf),
                "the copy is the thread's own"
            );
        }
        // The two leaves under every kind are two nodes in the copy, and
        // no node of it is the original's.
        assert!(
            own.nodes
                .iter()
                .all(|n| !Rc::ptr_eq(n, &leaf) && !Rc::ptr_eq(n, &other))
        );
        assert_eq!(flat.nodes.len(), kinds.len() + 2);
    }

    /// A node two parents share is one entry and one node in the copy.
    #[test]
    fn a_shared_node_stays_one_node() {
        let leaf = var("x");
        let a = Kera::Not(Rc::clone(&leaf)).rc();
        let both = Kera::And(vec![Rc::clone(&a), Rc::clone(&a), Rc::clone(&leaf)]).rc();
        let mut enc = Encoder::new();
        enc.push(&both).unwrap();
        let flat = enc.finish();
        assert_eq!(flat.nodes.len(), 3);
        let own = flat.build().unwrap();
        let back = own.get(2).unwrap();
        let Kera::And(xs) = back.as_ref() else {
            panic!("not the conjunction");
        };
        assert!(Rc::ptr_eq(&xs[0], &xs[1]));
        assert!(Rc::ptr_eq(&xs[2], &own.nodes[0]));
    }

    /// Two nodes that say the same are one entry, their parents with them –
    /// but not a node kept apart, nor what stands above it.
    #[test]
    fn nodes_alike_are_one_entry_unless_kept_apart() {
        let not = || Kera::Not(var("x")).rc();
        let (a, b) = (not(), not());
        let mut enc = Encoder::new();
        assert_eq!(enc.push(&a).unwrap(), enc.push(&b).unwrap());
        assert_eq!(enc.finish().nodes.len(), 2);

        let mut enc = Encoder::keeping([Rc::as_ptr(&b)].into_iter().collect());
        let (i, j) = (enc.push(&a).unwrap(), enc.push(&b).unwrap());
        assert_ne!(i, j);
        let over = |t: &KeraRef| Kera::Prime(Rc::clone(t)).rc();
        let (over_a, over_b, like) = (over(&a), over(&b), not());
        assert_ne!(enc.push(&over_a).unwrap(), enc.push(&over_b).unwrap());
        // Another node like it is the one that was not kept apart.
        assert_eq!(enc.push(&like).unwrap(), i);
        // `x` once, the two negations, a `'` over each.
        assert_eq!(enc.finish().nodes.len(), 5);
    }

    /// The arrays cross a thread: nothing in them is an `Rc`.
    #[test]
    fn the_arrays_are_send_and_sync() {
        fn crosses<T: Send + Sync>() {}
        crosses::<super::FlatTerm>();
        crosses::<super::Flat>();
    }
}
