//! Recursive operators that go through a sequence from its head, run from
//! what an earlier run of theirs came to.
//!
//! ```text
//! Replay(s, log) == IF log = <<>> THEN s ELSE Replay(Apply(s, Head(log)), Tail(log))
//! ```
//!
//! is how a specification reads a state back off its journal, and an
//! invariant that does so runs it in every state. Run as written it builds
//! every tail of the journal, and every state replays the whole of it,
//! though its journal is its predecessor's and one record more.
//!
//! Such an operator is a **left fold**: what its parameters are after `k`
//! elements is a function of what they were at first and of those `k`
//! elements, whatever follows. So it is run as a loop over the elements, and
//! what the parameters came to is kept per prefix ([`Prefixes`]): a run
//! starts after the longest prefix that is there. This is how a database
//! maintains an aggregate over a log it appends to. A search meets the
//! successors of one state one after the other, and those of its siblings
//! beside them, so a table of a fixed size finds the prefixes however many
//! states there are.
//!
//! [`shape`] says which operators are folds: from the definition alone, and
//! only those whose value the state has no part in.

use std::sync::Arc;

use crate::eval::{Env, Map, Set};
use crate::kera::{Kera, KeraRef, Name, RecDef};
use crate::memo::Ident;
use crate::value::Value;

/// The least length of a sequence that is run as a fold: a shorter one is
/// done before its prefixes are looked up.
pub(crate) const LEAST: usize = 4;

/// How many prefixes a thread keeps, each by its hash alone.
const PLACES: usize = 1 << 10;

/// `F(p1, …, q, …, pn) == IF q = <<>> THEN base ELSE F(e1, …, Tail(q), …, en)`,
/// where the `ei` read of `q` its head alone.
#[derive(Debug)]
pub(crate) struct Shape {
    /// Which parameter is the sequence.
    pub(crate) seq: usize,
    /// What the operator is once the sequence is through.
    pub(crate) base: KeraRef,
    /// What each parameter is after an element; the sequence's own is not
    /// evaluated.
    pub(crate) step: Box<[KeraRef]>,
    /// The names met in the body, and in those of the operators it calls,
    /// that are not its parameters: the constants it reads, and binders. What
    /// the environment has of them is part of what a prefix is kept by.
    others: Box<[Name]>,
}

impl Shape {
    /// What the environment has of the names that are not parameters, by
    /// their places: a name that is not there is told from one that is.
    pub(crate) fn others(&self, env: &Env) -> Vec<Option<Value>> {
        self.others.iter().map(|n| env.get(n).cloned()).collect()
    }

    /// Whether `n` is one of them.
    pub(crate) fn names(&self, n: &Name) -> bool {
        self.others.contains(n)
    }
}

/// `def` as a fold; `None` where it is none, or reads what its parameters do
/// not show: a state variable (`is_state`), the successor, or the names
/// around a `LET RECURSIVE`.
pub(crate) fn shape(
    def: &RecDef,
    defs: &std::collections::HashMap<String, RecDef, crate::eval::BuildHasher>,
    is_state: impl Fn(&Name) -> bool,
) -> Option<Shape> {
    if !def.closed {
        return None;
    }
    let Kera::Ite(cond, then, other) = def.body.as_ref() else {
        return None;
    };
    let (q, through, goes_on) = match cond.as_ref() {
        Kera::Not(c) => (emptiness(c)?, other, then),
        _ => (emptiness(cond)?, then, other),
    };
    let seq = def.params.iter().position(|p| p == q)?;
    let Kera::RecCall { name, args } = goes_on.as_ref() else {
        return None;
    };
    if *name != def.name || args.len() != def.params.len() || of_seq("Tail", &args[seq]) != Some(q)
    {
        return None;
    }
    let heads_alone = args
        .iter()
        .enumerate()
        .all(|(i, a)| i == seq || reads_head_alone(a, q));
    if !heads_alone {
        return None;
    }
    let others = names_of(def, defs, is_state)?;
    Some(Shape {
        seq,
        base: Arc::clone(through),
        step: args.clone(),
        others,
    })
}

/// The name `t` asks to be the empty sequence.
fn emptiness(t: &Kera) -> Option<&Name> {
    let Kera::Eq(a, b) = t else {
        return None;
    };
    let asks = |x: &'_ KeraRef, y: &KeraRef| match (x.as_ref(), y.as_ref()) {
        (Kera::Var(_), Kera::Tuple(xs)) => xs.is_empty(),
        (Kera::Var(_), Kera::Value(v)) => matches!(&**v, Value::Tuple(xs) if xs.is_empty()),
        (Kera::Opaque(..), Kera::Int(i)) => i == "0" && of_seq("Len", x).is_some(),
        _ => false,
    };
    let x = if asks(a, b) {
        a
    } else if asks(b, a) {
        b
    } else {
        return None;
    };
    match x.as_ref() {
        Kera::Var(n) => Some(n),
        _ => of_seq("Len", x),
    }
}

/// The name `op` is applied to in `t`.
fn of_seq<'a>(op: &str, t: &'a KeraRef) -> Option<&'a Name> {
    match t.as_ref() {
        Kera::Opaque(n, args) if n.as_str() == op => match args.as_ref() {
            [x] => match x.as_ref() {
                Kera::Var(q) => Some(q),
                _ => None,
            },
            _ => None,
        },
        _ => None,
    }
}

/// Whether `t` names `q` as `Head(q)` and no other way.
fn reads_head_alone(t: &KeraRef, q: &Name) -> bool {
    let mut seen: Set<*const Kera> = Set::default();
    let mut stack = vec![t];
    while let Some(t) = stack.pop() {
        if of_seq("Head", t) == Some(q) || !seen.insert(Arc::as_ptr(t)) {
            continue;
        }
        if matches!(t.as_ref(), Kera::Var(n) if n == q) {
            return false;
        }
        stack.extend(t.children());
    }
    true
}

/// The names in `def`'s body and in those of the operators it calls, but for
/// its parameters; `None` where the state or the successor is read.
fn names_of(
    def: &RecDef,
    defs: &std::collections::HashMap<String, RecDef, crate::eval::BuildHasher>,
    is_state: impl Fn(&Name) -> bool,
) -> Option<Box<[Name]>> {
    let mut names: Vec<Name> = Vec::new();
    let mut called: Set<&str> = Set::default();
    let mut seen: Set<*const Kera> = Set::default();
    let mut stack = vec![&def.body];
    while let Some(t) = stack.pop() {
        if !seen.insert(Arc::as_ptr(t)) {
            continue;
        }
        match t.as_ref() {
            Kera::Prime(_) | Kera::Enabled(_) => return None,
            Kera::Var(n) if is_state(n) => return None,
            Kera::Var(n) => names.push(n.clone()),
            Kera::RecCall { name, .. } if called.insert(name.as_str()) => {
                let callee = defs.get(name.as_str()).filter(|d| d.closed)?;
                stack.push(&callee.body);
            }
            _ => {}
        }
        stack.extend(t.children());
    }
    names.retain(|n| !def.params.contains(n));
    names.sort();
    names.dedup();
    Some(names.into())
}

/// What a fold is run on, but for its sequence.
#[derive(Debug)]
pub(crate) struct From {
    pub(crate) op: Name,
    /// The parameters at first, in their order, the sequence left out.
    pub(crate) at_first: Vec<Value>,
    /// [`Shape::others`].
    pub(crate) others: Vec<Option<Value>>,
}

/// A prefix of a sequence, and the parameters after it.
#[derive(Debug)]
struct Prefix {
    hash: u64,
    len: usize,
    from: Arc<From>,
    /// A sequence that begins with the prefix, held for its elements'
    /// addresses to stay theirs.
    of: Arc<Vec<Value>>,
    after: Arc<[Value]>,
}

/// The prefixes a thread has run folds over, the last of each place. It
/// grows to [`PLACES`] and no further, and outlives the state: what is kept
/// is a function of what it is kept by.
#[derive(Debug, Default)]
pub(crate) struct Prefixes {
    places: Vec<Option<Prefix>>,
    /// Per operator: it as a fold, if it is one.
    pub(crate) shapes: Map<Name, Option<Arc<Shape>>>,
}

impl Prefixes {
    /// The hashes of the prefixes of `xs`, by length, the empty one first,
    /// as a run `from` finds them; an element with no identity ends them.
    pub(crate) fn hashes(from: &From, xs: &[Value]) -> Vec<u64> {
        const K: u64 = 0x9e37_79b9_7f4a_7c15;
        let mut h = u64::from(from.op.index()).wrapping_mul(K);
        // The values alone that are equal just where their identities are:
        // two allocations may hold one value, and it is found by either.
        for v in &from.at_first {
            if matches!(v, Value::Int(_) | Value::Bool(_) | Value::Str(_))
                && let Some(id) = Ident::of(v)
            {
                h = (h.rotate_left(23) ^ id.hash64()).wrapping_mul(K);
            }
        }
        let mut out = Vec::with_capacity(xs.len() + 1);
        out.push(h);
        for x in xs {
            let Some(id) = Ident::of(x) else {
                break;
            };
            h = (h.rotate_left(23) ^ id.hash64()).wrapping_mul(K);
            out.push(h);
        }
        out
    }

    #[allow(clippy::cast_possible_truncation)]
    fn place(hash: u64) -> usize {
        (hash ^ (hash >> 32)) as usize % PLACES
    }

    /// The longest prefix of `xs` that is kept of a run `from`: its length,
    /// and the parameters after it.
    pub(crate) fn longest(
        &self,
        from: &From,
        xs: &Arc<Vec<Value>>,
        hashes: &[u64],
    ) -> Option<(usize, Arc<[Value]>)> {
        if self.places.is_empty() {
            return None;
        }
        (1..hashes.len()).rev().find_map(|n| {
            let p = self.places[Self::place(hashes[n])].as_ref()?;
            let found = p.hash == hashes[n]
                && p.len == n
                && (Arc::ptr_eq(&p.of, xs)
                    || p.of[..n].iter().zip(&xs[..n]).all(|(a, b)| identical(a, b)))
                && p.from.op == from.op
                && all_same(&p.from.at_first, &from.at_first)
                && p.from.others.len() == from.others.len()
                && p.from.others.iter().zip(&from.others).all(|two| match two {
                    (Some(a), Some(b)) => same(a, b),
                    (a, b) => a.is_none() && b.is_none(),
                });
            found.then(|| (n, Arc::clone(&p.after)))
        })
    }

    /// Keep what the parameters are after the first `len` of `xs`.
    pub(crate) fn keep(
        &mut self,
        from: &Arc<From>,
        xs: &Arc<Vec<Value>>,
        len: usize,
        hash: u64,
        after: Arc<[Value]>,
    ) {
        if self.places.is_empty() {
            self.places.resize_with(PLACES, || None);
        }
        self.places[Self::place(hash)] = Some(Prefix {
            hash,
            len,
            from: Arc::clone(from),
            of: Arc::clone(xs),
            after,
        });
    }
}

/// Whether two values are one by their identities.
fn identical(a: &Value, b: &Value) -> bool {
    matches!((Ident::of(a), Ident::of(b)), (Some(a), Some(b)) if a == b)
}

fn all_same(xs: &[Value], ys: &[Value]) -> bool {
    xs.len() == ys.len() && xs.iter().zip(ys).all(|(a, b)| same(a, b))
}

fn same(a: &Value, b: &Value) -> bool {
    identical(a, b) || a == b
}

#[cfg(test)]
mod tests {
    use crate::eval::{Env, Evaluator, Map, Set};
    use crate::kera::{KeraRef, Name, RecDef};
    use crate::lower::Lowerer;
    use crate::value::Value;
    use std::sync::Arc;

    const DEFS: &str = r"
VARIABLES log, x
Zero == [sum |-> 0, last |-> <<>>, seen |-> {}]
Apply(s, r) == [s EXCEPT !.sum = @ + r.n, !.last = <<r.k, s.sum>>, !.seen = @ \cup {r.k}]
\* Folds.
RECURSIVE Replay(_, _)
Replay(s, j) == IF j = <<>> THEN s ELSE Replay(Apply(s, Head(j)), Tail(j))
RECURSIVE Swapped(_, _, _)
Swapped(j, by, s) == IF j # <<>> THEN Swapped(Tail(j), by, 2 * s + by * Head(j).n) ELSE s - by
RECURSIVE Nested(_, _)
Nested(n, j) == IF Len(j) = 0 THEN n
                ELSE Nested(n + Swapped(<<Head(j), Head(j), Head(j), Head(j), Head(j)>>, 2, 0), Tail(j))
RECURSIVE Crossed(_, _, _)
Crossed(a, b, j) == IF <<>> = j THEN <<a, b>> ELSE Crossed(b, a + Head(j).n, Tail(j))
\* Not folds: what follows the head, the state, or the successor is read.
RECURSIVE Ahead(_, _)
Ahead(s, j) == IF j = <<>> THEN s ELSE Ahead(s * 2 + Len(j), Tail(j))
RECURSIVE Reads(_, _)
Reads(s, j) == IF j = <<>> THEN s ELSE Reads(2 * s + x, Tail(j))
Deep(n) == n + x
RECURSIVE Below(_, _)
Below(s, j) == IF j = <<>> THEN s ELSE Below(Deep(2 * s), Tail(j))
RECURSIVE Right(_)
Right(j) == IF j = <<>> THEN 0 ELSE Head(j).n + 2 * Right(Tail(j))
RECURSIVE Skips(_, _)
Skips(s, j) == IF j = <<>> THEN s ELSE Skips(s + Head(j).n, Tail(Tail(j)))
";

    /// `A` of the module of [`DEFS`] and `a`, and the definitions it calls.
    fn lowered(a: &str) -> (KeraRef, Arc<Map<String, RecDef>>) {
        let src =
            format!("---- MODULE M ----\nEXTENDS Integers, Sequences\n{DEFS}\nA == {a}\n====\n");
        let parsed = nixie_tla_syntax::parse_file(&src).expect("parses");
        let spec = nixie_tla_syntax::LoadedSpec::single(parsed);
        let mut low = Lowerer::new().with_recursive_calls().with_let_bindings();
        low.add_spec(&spec);
        let k = low
            .lower_named(spec.root_module().expect("a root"), "A")
            .expect("lowers");
        let defs = low.recursive_definitions().expect("the bodies lower");
        (k, Arc::new(defs.into_iter().collect()))
    }

    fn record(k: i128, n: i128) -> Value {
        Value::record(
            [
                (Name::from("k"), Value::Int(k)),
                (Name::from("n"), Value::Int(n)),
            ]
            .into_iter()
            .collect(),
        )
    }

    /// Journals as a search meets them: each one a record more than one
    /// before it, whose records it shares, or one of the same records made
    /// again.
    fn journals() -> Vec<Value> {
        let mut all: Vec<Vec<Value>> = vec![vec![]];
        let mut from = 0;
        for depth in 0..7 {
            let to = all.len();
            for at in from..to {
                for n in 0..if depth < 4 { 3 } else { 1 } {
                    let mut j = all[at].clone();
                    if at % 5 == 4 {
                        j = (0..j.len()).map(|i| record(i as i128, n)).collect();
                    }
                    j.push(record(depth, n + 1));
                    all.push(j);
                }
            }
            from = to;
        }
        all.into_iter().map(Value::tuple).collect()
    }

    fn vars() -> Arc<Set<Name>> {
        Arc::new(["log", "x"].map(Name::from).into_iter().collect())
    }

    fn env(log: &Value, x: i128) -> Env {
        [("log", log.clone()), ("x", Value::Int(x))]
            .into_iter()
            .map(|(n, v)| (Name::from(n), v))
            .collect()
    }

    #[test]
    fn a_fold_is_what_the_calls_it_is_written_as_are() {
        for (a, folds) in [
            ("Replay(Zero, log)", 1),
            ("Replay([Zero EXCEPT !.sum = x], log)", 1),
            (
                "Swapped(log, 1, x) + Swapped(log, 2, x) - Swapped(log, 1, 0)",
                1,
            ),
            ("Nested(0, log)", 2),
            ("Crossed(0, x, log)", 1),
            ("<<Ahead(0, log), Replay(Zero, log)>>", 1),
            ("Reads(1, log)", 0),
            ("Below(1, log)", 0),
            ("Right(log)", 0),
            ("IF Len(log) % 2 = 0 THEN Skips(0, log) ELSE 0", 0),
            ("[i \\in 1..2 |-> Swapped(log, i, x)]", 1),
        ] {
            let (k, defs) = lowered(a);
            let found = defs
                .values()
                .filter(|d| super::shape(d, &defs, |n| vars().contains(n)).is_some())
                .count();
            assert_eq!(found, folds, "the folds of `{a}`");
            // One for every state, as a thread of the search has; the other
            // new for each, and asked to keep nothing.
            let mut kept = Evaluator::new().with_recursive(Arc::clone(&defs));
            kept.set_call_memo(true);
            for (i, log) in journals().iter().enumerate() {
                let x = (i % 3) as i128;
                kept.forget_calls();
                let got = kept.eval_in(&k, &mut env(log, x), None, &vars());
                let truth = Evaluator::new().with_recursive(Arc::clone(&defs)).eval_in(
                    &k,
                    &mut env(log, x),
                    None,
                    &vars(),
                );
                assert_eq!(got, truth, "`{a}` of {log} with x = {x}");
            }
        }
    }

    #[test]
    fn an_error_is_the_same_error_and_leaves_the_environment() {
        let (k, defs) = lowered("Replay(Zero, log)");
        let mut kept = Evaluator::new().with_recursive(Arc::clone(&defs));
        kept.set_call_memo(true);
        let good: Vec<Value> = (0..5).map(|i| record(i, i)).collect();
        let mut bad = good.clone();
        bad.push(Value::Int(3));
        bad.push(record(1, 1));
        for log in [&good, &bad, &good] {
            let mut at = env(&Value::tuple(log.clone()), 0);
            let before = at.clone();
            let got = kept.eval_in(&k, &mut at, None, &vars());
            let truth = Evaluator::new().with_recursive(Arc::clone(&defs)).eval_in(
                &k,
                &mut before.clone(),
                None,
                &vars(),
            );
            assert_eq!(got, truth);
            assert_eq!(at, before);
        }
    }

    #[test]
    fn a_record_more_costs_one_step_whatever_came_before() {
        let (k, defs) = lowered("Replay(Zero, log)");
        let mut kept = Evaluator::new().with_recursive(defs);
        kept.set_call_memo(true);
        let mut log: Vec<Value> = Vec::new();
        let mut costs = Vec::new();
        for i in 0..200 {
            log.push(record(i, 1));
            kept.forget_calls();
            let before = kept.work();
            kept.eval_in(&k, &mut env(&Value::tuple(log.clone()), 0), None, &vars())
                .expect("evaluates");
            costs.push(kept.work() - before);
        }
        assert_eq!(costs[20], costs[199], "{costs:?}");
    }
}
