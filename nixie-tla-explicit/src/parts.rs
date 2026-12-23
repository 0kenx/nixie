//! The parts of a check, kept by what each read.
//!
//! An invariant is a conjunction, over the threads and the messages, of what
//! is to hold of each, and a step changes what a few of them read. Kept whole
//! ([`super::reads`]), the check is evaluated whole for that. So one whose
//! reads were never answered so is **judged by its parts**: down its
//! connectives, `LET`s and quantifiers to what is under them, each part kept,
//! true or false, by what it alone read, under the values of the binders it
//! mentions. Only a part that reads what changed is evaluated.
//!
//! The way down is the evaluator's own ([`Evaluator::eval_in`]): the same
//! order, stopping where it stops. Only a `LET` is bound before it is asked
//! for, as a part that found it bound would not have read what it read – and
//! not gone into where something under it may be primed but a variable: `u'`
//! is what `u` is defined as, read in the next state, not its value. What
//! goes wrong on the way – a value of no use that has none, a set that is
//! none – is not the check's to report: it is then evaluated whole.
//!
//! A quantifier is a part as well, kept whole, and gone into where it is not
//! found. Whether a part is kept, and whether a term is gone into, is judged
//! on each thread by trials ([`Gauge`]), by what each way costs: a check
//! whose misses its parts have made cheap is still worth finding whole.

use super::holds;
use super::reads::{Gauge, KEEP, LOOKUP, TEST, debug};
use super::steps::hash_of;
use nixie_tla::reads::{Distinct, Hashes, Read, Tree, Trees};
use nixie_tla::{Env, Evaluator, Kera, KeraRef, Map, Name, Set, Value};
use std::sync::{Arc, Mutex};

/// The cost of a term gone through, of a binder's value bound, and of asking
/// the evaluator, in quarters of the evaluation of a term.
const VISIT: u64 = 1;
const BIND: u64 = 2;
const ASK: u64 = 2;

/// A term under the values of the binders it mentions.
struct Part {
    hash: u64,
    /// Held, so that its address is its own.
    t: KeraRef,
    under: Box<[(Name, Value)]>,
    tree: Tree<Came>,
}

/// What the evaluation of a part came to.
#[derive(Clone, Copy)]
struct Came {
    truth: bool,
    /// The terms the evaluator would have evaluated for it, and what judging
    /// it came to in as many.
    work: u32,
    cost: u32,
}

/// The parts kept, for every thread of a search.
pub(super) struct Parts {
    parts: Mutex<hashbrown::HashTable<Arc<Part>>>,
    of: Trees<Came>,
}

impl Parts {
    pub(super) fn new(values: Arc<Distinct>) -> Self {
        Self {
            parts: Mutex::default(),
            of: Trees::new(values),
        }
    }

    /// The part `t` is under `under`, made if there is room.
    fn part(&self, t: &KeraRef, under: Vec<(Name, Value)>, hash: u64) -> Option<Arc<Part>> {
        let mut parts = self.parts.lock().unwrap_or_else(|e| e.into_inner());
        if let Some(p) = parts.find(hash, |p| {
            p.hash == hash && Arc::ptr_eq(&p.t, t) && *p.under == *under
        }) {
            return Some(Arc::clone(p));
        }
        if self.of.values().full() {
            return None;
        }
        let part = Arc::new(Part {
            hash,
            t: Arc::clone(t),
            under: under.into(),
            tree: Tree::default(),
        });
        self.of
            .values()
            .add(size_of::<Part>() + size_of_val::<[_]>(&part.under));
        parts.insert_unique(hash, Arc::clone(&part), |p| p.hash);
        Some(part)
    }
}

/// A term under one stack of binders, whatever their values.
struct Node {
    /// The binders it mentions, by their places in the stack.
    mentions: Box<[usize]>,
    /// Its part, where it mentions none.
    part: Option<usize>,
    /// Whether keeping it pays, and going into it.
    keep: Gauge,
    split: Gauge,
}

/// One thread's view of the [`Parts`].
#[derive(Default)]
pub(super) struct Mine {
    /// The parts this thread has met, and where by hash.
    parts: Vec<Arc<Part>>,
    by_hash: hashbrown::HashTable<usize>,
    /// The nodes, by term and stack.
    nodes: Vec<Node>,
    by_term: Map<(usize, u32), usize>,
    /// The stacks of binders, each by the one below and the binder on it.
    /// The empty one is 0.
    stacks: Map<(u32, u32), u32>,
    stack: u32,
    /// The binders in scope, with their values and the hashes of those.
    under: Vec<(Name, Value, u64)>,
    /// Whether a `LET`, by its body, may be bound before it is asked for.
    plain: Map<usize, bool>,
    /// What judging by parts has cost so far beside the evaluation of terms,
    /// in quarters of one, and the terms it has not evaluated.
    cost: u64,
    saved: u64,
}

/// Why a check was not judged by its parts.
pub(super) enum Not {
    /// It is to be evaluated whole.
    Judged,
    /// `NIXIE_TLA_DEBUG_READS=1`: a part was kept that is not so.
    Kept(String),
}

/// The state or the step a check is judged of, and what judges it.
pub(super) struct Of<'a, 'e> {
    pub(super) ev: &'a mut Evaluator,
    pub(super) env: &'a mut Env,
    pub(super) next: Option<&'e mut Env>,
    pub(super) hashes: &'a mut Hashes,
    pub(super) all: &'a Parts,
    pub(super) vars: &'a Arc<Set<Name>>,
    /// What the check is called in a message.
    pub(super) what: &'a str,
    /// Whether the reads are being recorded, for a term around this one.
    pub(super) recording: bool,
}

impl Of<'_, '_> {
    /// `t`, evaluated.
    fn holds(&mut self, t: &KeraRef) -> Result<bool, Not> {
        holds(
            self.ev,
            t,
            self.env,
            self.next.as_deref_mut(),
            self.vars,
            self.what,
        )
        .map_err(|_| Not::Judged)
    }

    fn value(&mut self, t: &KeraRef) -> Result<Value, Not> {
        self.ev
            .eval_in(t, self.env, self.next.as_deref_mut(), self.vars)
            .map_err(|_| Not::Judged)
    }
}

/// Whether `t` has parts.
fn has_parts(t: &Kera) -> bool {
    matches!(
        t,
        Kera::And(_) | Kera::Or(_) | Kera::Not(_) | Kera::Ite(..) | Kera::Let { .. }
    ) || is_quantifier(t)
}

fn is_quantifier(t: &Kera) -> bool {
    matches!(t, Kera::Forall { .. } | Kera::Exists { .. })
}

/// The names `t` mentions; `None` for all there may be: what a recursive
/// call's body mentions is not looked for.
fn names(t: &KeraRef) -> Option<Set<u32>> {
    let mut names = Set::default();
    let mut met = Set::default();
    let mut todo = vec![t];
    while let Some(t) = todo.pop() {
        if !met.insert(Arc::as_ptr(t)) {
            continue;
        }
        match t.as_ref() {
            Kera::Var(n) => {
                names.insert(n.index());
            }
            Kera::RecCall { .. } => return None,
            _ => {}
        }
        todo.extend(t.children());
    }
    Some(names)
}

/// Whether nothing under `t` is primed but variables of the state: then a
/// name bound around it stands for its value wherever it is. What a recursive
/// call's body primes is not looked for.
fn primes_variables_alone(t: &KeraRef, vars: &Set<Name>) -> bool {
    let mut met = Set::default();
    let mut todo = vec![t];
    while let Some(t) = todo.pop() {
        if !met.insert(Arc::as_ptr(t)) {
            continue;
        }
        match t.as_ref() {
            Kera::Prime(x) if matches!(x.as_ref(), Kera::Var(n) if vars.contains(n)) => {}
            Kera::Prime(_) | Kera::RecCall { .. } => return false,
            _ => todo.extend(t.children()),
        }
    }
    true
}

impl Mine {
    /// What judging by parts has cost so far, in terms.
    pub(super) fn cost(&self) -> u64 {
        self.cost / 4
    }

    /// The check `t`, which was not found whole, by its parts.
    pub(super) fn judge(&mut self, t: &KeraRef, of: &mut Of<'_, '_>) -> Result<bool, Not> {
        if !has_parts(t) {
            return of.holds(t);
        }
        self.under.clear();
        self.stack = 0;
        let node = self.node(t);
        self.inside(t, node, of)
    }

    /// Whether a `LET` around `body` may be bound before it is asked for.
    fn may_bind(&mut self, body: &KeraRef, of: &Of<'_, '_>) -> bool {
        // Of a state's check too: `ENABLED` is of an action.
        *self
            .plain
            .entry(Arc::as_ptr(body) as usize)
            .or_insert_with(|| primes_variables_alone(body, of.vars))
    }

    /// `t`'s node, where it stands.
    fn node(&mut self, t: &KeraRef) -> usize {
        let at = (Arc::as_ptr(t) as usize, self.stack);
        if let Some(i) = self.by_term.get(&at) {
            return *i;
        }
        let names = names(t);
        let mentions = (0..self.under.len())
            .filter(|i| {
                names
                    .as_ref()
                    .is_none_or(|names| names.contains(&self.under[*i].0.index()))
            })
            .collect();
        let i = self.nodes.len();
        self.nodes.push(Node {
            mentions,
            part: None,
            keep: Gauge::default(),
            split: Gauge::default(),
        });
        self.by_term.insert(at, i);
        i
    }

    /// The part `t` is where it stands, by its place among this thread's.
    fn part(&mut self, t: &KeraRef, node: usize, all: &Parts) -> Option<usize> {
        if let Some(i) = self.nodes[node].part {
            return Some(i);
        }
        let (parts, under) = (&self.parts, &self.under);
        let mentions = &self.nodes[node].mentions;
        let mut hash = Arc::as_ptr(t) as u64;
        for i in mentions {
            hash = (hash.rotate_left(23) ^ under[*i].2).wrapping_mul(0x9E37_79B9_7F4A_7C15);
        }
        hash ^= hash >> 32;
        let found = self.by_hash.find(hash, |i| {
            let p = &parts[*i];
            p.hash == hash
                && Arc::ptr_eq(&p.t, t)
                && p.under.len() == mentions.len()
                && p.under
                    .iter()
                    .zip(mentions)
                    .all(|((n, v), i)| *n == under[*i].0 && *v == under[*i].1)
        });
        let i = if let Some(i) = found {
            *i
        } else {
            let values = mentions
                .iter()
                .map(|i| (under[*i].0.clone(), under[*i].1.clone()))
                .collect();
            let i = parts.len();
            self.parts.push(all.part(t, values, hash)?);
            let parts = &self.parts;
            self.by_hash.insert_unique(hash, i, |i| parts[*i].hash);
            i
        };
        if self.nodes[node].mentions.is_empty() {
            self.nodes[node].part = Some(i);
        }
        Some(i)
    }

    /// `body` with `n` bound to `v`.
    fn bound(
        &mut self,
        (n, v): (&Name, Value),
        body: &KeraRef,
        of: &mut Of<'_, '_>,
    ) -> Result<bool, Not> {
        self.cost += BIND;
        let below = self.stack;
        let new = u32::try_from(self.stacks.len() + 1).map_err(|_| Not::Judged)?;
        self.stack = *self.stacks.entry((below, n.index())).or_insert(new);
        self.under.push((n.clone(), v.clone(), hash_of(n, &v)));
        let was = of.env.insert(n.clone(), v);
        let out = self.walk(body, of);
        match was {
            Some(v) => of.env.insert(n.clone(), v),
            None => of.env.remove(n),
        };
        self.under.pop();
        self.stack = below;
        out
    }

    /// `t`, by its parts or evaluated, as pays.
    fn inside(&mut self, t: &KeraRef, node: usize, of: &mut Of<'_, '_>) -> Result<bool, Not> {
        if !self.nodes[node].split.on() {
            self.cost += ASK;
            return of.holds(t);
        }
        let (cost, saved) = (self.cost, self.saved);
        let out = if is_quantifier(t) {
            self.members(t, of)
        } else {
            self.walk(t, of)
        };
        let (cost, saved) = (self.cost - cost, self.saved - saved);
        self.nodes[node].split.tried(cost, saved);
        out
    }

    /// A quantifier, member by member.
    fn members(&mut self, t: &KeraRef, of: &mut Of<'_, '_>) -> Result<bool, Not> {
        let (var, set, body, wanted) = match t.as_ref() {
            Kera::Forall { var, set, body } => (var, set, body, false),
            Kera::Exists { var, set, body } => (var, set, body, true),
            _ => return of.holds(t),
        };
        let Value::Set(set) = of.value(set)? else {
            return Err(Not::Judged);
        };
        for v in set.iter() {
            if self.bound((var, v.clone()), body, of)? == wanted {
                return Ok(wanted);
            }
        }
        Ok(!wanted)
    }

    /// Down `t` to its parts.
    fn walk(&mut self, t: &KeraRef, of: &mut Of<'_, '_>) -> Result<bool, Not> {
        nixie_base::stack_guard!(Err(Not::Judged));
        self.cost += VISIT;
        match t.as_ref() {
            Kera::And(xs) => {
                for x in xs {
                    if !self.walk(x, of)? {
                        return Ok(false);
                    }
                }
                Ok(true)
            }
            Kera::Or(xs) => {
                for x in xs {
                    if self.walk(x, of)? {
                        return Ok(true);
                    }
                }
                Ok(false)
            }
            Kera::Not(x) => Ok(!self.walk(x, of)?),
            Kera::Ite(c, x, y) => {
                let x = if self.walk(c, of)? { x } else { y };
                self.walk(x, of)
            }
            Kera::Let { var, value, body } if self.may_bind(body, of) => {
                let v = of.value(value)?;
                self.bound((var, v), body, of)
            }
            Kera::Bool(b) => Ok(*b),
            _ => self.leaf(t, of),
        }
    }

    /// The part `t`: found, or judged and kept.
    fn leaf(&mut self, t: &KeraRef, of: &mut Of<'_, '_>) -> Result<bool, Not> {
        let node = self.node(t);
        let part = if self.nodes[node].keep.on() {
            self.part(t, node, of.all)
        } else {
            None
        };
        let Some(part) = part else {
            return self.afresh(t, node, of);
        };
        let part = Arc::clone(&self.parts[part]);
        let all = of.all;
        let mut reads: Vec<Arc<Read>> = Vec::new();
        let (found, tests) = all.of.find_reading(
            &part.tree,
            of.env,
            of.next.as_deref(),
            of.hashes,
            of.recording.then_some(&mut reads),
        );
        self.cost += LOOKUP + TEST * tests as u64;
        let keep = &mut self.nodes[node].keep;
        keep.looked_up(tests, found.map(|c| u64::from(c.cost)));
        if let Some(came) = found {
            // What is around it has read what it read.
            of.ev.replay(&reads);
            self.saved += u64::from(came.work);
            if debug() && of.holds(t)? != came.truth {
                return Err(Not::Kept(format!(
                    "internal: a part of {} was kept for a state it is not so in",
                    of.what
                )));
            }
            return Ok(came.truth);
        }
        let (work, cost, saved) = (of.ev.work(), self.cost, self.saved);
        // A record of its own, or a part of the one being made.
        let around = std::mem::replace(&mut of.recording, true);
        let outer = if around {
            Some(of.ev.enter())
        } else {
            of.ev.record();
            None
        };
        let truth = self.afresh(t, node, of);
        let reads = match outer {
            Some(outer) => of.ev.leave(outer),
            None => of.ev.recorded(),
        };
        of.recording = around;
        let truth = truth?;
        let work = of.ev.work() - work;
        let judged = work + (self.cost - cost) / 4;
        let n = reads.as_ref().map_or(0, Vec::len);
        self.nodes[node].keep.recorded(judged, n);
        self.cost += work + KEEP * n as u64;
        if let Some(reads) = reads
            && !all.of.values().full()
        {
            let came = Came {
                truth,
                work: u32::try_from(work + (self.saved - saved)).unwrap_or(u32::MAX),
                cost: u32::try_from(judged).unwrap_or(u32::MAX),
            };
            let next = of.next.as_deref();
            all.of
                .keep(&part.tree, &reads, came, of.env, next, of.hashes);
        }
        Ok(truth)
    }

    /// The part `t`, not looked for.
    fn afresh(&mut self, t: &KeraRef, node: usize, of: &mut Of<'_, '_>) -> Result<bool, Not> {
        if is_quantifier(t) {
            return self.inside(t, node, of);
        }
        self.cost += ASK;
        of.holds(t)
    }
}

#[cfg(test)]
mod tests {
    use super::{Mine, Not, Of, Parts};
    use crate::holds;
    use nixie_tla::kera::CmpOp;
    use nixie_tla::reads::{Distinct, Hashes};
    use nixie_tla::{Env, Evaluator, Kera, KeraRef, Name, Set, Value};
    use std::sync::Arc;

    fn var(n: &str) -> KeraRef {
        Kera::Var(Name::from(n)).rc()
    }

    fn int(i: i128) -> KeraRef {
        Kera::Int(i.to_string()).rc()
    }

    /// `f[i]`.
    fn at(f: KeraRef, i: &str) -> KeraRef {
        Kera::FunApp(f, var(i)).rc()
    }

    fn le(a: KeraRef, b: KeraRef) -> KeraRef {
        Kera::Cmp(CmpOp::Le, a, b).rc()
    }

    fn over(all: bool, x: &str, body: KeraRef) -> KeraRef {
        let (var, set) = (Name::from(x), Kera::Range(int(1), int(3)).rc());
        if all {
            Kera::Forall { var, set, body }.rc()
        } else {
            Kera::Exists { var, set, body }.rc()
        }
    }

    /// `f` and `g` on `1..3`, to `0..2`: every state, in an order in which
    /// one follows another it differs little from, and by turns much.
    fn states() -> Vec<Env> {
        let digits = |code: i128| {
            Value::fun(
                (0..3u32)
                    .map(|n| {
                        (
                            Value::Int(i128::from(n) + 1),
                            Value::Int(code / 3i128.pow(n) % 3),
                        )
                    })
                    .collect(),
            )
        };
        (0..27 * 27)
            .map(|code| {
                let code = if code % 2 == 0 { code } else { 27 * 27 - code };
                Env::from_iter([
                    (Name::from("f"), digits(code % 27)),
                    (Name::from("g"), digits(code / 27)),
                ])
            })
            .collect()
    }

    /// Judge `t` of every state, or of steps between them, by parts, each
    /// held against an evaluation: the terms evaluated, and those saved.
    /// `None` where a state was not judged so.
    fn judged(t: &KeraRef, step: bool, recording: bool) -> (u64, u64, usize) {
        let vars: Arc<Set<Name>> = Arc::new(["f", "g"].map(Name::from).into_iter().collect());
        let all = Parts::new(Arc::new(Distinct::new(1 << 25)));
        let (mut mine, mut hashes) = (Mine::default(), Hashes::default());
        let (mut ev, mut whole) = (0, 0);
        let mut by_parts = Evaluator::new();
        let states = states();
        for (i, env) in states.iter().enumerate() {
            let mut env = env.clone();
            let mut next = step.then(|| states[(i * 7 + 1) % states.len()].clone());
            let mut plain = Evaluator::new();
            let truth = holds(&mut plain, t, &mut env, next.as_mut(), &vars, "it");
            hashes.new_state();
            if recording {
                by_parts.record();
            }
            let before = by_parts.work();
            let was = env.clone();
            let out = mine.judge(
                t,
                &mut Of {
                    ev: &mut by_parts,
                    env: &mut env,
                    next: next.as_mut(),
                    hashes: &mut hashes,
                    all: &all,
                    vars: &vars,
                    what: "it",
                    recording,
                },
            );
            ev += by_parts.work() - before;
            assert_eq!(env, was, "the binders are taken back");
            match out {
                Ok(b) => assert_eq!(Ok(b), truth, "{t:?} in {env:?}, {next:?}"),
                Err(Not::Judged) => whole += 1,
                Err(Not::Kept(e)) => panic!("{e}"),
            }
        }
        (ev, mine.saved, whole)
    }

    /// `\A i \in 1..3 : \E j \in 1..3 : f[i] <= g[j] /\ ~(f[j] = 2 /\ g[i] = 0)`:
    /// what is under both binders is told apart by each.
    #[test]
    fn a_part_is_told_by_the_binders_it_mentions() {
        let is = |f: &str, i: &str, n| Kera::Eq(at(var(f), i), int(n)).rc();
        let not = Kera::Not(Kera::And(vec![is("f", "j", 2), is("g", "i", 0)]).rc()).rc();
        let body = Kera::And(vec![le(at(var("f"), "i"), at(var("g"), "j")), not]).rc();
        let t = over(true, "i", over(false, "j", body));
        for recording in [false, true] {
            let (evaluated, saved, whole) = judged(&t, false, recording);
            assert_eq!(whole, 0);
            assert!(saved > evaluated, "{saved} saved, {evaluated} evaluated");
        }
    }

    /// The same term under two quantifiers, whose binders are its both times:
    /// a node of a term is not a place in it.
    #[test]
    fn a_term_that_stands_twice_is_two_parts() {
        let shared = le(at(var("f"), "i"), int(1));
        let a = over(
            true,
            "i",
            Kera::Or(vec![
                shared.clone(),
                over(false, "j", le(at(var("g"), "j"), int(0))),
            ])
            .rc(),
        );
        let b = over(
            false,
            "j",
            over(
                true,
                "i",
                Kera::Or(vec![shared, Kera::Eq(at(var("g"), "j"), int(2)).rc()]).rc(),
            ),
        );
        let t = Kera::Ite(a, b, Kera::Bool(true).rc()).rc();
        assert_eq!(judged(&t, false, false).2, 0);
    }

    /// `[][\A i : f'[i] >= f[i] \/ g' = g]`, as a term of the step.
    #[test]
    fn a_part_reads_both_states_of_a_step() {
        let prime = |n: &str| Kera::Prime(var(n)).rc();
        let grows = le(at(var("f"), "i"), at(prime("f"), "i"));
        let still = Kera::Eq(prime("g"), var("g")).rc();
        let t = over(true, "i", Kera::Or(vec![grows, still]).rc());
        let (_, saved, whole) = judged(&t, true, true);
        assert_eq!(whole, 0);
        assert!(saved > 0);
    }

    /// `LET x == f[1] IN \A i : x <= g[i]`: what is under the `LET` has not
    /// read `f`, and is told by what `x` is.
    #[test]
    fn a_part_is_told_by_the_let_it_is_under() {
        let t = Kera::Let {
            var: Name::from("x"),
            value: Kera::FunApp(var("f"), int(1)).rc(),
            body: over(true, "i", le(var("x"), at(var("g"), "i"))),
        }
        .rc();
        let (_, saved, whole) = judged(&t, false, true);
        assert_eq!(whole, 0);
        assert!(saved > 0);
    }

    /// `LET u == f[1] IN u' >= u \\/ f'[2] = 0`, and the same through another
    /// `LET`: `u'` is `f'[1]`, and not what `f[1]` is.
    #[test]
    fn a_primed_let_is_its_definition_in_the_next_state() {
        let prime = |t: KeraRef| Kera::Prime(t).rc();
        let is = |x: &str, value: KeraRef, body: KeraRef| {
            let var = Name::from(x);
            Kera::Let { var, value, body }.rc()
        };
        let first = || Kera::FunApp(var("f"), int(1)).rc();
        let zero = || Kera::Eq(Kera::FunApp(prime(var("f")), int(2)).rc(), int(0)).rc();
        let grows = |x: &str| Kera::Or(vec![le(var("u"), prime(var(x))), zero()]).rc();
        for t in [
            is("u", first(), grows("u")),
            is("u", first(), is("v", var("u"), grows("v"))),
        ] {
            for recording in [false, true] {
                assert_eq!(judged(&t, true, recording).2, 0);
            }
        }
    }

    /// `LET x == f[9] IN f[1] <= 1 \/ x = 0`: the evaluator asks for `x`
    /// where it is used, so whether there is an error is its to say.
    #[test]
    fn what_goes_wrong_on_the_way_is_left_to_the_evaluator() {
        let t = Kera::Let {
            var: Name::from("x"),
            value: Kera::FunApp(var("f"), int(9)).rc(),
            body: Kera::Or(vec![
                le(Kera::FunApp(var("f"), int(1)).rc(), int(1)),
                Kera::Eq(var("x"), int(0)).rc(),
            ])
            .rc(),
        }
        .rc();
        // Until going into it is found not to pay.
        let (_, saved, whole) = judged(&t, false, true);
        assert!(whole > 0 && saved == 0, "{whole} evaluated whole");
    }
}
