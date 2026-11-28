//! `tests`: tests for `ff_euf`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;
use nixie_core::ast::TermManager;
use num_bigint::BigUint;

fn ff_manager() -> TermManager {
    let mut m = TermManager::new();
    m.sorts
        .finite_field(BigUint::from(7u32))
        .expect("prime modulus");
    m
}

fn ff7(m: &mut TermManager) -> nixie_core::sort::SortId {
    m.sorts
        .find_finite_field(&BigUint::from(7u32))
        .expect("field interned")
}

#[test]
fn congruence_after_arg_merge() {
    let mut m = ff_manager();
    let s = ff7(&mut m);
    let x = m.mk_var("x", s);
    let y = m.mk_var("y", s);
    let fx = m.mk_apply("f", [x], s);
    let fy = m.mk_apply("f", [y], s);
    let eq = m.mk_eq(x, y);
    let mut cc = CongruenceClosure::new();
    cc.register_dag(&m, eq);
    cc.register_dag(&m, fx);
    cc.register_dag(&m, fy);
    cc.merge(x, y);
    cc.propagate();
    assert_eq!(cc.are_equal(fx, fy), Some(true));
}

#[test]
fn no_congruence_without_merge() {
    let mut m = ff_manager();
    let s = ff7(&mut m);
    let x = m.mk_var("x", s);
    let y = m.mk_var("y", s);
    let fx = m.mk_apply("f", [x], s);
    let fy = m.mk_apply("f", [y], s);
    let _ = m.mk_eq(x, y);
    let mut cc = CongruenceClosure::new();
    cc.register_dag(&m, x);
    cc.register_dag(&m, y);
    cc.propagate();
    assert_eq!(cc.are_equal(fx, fy), None);
    // Register the applications themselves: still separate classes.
    cc.register_dag(&m, fx);
    cc.register_dag(&m, fy);
    cc.propagate();
    assert_eq!(cc.are_equal(fx, fy), Some(false));
}

#[test]
fn transitive_congruence_chain() {
    // f(x) = f(y) once x = y, g(f(x)) = g(f(y)) transitively.
    let mut m = ff_manager();
    let s = ff7(&mut m);
    let x = m.mk_var("x", s);
    let y = m.mk_var("y", s);
    let fx = m.mk_apply("f", [x], s);
    let fy = m.mk_apply("f", [y], s);
    let gfx = m.mk_apply("g", [fx], s);
    let gfy = m.mk_apply("g", [fy], s);
    let mut cc = CongruenceClosure::new();
    cc.register_dag(&m, gfx);
    cc.register_dag(&m, gfy);
    cc.merge(x, y);
    cc.propagate();
    assert_eq!(cc.are_equal(fx, fy), Some(true));
    assert_eq!(cc.are_equal(gfx, gfy), Some(true));
}

#[test]
fn binary_function_congruence() {
    let mut m = ff_manager();
    let s = ff7(&mut m);
    let x1 = m.mk_var("x1", s);
    let x2 = m.mk_var("x2", s);
    let y1 = m.mk_var("y1", s);
    let y2 = m.mk_var("y2", s);
    let h1 = m.mk_apply("h", [x1, x2], s);
    let h2 = m.mk_apply("h", [y1, y2], s);
    let mut cc = CongruenceClosure::new();
    cc.register_dag(&m, h1);
    cc.register_dag(&m, h2);
    cc.merge(x1, y1);
    cc.propagate();
    assert_eq!(
        cc.are_equal(h1, h2),
        Some(false),
        "one arg alone is not congruence"
    );
    cc.merge(x2, y2);
    cc.propagate();
    assert_eq!(cc.are_equal(h1, h2), Some(true));
}

#[test]
fn classes_are_deterministic_and_complete() {
    let mut m = ff_manager();
    let s = ff7(&mut m);
    let a = m.mk_var("a", s);
    let b = m.mk_var("b", s);
    let c = m.mk_var("c", s);
    let d = m.mk_var("d", s);
    let mut cc = CongruenceClosure::new();
    for t in [a, b, c, d] {
        cc.register_dag(&m, t);
    }
    cc.merge(a, b);
    cc.merge(b, c);
    cc.propagate();
    let classes = cc.nonsingleton_classes();
    assert_eq!(classes.len(), 1, "one nonsingleton class: {classes:?}");
    assert_eq!(classes[0], vec![a, b, c]);
}

/// A plain union-find over terms, for the oracle below.
struct Terms(FxHashMap<TermId, TermId>);

impl Terms {
    fn new(terms: &[TermId]) -> Self {
        Self(terms.iter().map(|&t| (t, t)).collect())
    }

    fn find(&mut self, t: TermId) -> TermId {
        let mut root = t;
        while self.0[&root] != root {
            root = self.0[&root];
        }
        let mut cur = t;
        while self.0[&cur] != cur {
            let next = self.0[&cur];
            self.0.insert(cur, root);
            cur = next;
        }
        root
    }

    fn union(&mut self, a: TermId, b: TermId) -> bool {
        let (ra, rb) = (self.find(a), self.find(b));
        if ra == rb {
            return false;
        }
        self.0.insert(rb, ra);
        true
    }
}

/// The closure is exactly the congruence closure of `merges`: its
/// classes equal the definition's – the asserted pairs, then every two
/// applications of one function with pairwise-equal argument classes,
/// until nothing changes – and no two such applications are left apart.
fn assert_is_the_closure(cc: &CongruenceClosure, merges: &[(TermId, TermId)]) {
    let mut oracle = Terms::new(&cc.nodes);
    for &(a, b) in merges {
        oracle.union(a, b);
    }
    let apps: Vec<Option<(Spur, Vec<TermId>)>> = cc
        .app_info
        .iter()
        .map(|info| info.as_ref().map(|(func, args)| (*func, args.to_vec())))
        .collect();
    loop {
        let mut changed = false;
        for (i, app_i) in apps.iter().enumerate() {
            for (j, app_j) in apps.iter().enumerate().skip(i + 1) {
                let (Some((func_i, args_i)), Some((func_j, args_j))) = (app_i, app_j) else {
                    continue;
                };
                let (t_i, t_j) = (cc.nodes[i], cc.nodes[j]);
                if func_i != func_j
                    || args_i.len() != args_j.len()
                    || !args_i
                        .iter()
                        .chain(args_j)
                        .all(|a| cc.node_of.contains_key(a))
                {
                    continue;
                }
                let congruent = args_i
                    .iter()
                    .zip(args_j)
                    .all(|(&a, &b)| oracle.find(a) == oracle.find(b));
                if congruent && oracle.union(t_i, t_j) {
                    changed = true;
                }
            }
        }
        if !changed {
            break;
        }
    }
    for (i, &a) in cc.nodes.iter().enumerate() {
        for &b in &cc.nodes[i + 1..] {
            assert_eq!(
                cc.are_equal(a, b),
                Some(oracle.find(a) == oracle.find(b)),
                "the closure and the definition disagree on {a:?} and {b:?}"
            );
        }
    }
    for (i, _) in cc.nodes.iter().enumerate() {
        let root = cc.find(i as u32);
        assert!(
            cc.class_members[root as usize].contains(&(i as u32)),
            "node {i} missing from its root's member list"
        );
    }
    assert!(cc.pending.is_empty(), "a class left un-appended");
}

/// The fixpoint the retired rule computed, on a second closure: every
/// round rebuilt the signature table from scratch and merged every pair
/// it found, until a round found none. The union is the retired one –
/// rank alone, no member list.
fn propagate_in_rounds(cc: &mut CongruenceClosure) {
    loop {
        let mut sig: FxHashMap<(Spur, SmallVec<[u32; 4]>), u32> = FxHashMap::default();
        let mut merges: Vec<(u32, u32)> = Vec::new();
        for (idx, info) in cc.app_info.iter().enumerate() {
            let Some((func, args)) = info else {
                continue;
            };
            let mut reps: SmallVec<[u32; 4]> = SmallVec::new();
            let mut ok = true;
            for &arg in args {
                match cc.node_of.get(&arg) {
                    Some(n) => reps.push(cc.find(n.0)),
                    None => {
                        ok = false;
                        break;
                    }
                }
            }
            if !ok {
                continue;
            }
            let key = (*func, reps);
            match sig.get(&key) {
                Some(&other) => {
                    if cc.find(other) != cc.find(idx as u32) {
                        merges.push((idx as u32, other));
                    }
                }
                None => {
                    sig.insert(key, idx as u32);
                }
            }
        }
        if merges.is_empty() {
            return;
        }
        for (a, b) in merges {
            let mut ra = cc.find(a);
            let mut rb = cc.find(b);
            if ra == rb {
                continue;
            }
            if cc.rank[ra as usize] < cc.rank[rb as usize] {
                std::mem::swap(&mut ra, &mut rb);
            }
            cc.parent[rb as usize] = ra;
            if cc.rank[ra as usize] == cc.rank[rb as usize] {
                cc.rank[ra as usize] += 1;
            }
        }
    }
}

struct Lcg(u64);

impl Lcg {
    fn next(&mut self) -> u64 {
        self.0 = self
            .0
            .wrapping_mul(6364136223846793005)
            .wrapping_add(1442695040888963407);
        self.0 >> 33
    }

    fn below(&mut self, n: usize) -> usize {
        (self.next() % n as u64) as usize
    }
}

/// A random goal over 𝔽₇: six variables, three constants, three sums,
/// then `layers` layers of four applications each, mostly over the
/// previous layer and the current one – shared subterms, chains and
/// diamonds of arbitrary depth.
fn random_terms(m: &mut TermManager, rng: &mut Lcg, layers: usize) -> Vec<TermId> {
    let s = ff7(m);
    let field = match m.sorts.get(s).map(|sort| sort.kind.clone()) {
        Some(SortKind::FiniteField(id)) => id,
        _ => panic!("field sort"),
    };
    let mut all: Vec<TermId> = Vec::new();
    for i in 0..6 {
        all.push(m.mk_var(&format!("v{i}"), s));
    }
    for i in 0..3i32 {
        all.push(m.mk_ff_const(field, i.into()).expect("constant"));
    }
    for _ in 0..3 {
        let a = all[rng.below(all.len())];
        let b = all[rng.below(all.len())];
        all.push(m.mk_ff_add([a, b]).expect("field terms"));
    }
    for layer in 0..layers {
        let mut built: Vec<TermId> = Vec::new();
        for k in 0..4 {
            let arity = 1 + rng.below(2);
            let args: Vec<TermId> = (0..arity)
                .map(|_| {
                    if layer > 0 && !built.is_empty() && rng.below(4) != 0 {
                        built[rng.below(built.len())]
                    } else {
                        all[rng.below(all.len())]
                    }
                })
                .collect();
            built.push(m.mk_apply(&format!("f{layer}_{k}"), args, s));
        }
        all.extend(built);
    }
    all
}

/// On random goals, with merges and further registrations interleaved
/// over several `propagate` calls, the queued fixpoint reaches the
/// partition the retired rounds reached and the definition prescribes.
#[test]
fn the_queued_fixpoint_is_the_rounds_and_the_definition() {
    let mut rng = Lcg(0xc099_e5e5_0001);
    for round in 0..400 {
        let mut m = ff_manager();
        let layers = 3 + rng.below(3);
        let all = random_terms(&mut m, &mut rng, layers);
        let extra = random_terms(&mut m, &mut rng, 1);
        let mut cc = CongruenceClosure::new();
        let mut retired = CongruenceClosure::new();
        let mut merges: Vec<(TermId, TermId)> = Vec::new();
        let mut registered = 0;
        for step in 0..4 {
            // Some terms of the goal join between fixpoints.
            let up_to = (registered + 5 + rng.below(6)).min(all.len());
            for &t in &all[registered..up_to] {
                cc.register_dag(&m, t);
                retired.register_dag(&m, t);
            }
            registered = up_to;
            for _ in 0..1 + rng.below(3) {
                let a = all[rng.below(registered.max(1))];
                let b = all[rng.below(registered.max(1))];
                cc.merge(a, b);
                retired.merge(a, b);
                merges.push((a, b));
            }
            cc.propagate();
            propagate_in_rounds(&mut retired);
            for (i, &a) in cc.nodes.iter().enumerate() {
                for &b in &cc.nodes[i + 1..] {
                    assert_eq!(
                        cc.are_equal(a, b),
                        retired.are_equal(a, b),
                        "round {round}, step {step}: the queue and the rounds disagree on {a:?}, {b:?}"
                    );
                }
            }
            assert_is_the_closure(&cc, &merges);
            // A second propagation with nothing new changes nothing.
            cc.propagate();
            assert_is_the_closure(&cc, &merges);
        }
        // Terms registered after every merge are signed at the next call.
        for &t in &extra {
            cc.register_dag(&m, t);
            retired.register_dag(&m, t);
        }
        cc.propagate();
        propagate_in_rounds(&mut retired);
        for (i, &a) in cc.nodes.iter().enumerate() {
            for &b in &cc.nodes[i + 1..] {
                assert_eq!(cc.are_equal(a, b), retired.are_equal(a, b));
            }
        }
        assert_is_the_closure(&cc, &merges);
    }
}

/// `x = y ⟹ fⁿ(x) = fⁿ(y)`: one re-signing per level. The retired
/// rounds took one whole pass over every application per level – n
/// passes over 2n applications for a chain of depth n.
#[test]
fn a_chain_closes_in_one_resigning_per_level() {
    let mut m = ff_manager();
    let s = ff7(&mut m);
    let x = m.mk_var("x", s);
    let y = m.mk_var("y", s);
    let n = 500;
    let (mut cx, mut cy) = (x, y);
    for _ in 0..n {
        cx = m.mk_apply("f", [cx], s);
        cy = m.mk_apply("f", [cy], s);
    }
    let mut cc = CongruenceClosure::new();
    cc.register_dag(&m, cx);
    cc.register_dag(&m, cy);
    cc.propagate();
    assert_eq!(cc.are_equal(cx, cy), Some(false));
    assert_eq!(cc.signs, 2 * n, "every application is signed once");
    cc.merge(x, y);
    cc.propagate();
    assert_eq!(cc.are_equal(cx, cy), Some(true));
    assert_eq!(cc.signs, 3 * n, "one re-signing per level of the chain");
}

/// Classes that lose before the first `propagate` still end up whole on
/// their root's list: five merges in a row, one call.
#[test]
fn merges_before_a_propagate_queue_their_chunks() {
    let mut m = ff_manager();
    let s = ff7(&mut m);
    let vars: Vec<TermId> = (0..6).map(|i| m.mk_var(&format!("w{i}"), s)).collect();
    let mut cc = CongruenceClosure::new();
    for &v in &vars {
        cc.register_dag(&m, v);
    }
    for pair in vars.windows(2) {
        cc.merge(pair[0], pair[1]);
    }
    cc.propagate();
    assert_eq!(cc.nonsingleton_classes(), vec![vars.clone()]);
    let root = cc.find(0);
    assert_eq!(cc.class_members[root as usize].len(), vars.len());
}
