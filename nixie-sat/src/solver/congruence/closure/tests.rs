//! Brute-force property tests for the closure: random small circuits, every
//! derived fact checked against every assignment.  The family is the one
//! that caught the two sign errors of the first draft; the four targeted
//! tests below pin those rules by hand.

use super::*;
use crate::literal::{LBool, Var};
use smallvec::smallvec;

/// A tiny level-0 solver over a clause list: enough of a host to run the
/// closure and to brute-force its output.  In tracer mode (`proof`) it plays
/// a forward DRAT checker: every lemma the closure logs must be RUP on the
/// clauses and the lemmas before it, or the test fails.
struct Mini {
    n: usize,
    clauses: Vec<Vec<Lit>>,
    value: Vec<LBool>,
    queue: VecDeque<Lit>,
    fresh: Vec<Lit>,
    merges: Vec<(Lit, Lit)>,
    units: Vec<Lit>,
    conflict: bool,
    proof: bool,
    /// Lemmas logged in tracer mode, and the first that was not RUP, with
    /// the host's clauses and values at that moment.
    lemmas: usize,
    not_rup: Option<String>,
    /// The closure's events, in order (a failing seed reports them).
    events: Vec<String>,
}

impl Mini {
    fn new(n: usize) -> Self {
        Self {
            n,
            clauses: Vec::new(),
            value: vec![LBool::Undef; 2 * (n + 1)],
            queue: VecDeque::new(),
            fresh: Vec::new(),
            merges: Vec::new(),
            units: Vec::new(),
            conflict: false,
            proof: false,
            lemmas: 0,
            not_rup: None,
            events: Vec::new(),
        }
    }

    /// Assume the negation of `lits` and propagate: a conflict means the
    /// clause is RUP.  The assignment, and the log of fresh units the
    /// closure reads, are restored afterwards: an assumption is not a fact.
    fn rup(&mut self, lits: &[Lit]) -> bool {
        let saved = self.value.clone();
        let saved_conflict = self.conflict;
        let saved_fresh = core::mem::take(&mut self.fresh);
        let mut falsified = false;
        for &l in lits {
            match self.value_of(l) {
                LBool::True => falsified = true,
                LBool::False => {}
                LBool::Undef => self.set(l.negate()),
            }
        }
        self.queue.clear();
        for &l in lits {
            if self.value_of(l) == LBool::False {
                self.queue.push_back(l.negate());
            }
        }
        let ok = falsified || !self.propagate();
        self.value = saved;
        self.conflict = saved_conflict;
        self.fresh = saved_fresh;
        self.queue.clear();
        ok
    }

    /// Log a lemma as a tracer-mode host does: fixed literals dropped, a
    /// satisfied or tautological clause skipped, RUP checked, then added.
    fn lemma(&mut self, lits: &[Lit]) {
        if self.conflict {
            return;
        }
        if lits.iter().any(|&l| self.value_of(l) == LBool::True) {
            return;
        }
        let mut kept: Vec<Lit> = lits
            .iter()
            .copied()
            .filter(|&l| self.value_of(l) == LBool::Undef)
            .collect();
        kept.sort_by_key(|l| l.code());
        kept.dedup();
        if kept.iter().any(|&l| kept.contains(&l.negate())) {
            return;
        }
        if kept.is_empty() {
            self.conflict = true;
            return;
        }
        if !self.rup(&kept) && self.not_rup.is_none() {
            let values: Vec<String> = (0..self.n)
                .map(|v| format!("{v}: {:?}", self.value_of(Lit::pos(Var::new(v as u32)))))
                .collect();
            let clauses: Vec<String> = self.clauses.iter().map(|c| format!("{c:?}")).collect();
            self.not_rup = Some(format!(
                "lemma {kept:?} (logged as {lits:?}) is not RUP; values {values:?}; clauses {clauses:?}"
            ));
        }
        self.lemmas += 1;
        self.add(&kept);
        if let [u] = kept.as_slice() {
            self.set(*u);
        }
        self.propagate();
    }

    fn value_of(&self, l: Lit) -> LBool {
        self.value[l.code() as usize]
    }

    /// Unit propagation to a fixpoint; `false` on a conflict.
    fn propagate(&mut self) -> bool {
        while let Some(l) = self.queue.pop_front() {
            for i in 0..self.clauses.len() {
                let c = self.clauses[i].clone();
                if c.contains(&l) || !c.contains(&l.negate()) {
                    continue;
                }
                if c.iter().any(|&x| self.value_of(x) == LBool::True) {
                    continue;
                }
                let unassigned: Vec<Lit> = c
                    .iter()
                    .copied()
                    .filter(|&x| self.value_of(x) == LBool::Undef)
                    .collect();
                match unassigned.as_slice() {
                    [] => {
                        self.conflict = true;
                        return false;
                    }
                    [u] => self.set(*u),
                    _ => {}
                }
            }
        }
        !self.conflict
    }

    fn set(&mut self, l: Lit) {
        if self.value_of(l) != LBool::Undef {
            return;
        }
        self.value[l.code() as usize] = LBool::True;
        self.value[l.negate().code() as usize] = LBool::False;
        self.fresh.push(l);
        self.queue.push_back(l);
    }

    fn add(&mut self, lits: &[Lit]) {
        self.clauses.push(lits.to_vec());
    }

    /// Fix a literal as a unit clause would.
    fn fix(&mut self, l: Lit) {
        self.add(&[l]);
        self.set(l);
        self.propagate();
    }

    /// Every assignment satisfying all clauses.
    fn models(&self) -> Vec<Vec<bool>> {
        let mut out = Vec::new();
        for bits in 0..(1u32 << self.n) {
            let asg: Vec<bool> = (0..self.n).map(|v| bits >> v & 1 == 1).collect();
            let sat = |l: Lit| asg[l.var().index()] == l.is_pos();
            if self.clauses.iter().all(|c| c.iter().any(|&l| sat(l))) {
                out.push(asg);
            }
        }
        out
    }
}

impl Host for Mini {
    fn value(&mut self, lit: Lit) -> LBool {
        self.value_of(lit)
    }
    fn assign(&mut self, lit: Lit, why: Why) -> bool {
        if self.value_of(lit) == LBool::False {
            self.conflict = true;
            return false;
        }
        self.events.push(format!("assign {lit:?} {why:?}"));
        self.units.push(lit);
        if self.value_of(lit) == LBool::Undef {
            if self.proof {
                self.lemma(&[lit]);
            } else {
                self.set(lit);
                self.propagate();
            }
        }
        !self.conflict
    }
    fn fresh_units(&mut self, out: &mut Vec<Lit>) {
        out.append(&mut self.fresh);
    }
    fn add_clause(&mut self, lits: &[Lit], why: Why) {
        self.events.push(format!("clause {lits:?} {why:?}"));
        if self.proof {
            self.lemma(lits);
            return;
        }
        self.add(lits);
        if lits.iter().any(|&l| self.value_of(l) == LBool::True) {
            return;
        }
        let rest: Vec<Lit> = lits
            .iter()
            .copied()
            .filter(|&l| self.value_of(l) == LBool::Undef)
            .collect();
        match rest.len() {
            0 => self.conflict = true,
            1 => {
                self.set(rest[0]);
                self.propagate();
            }
            _ => {}
        }
    }
    fn merge(&mut self, a: Lit, b: Lit, why: Why) {
        self.events.push(format!("merge {a:?} = {b:?} {why:?}"));
        if self.proof {
            self.lemma(&[a.negate(), b]);
            self.lemma(&[a, b.negate()]);
            return;
        }
        self.merges.push((a, b));
    }
    fn wants_proof_clauses(&self) -> bool {
        self.proof
    }
    fn conflict(&mut self) {
        self.conflict = true;
    }
}

/// xorshift64*, so the circuits are the same on every run.
struct Rng(u64);
impl Rng {
    fn next(&mut self) -> u64 {
        let mut x = self.0;
        x ^= x >> 12;
        x ^= x << 25;
        x ^= x >> 27;
        self.0 = x;
        x.wrapping_mul(0x2545_F491_4F6C_DD1D)
    }
    fn below(&mut self, n: u64) -> u64 {
        self.next() % n
    }
    fn coin(&mut self, p: u64) -> bool {
        self.below(100) < p
    }
}

fn v(i: usize) -> Lit {
    Lit::pos(Var::new(i as u32))
}

/// The clauses that define `o` as the gate of `ins`.
fn define(kind: &str, o: Lit, ins: &[Lit]) -> Vec<Vec<Lit>> {
    let n = |l: Lit| l.negate();
    match kind {
        "and" => vec![
            vec![n(ins[0]), n(ins[1]), o],
            vec![n(o), ins[0]],
            vec![n(o), ins[1]],
        ],
        "or" => vec![
            vec![ins[0], ins[1], n(o)],
            vec![o, n(ins[0])],
            vec![o, n(ins[1])],
        ],
        "and3" => vec![
            vec![n(ins[0]), n(ins[1]), n(ins[2]), o],
            vec![n(o), ins[0]],
            vec![n(o), ins[1]],
            vec![n(o), ins[2]],
        ],
        "xor3" => {
            // `o = i0 ⊕ i1 ⊕ i2`: each clause forbids one assignment that
            // falsifies it – an even pattern of the inputs with `o` true,
            // an odd one with `o` false.
            let mut c = Vec::new();
            for bits in 0..8 {
                let l = |k: usize, shift: u32| {
                    if bits >> shift & 1 == 1 {
                        n(ins[k])
                    } else {
                        ins[k]
                    }
                };
                c.push(vec![
                    l(0, 0),
                    l(1, 1),
                    l(2, 2),
                    if (bits & 1 ^ bits >> 1 & 1 ^ bits >> 2 & 1) == 1 {
                        o
                    } else {
                        n(o)
                    },
                ]);
            }
            c
        }
        "xor" => vec![
            vec![n(o), ins[0], ins[1]],
            vec![n(o), n(ins[0]), n(ins[1])],
            vec![o, n(ins[0]), ins[1]],
            vec![o, ins[0], n(ins[1])],
        ],
        "ite" => vec![
            vec![n(o), n(ins[0]), ins[1]],
            vec![n(o), ins[0], ins[2]],
            vec![o, n(ins[0]), n(ins[1])],
            vec![o, ins[0], n(ins[2])],
        ],
        _ => unreachable!(),
    }
}

/// One random circuit: the clauses, the gates whose clauses all survived,
/// and the variable count.
struct Circuit {
    n: usize,
    clauses: Vec<Vec<Lit>>,
    gates: Vec<(String, Lit, Vec<Lit>)>,
}

fn circuit(seed: u64) -> Circuit {
    let mut rng = Rng(seed.wrapping_mul(0x9E37_79B9_7F4A_7C15) | 1);
    let n_in = 2 + rng.below(3) as usize;
    let n_gates = 1 + rng.below(6) as usize;
    let n = n_in + n_gates;
    let mut clauses = Vec::new();
    let mut gates = Vec::new();
    for g in 0..n_gates {
        let o = v(n_in + g);
        let mut kind =
            ["and", "xor", "ite", "or", "and", "xor", "xor3", "and3"][rng.below(8) as usize];
        if matches!(kind, "ite" | "xor3" | "and3") && n_in + g < 3 {
            kind = "and";
        }
        let arity = if matches!(kind, "ite" | "xor3" | "and3") {
            3
        } else {
            2
        };
        let mut ins: Vec<Lit> = Vec::new();
        while ins.len() < arity {
            let cand = v(rng.below((n_in + g) as u64) as usize);
            let cand = if rng.coin(30) { cand.negate() } else { cand };
            if ins.iter().all(|&l| l.var() != cand.var()) {
                ins.push(cand);
            }
        }
        let def = define(kind, o, &ins);
        gates.push((kind.to_string(), o, ins));
        clauses.extend(def);
    }
    if rng.coin(20) {
        let i = rng.below(clauses.len() as u64) as usize;
        clauses.remove(i);
    }
    for _ in 0..rng.below(4) {
        let k = 1 + rng.below(3);
        let mut c: Vec<Lit> = Vec::new();
        while c.len() < k as usize {
            let cand = v(rng.below(n as u64) as usize);
            let cand = if rng.coin(50) { cand.negate() } else { cand };
            if c.iter().all(|&l| l.var() != cand.var()) {
                c.push(cand);
            }
        }
        clauses.push(c);
    }
    // A gate counts only when each of its clauses is still present.
    gates.retain(|(tag, o, ins)| define(tag, *o, ins).iter().all(|d| clauses.contains(d)));
    Circuit { n, clauses, gates }
}

/// Feed a gate under every reading the clause scan produces: the definition
/// itself, and for an XOR or ITE the same relation with another literal as
/// the output.
fn feed(c: &mut Closure, kind: &str, o: Lit, ins: &[Lit]) {
    match kind {
        "and" => c.add_gate(&GateDef {
            tag: Tag::And,
            lhs: o,
            rhs: ins.iter().copied().collect(),
        }),
        "or" => c.add_gate(&GateDef {
            tag: Tag::And,
            lhs: o.negate(),
            rhs: ins.iter().map(|l| l.negate()).collect(),
        }),
        "xor" => {
            // `o = i0 ⊕ i1` has three outputs; each gate is `T·x = i ⊕ j`
            // with positive variables.
            for (x, (a, b)) in [
                (o, (ins[0], ins[1])),
                (ins[0], (o, ins[1])),
                (ins[1], (o, ins[0])),
            ] {
                // `x = a ⊕ b` with signed inputs is `(sa·sb)·x = va ⊕ vb`.
                let sign = if a.is_pos() == b.is_pos() { 1 } else { -1 };
                let sign = sign * if x.is_pos() { 1 } else { -1 };
                let lhs = if sign > 0 {
                    Lit::pos(x.var())
                } else {
                    Lit::neg(x.var())
                };
                let rhs = smallvec![Lit::pos(a.var()), Lit::pos(b.var())];
                c.add_gate(&GateDef {
                    tag: Tag::Xor,
                    lhs,
                    rhs,
                });
            }
        }
        "and3" => c.add_gate(&GateDef {
            tag: Tag::And,
            lhs: o,
            rhs: ins.iter().copied().collect(),
        }),
        "xor3" => {
            // `o ⊕ i0 ⊕ i1 ⊕ i2 = 0` over signed inputs: a parity over four
            // variables, each the output of one gate.  Multiplying by the
            // sign of the output's term puts it in the engine's form,
            // `T·w = u ⊕ (su·sv)v ⊕ (su·st)t`.
            let sgn = |l: Lit| if l.is_pos() { 1 } else { -1 };
            let lit = |sign: i32, l: Lit| {
                if sign > 0 {
                    Lit::pos(l.var())
                } else {
                    Lit::neg(l.var())
                }
            };
            let terms = [o, ins[0], ins[1], ins[2]];
            for w in 0..4 {
                let others: Vec<Lit> = (0..4).filter(|&k| k != w).map(|k| terms[k]).collect();
                let (sw, su, sv, st) = (
                    sgn(terms[w]),
                    sgn(others[0]),
                    sgn(others[1]),
                    sgn(others[2]),
                );
                c.add_gate(&GateDef {
                    tag: Tag::Xor,
                    lhs: lit(sw * su, terms[w]),
                    rhs: smallvec![
                        lit(1, others[0]),
                        lit(su * sv, others[1]),
                        lit(su * st, others[2])
                    ],
                });
            }
        }
        "ite" => {
            c.add_gate(&GateDef {
                tag: Tag::Ite,
                lhs: o,
                rhs: ins.iter().copied().collect(),
            });
            // The two presentations of the same function, `(c, t, e)` and
            // `(¬c, e, t)`, and of its complement, `(c, ¬t, ¬e)` and
            // `(¬c, ¬e, ¬t)` – never `(¬c, ¬t, ¬e)`, which is another
            // function.
            let (c0, t0, e0) = (ins[0], ins[1], ins[2]);
            for (lhs, rhs) in [
                (o, smallvec![c0.negate(), e0, t0]),
                (o.negate(), smallvec![c0, t0.negate(), e0.negate()]),
                (o.negate(), smallvec![c0.negate(), e0.negate(), t0.negate()]),
            ] {
                c.add_gate(&GateDef {
                    tag: Tag::Ite,
                    lhs,
                    rhs,
                });
            }
        }
        _ => unreachable!(),
    }
}

fn run(seed: u64) -> (Mini, Vec<Vec<bool>>, usize, usize) {
    run_mode(seed, false)
}

/// The circuit with a host in tracer mode.
fn run_traced(seed: u64) -> (Mini, Vec<Vec<bool>>, usize, usize) {
    run_mode(seed, true)
}

fn run_mode(seed: u64, proof: bool) -> (Mini, Vec<Vec<bool>>, usize, usize) {
    let cir = circuit(seed);
    let n_clauses = cir.clauses.len();
    let mut m = Mini::new(cir.n);
    m.proof = proof;
    for c in &cir.clauses {
        m.add(c);
    }
    // The level-0 units, as the solver would have propagated them.
    for c in &cir.clauses {
        if c.len() == 1 {
            m.set(c[0]);
        }
    }
    m.propagate();
    let models = m.models();
    let mut c = Closure::new(cir.n + 1);
    for (kind, o, ins) in &cir.gates {
        feed(&mut c, kind, *o, ins);
    }
    // Direct equivalences between binary clauses, as the scan finds them.
    for a in 1..=cir.n {
        for b in 1..=cir.n {
            if a == b {
                continue;
            }
            let (x, y) = (v(a), v(b));
            if cir.clauses.contains(&vec![x.negate(), y])
                && cir.clauses.contains(&vec![y.negate(), x])
            {
                c.merge(&mut m, x, y, Why::BinaryClause);
            }
        }
    }
    c.run(&mut m);
    (m, models, cir.gates.len(), n_clauses)
}

/// In tracer mode the same holds, and every lemma the closure logs is RUP
/// on what precedes it – the forward DRAT check of the reference checker,
/// on the same family.
#[test]
fn every_lemma_the_closure_logs_is_rup() {
    let mut lemmas = 0usize;
    let mut refuted = 0usize;
    for seed in 0..20_000u64 {
        let (m, models, _, _) = run_traced(seed);
        assert!(m.not_rup.is_none(), "seed {seed}: {}", m.not_rup.unwrap());
        lemmas += m.lemmas;
        if models.is_empty() {
            refuted += usize::from(m.conflict);
            continue;
        }
        assert!(
            !m.conflict,
            "seed {seed}: a conflict on a satisfiable circuit"
        );
        let holds = |l: Lit, a: &Vec<bool>| a[l.var().index()] == l.is_pos();
        for &u in &m.units {
            for a in &models {
                assert!(holds(u, a), "seed {seed}: unit {u:?} fails in a model");
            }
        }
        for c in &m.clauses {
            for a in &models {
                assert!(
                    c.iter().any(|&l| holds(l, a)),
                    "seed {seed}: clause {c:?} fails in a model"
                );
            }
        }
    }
    assert!(lemmas > 1_000, "lemmas {lemmas}");
    assert!(refuted > 100, "refutations {refuted}");
}

#[test]
fn every_fact_the_closure_derives_holds_in_every_model() {
    let mut derived = (0usize, 0usize, 0usize);
    let mut conflicts = 0;
    let mut sat_conflicts = 0;
    for seed in 0..20_000u64 {
        let (m, models, _, n_clauses) = run(seed);
        // Without a tracer the closure adds no clause: what a degenerate
        // gate still says, its own clauses already say once the classes are
        // folded, and a clause added here is a clause the search did not
        // ask for.
        assert_eq!(
            m.clauses.len(),
            n_clauses,
            "seed {seed}: a clause was added without a tracer"
        );
        if models.is_empty() {
            conflicts += usize::from(m.conflict);
            continue;
        }
        let holds = |l: Lit, a: &Vec<bool>| a[l.var().index()] == l.is_pos();
        let cir = circuit(seed);
        let report = || {
            format!(
                "seed {seed}: n = {} gates {:?} clauses {:?}\nevents {:?}",
                cir.n, cir.gates, cir.clauses, m.events
            )
        };
        assert!(
            !m.conflict,
            "a conflict on a satisfiable circuit: {}",
            report()
        );
        for &u in &m.units {
            for a in &models {
                assert!(holds(u, a), "a unit fails in a model: {}", report());
            }
        }
        for &(x, y) in &m.merges {
            for a in &models {
                assert_eq!(
                    holds(x, a),
                    holds(y, a),
                    "seed {seed}: merge {x:?} ≡ {y:?} fails in a model"
                );
            }
        }
        for c in &m.clauses {
            for a in &models {
                assert!(
                    c.iter().any(|&l| holds(l, a)),
                    "seed {seed}: clause {c:?} fails in a model"
                );
            }
        }
        sat_conflicts += usize::from(m.conflict);
        derived = (
            derived.0 + m.units.len(),
            derived.1 + m.merges.len(),
            derived.2 + 1,
        );
    }
    // The family exercises the rules: units and merges fall out of it, and
    // some of its circuits are refutable.
    assert!(derived.0 > 500 && derived.1 > 5_000, "derived {derived:?}");
    assert!(conflicts > 100, "refutations {conflicts}");
    assert_eq!(sat_conflicts, 0);
}

/// `o = a ⊕ b` with `a` true and `b` false: `o` is true.  (The first draft
/// flipped the output for a false input and derived `¬o`.)
#[test]
fn a_true_xor_input_flips_the_output_and_a_false_one_drops() {
    let mut m = Mini::new(3);
    for c in define("xor", v(2), &[v(0), v(1)]) {
        m.add(&c);
    }
    m.fix(v(0));
    m.fix(v(1).negate());
    let mut c = Closure::new(4);
    c.add_gate(&GateDef {
        tag: Tag::Xor,
        lhs: v(2),
        rhs: smallvec![v(0), v(1)],
    });
    c.run(&mut m);
    assert_eq!(m.value_of(v(2)), LBool::True);
    assert_eq!(m.value_of(v(0)), LBool::True);
    assert_eq!(m.value_of(v(1)), LBool::False);
}

/// `o = c ? ¬c : e` is `¬c ∧ e`: with `c` false and `e` false, `o` is false.
#[test]
fn a_condition_equal_to_a_branchs_negation_is_a_conjunction_with_its_negation() {
    let mut m = Mini::new(4);
    for c in define("ite", v(3), &[v(0), v(1), v(2)]) {
        m.add(&c);
    }
    // `t ≡ ¬c`.
    m.add(&[v(1).negate(), v(0).negate()]);
    m.add(&[v(1), v(0)]);
    m.fix(v(0).negate());
    m.fix(v(2).negate());
    let mut c = Closure::new(5);
    c.add_gate(&GateDef {
        tag: Tag::Ite,
        lhs: v(3),
        rhs: smallvec![v(0), v(1), v(2)],
    });
    c.run(&mut m);
    assert_eq!(m.value_of(v(3)), LBool::False);
}

/// `o = c ? t : c` is `c ∧ t`: with `c` false and `t` true, `o` is false.
#[test]
fn a_condition_equal_to_its_other_branch_is_a_conjunction() {
    let mut m = Mini::new(4);
    for c in define("ite", v(3), &[v(0), v(1), v(2)]) {
        m.add(&c);
    }
    // `e ≡ c`.
    m.add(&[v(2).negate(), v(0)]);
    m.add(&[v(2), v(0).negate()]);
    m.fix(v(0).negate());
    m.fix(v(1));
    let mut c = Closure::new(5);
    c.add_gate(&GateDef {
        tag: Tag::Ite,
        lhs: v(3),
        rhs: smallvec![v(0), v(1), v(2)],
    });
    c.run(&mut m);
    assert_eq!(m.value_of(v(3)), LBool::False);
}

/// `o = c ? t : ¬c` is `¬c ∨ t`: with `c` true and `t` false, `o` is false.
#[test]
fn a_condition_equal_to_the_negation_of_its_other_branch_is_a_disjunction() {
    let mut m = Mini::new(4);
    for c in define("ite", v(3), &[v(0), v(1), v(2)]) {
        m.add(&c);
    }
    // `e ≡ ¬c`.
    m.add(&[v(2).negate(), v(0).negate()]);
    m.add(&[v(2), v(0)]);
    m.fix(v(0));
    m.fix(v(1).negate());
    let mut c = Closure::new(5);
    c.add_gate(&GateDef {
        tag: Tag::Ite,
        lhs: v(3),
        rhs: smallvec![v(0), v(1), v(2)],
    });
    c.run(&mut m);
    assert_eq!(m.value_of(v(3)), LBool::False);
}

/// `o1 = a ∧ b`, `o2 = c ∧ d` with `a ≡ c` and `b ≡ d`: the outputs merge,
/// and `p = o1 ∧ g`, `q = o2 ∧ g` merge in their turn.
#[test]
fn congruent_gates_merge_and_the_merge_reaches_the_gates_above() {
    let mut m = Mini::new(9);
    for (o, ins) in [(4, [0, 1]), (5, [2, 3]), (7, [4, 6]), (8, [5, 6])] {
        for c in define("and", v(o), &[v(ins[0]), v(ins[1])]) {
            m.add(&c);
        }
    }
    for (x, y) in [(0, 2), (1, 3)] {
        m.add(&[v(x).negate(), v(y)]);
        m.add(&[v(y).negate(), v(x)]);
    }
    let mut c = Closure::new(10);
    for (o, ins) in [(4, [0, 1]), (5, [2, 3]), (7, [4, 6]), (8, [5, 6])] {
        c.add_gate(&GateDef {
            tag: Tag::And,
            lhs: v(o),
            rhs: smallvec![v(ins[0]), v(ins[1])],
        });
    }
    for (x, y) in [(0, 2), (1, 3)] {
        c.merge(&mut m, v(x), v(y), Why::BinaryClause);
    }
    c.run(&mut m);
    let merged = |a: usize, b: usize| {
        m.merges.iter().any(|&(x, y)| {
            let (xa, xb) = (x.var().index(), y.var().index());
            (xa, xb) == (a, b) || (xa, xb) == (b, a)
        })
    };
    assert!(merged(4, 5), "the congruent outputs merge: {:?}", m.merges);
    assert!(
        merged(7, 8),
        "and so do the gates over them: {:?}",
        m.merges
    );
}

/// An AND all of whose inputs are true is true.
#[test]
fn an_and_whose_inputs_are_all_true_is_true() {
    let mut m = Mini::new(3);
    for c in define("and", v(2), &[v(0), v(1)]) {
        m.add(&c);
    }
    m.fix(v(0));
    m.fix(v(1));
    let mut c = Closure::new(4);
    c.add_gate(&GateDef {
        tag: Tag::And,
        lhs: v(2),
        rhs: smallvec![v(0), v(1)],
    });
    c.run(&mut m);
    // Propagation reached `o` through the gate's binaries first; the closure
    // agrees and derives nothing more.
    assert_eq!(m.value_of(v(2)), LBool::True);
    assert_eq!(c.stats.units, 0);
}

/// `o = a ⊕ b` with `o ≡ a`: the parity over the rest says `b` is false.
/// With `o ≡ ¬a`, `b` is true.
#[test]
fn an_xor_whose_output_is_among_its_inputs_is_a_parity_over_the_rest() {
    for (complement, expected) in [(false, LBool::False), (true, LBool::True)] {
        let mut m = Mini::new(3);
        for c in define("xor", v(2), &[v(0), v(1)]) {
            m.add(&c);
        }
        let (first, second) = if complement {
            (vec![v(0).negate(), v(2).negate()], vec![v(0), v(2)])
        } else {
            (vec![v(0).negate(), v(2)], vec![v(0), v(2).negate()])
        };
        m.add(&first);
        m.add(&second);
        let mut c = Closure::new(4);
        c.add_gate(&GateDef {
            tag: Tag::Xor,
            lhs: v(2),
            rhs: smallvec![v(0), v(1)],
        });
        let (x, y) = if complement {
            (v(2), v(0).negate())
        } else {
            (v(2), v(0))
        };
        c.merge(&mut m, x, y, Why::BinaryClause);
        c.run(&mut m);
        assert_eq!(m.value_of(v(1)), expected, "complement = {complement}");
    }
}

/// `o = a ⊕ b` with `a ≡ b` cancels: `o` is false.  With `a ≡ ¬b`, `o` is
/// true.
#[test]
fn equal_xor_inputs_cancel_and_complementary_ones_make_the_output_true() {
    for (complement, expected) in [(false, LBool::False), (true, LBool::True)] {
        let mut m = Mini::new(3);
        for c in define("xor", v(2), &[v(0), v(1)]) {
            m.add(&c);
        }
        let (first, second) = if complement {
            (vec![v(0).negate(), v(1).negate()], vec![v(0), v(1)])
        } else {
            (vec![v(0).negate(), v(1)], vec![v(0), v(1).negate()])
        };
        m.add(&first);
        m.add(&second);
        let mut c = Closure::new(4);
        c.add_gate(&GateDef {
            tag: Tag::Xor,
            lhs: v(2),
            rhs: smallvec![v(0), v(1)],
        });
        let (x, y) = if complement {
            (v(0), v(1).negate())
        } else {
            (v(0), v(1))
        };
        c.merge(&mut m, x, y, Why::BinaryClause);
        c.run(&mut m);
        assert_eq!(m.value_of(v(2)), expected, "complement = {complement}");
    }
}
