//! Clausal congruence closure with gate rewriting: the pure half of the
//! gate-congruence pass (Biere, Fazekas, Fleury, Froleyks, SAT 2024).
//!
//! A *gate* is an equivalence `lhs ↔ f(rhs)` that the clause set entails:
//! an AND (`lhs ↔ ∧ rhs`, from the long clause and one binary per input), an
//! XOR (`lhs ↔ ⊕ rhs`, from the `2^(k-1)` clauses of one parity class) or an
//! ITE (`lhs ↔ c ? t : e`).  The closure keeps every gate *rewritten*
//! through a union-find over signed literals and through the level-0
//! assignment, and after every rewrite puts it back into a table keyed by
//! its right-hand side: two gates with one key have equal outputs (for XOR
//! and ITE the complement's key gives the negated output), and a gate that
//! became degenerate yields a unit or a merge:
//!
//! * AND: a false input makes the output false; a true input drops; `a` and
//!   `¬a` as inputs make the output false; one input left merges with it;
//!   the output among its own inputs leaves the gate with nothing to say
//!   that its own binaries do not.
//! * XOR: a true input flips the output's sign and a false one drops; `a`
//!   twice cancels, `a` and `¬a` flip; the output among its inputs turns the
//!   gate into a parity over the rest.
//! * ITE: a fixed condition selects a branch; a fixed branch is an AND in
//!   disguise; equal branches merge with the output; a condition equal to a
//!   branch or to its negation is an AND in disguise too (evaluate
//!   `c ? t : e` on both values of `c`); an output equal to one of the three
//!   leaves the gate (its clauses already say the rest); `¬t = c ? t : e`
//!   forces `¬c`.
//!
//! Every merge and every unit is an event for the [`Host`], which applies it
//! to the solver and reports the literals that propagation then fixed; those
//! schedule the gates around them, so the closure runs to a fixpoint over
//! gates and unit propagation together.
//!
//! The pass before this one lacked the rewriting: it unioned the outputs of
//! gates that already agreed and never looked at a gate again, so it derived
//! no unit (issue #172).  Two of the rules above were wrong in the first
//! draft of this file and were caught by the brute-force tests below, not by
//! the benchmark: the XOR sign, and three of the four ITE overlaps.

use crate::literal::{LBool, Lit};
use crate::prelude::*;
use smallvec::{SmallVec, smallvec};

#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub(super) enum Tag {
    And,
    Xor,
    Ite,
}

/// A gate as the clause scan found it: `lhs ↔ f(rhs)`, entailed by clauses.
#[derive(Clone, Debug)]
pub(super) struct GateDef {
    pub tag: Tag,
    pub lhs: Lit,
    pub rhs: SmallVec<[Lit; 4]>,
}

/// Why a fact was derived.  Statistics; and under a tracer, which facts
/// need clauses logged before them to be RUP: an XOR or ITE congruence, a
/// degenerate XOR, an ITE turned AND, and the two forced-condition units.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
#[repr(u8)]
pub(super) enum Why {
    /// Two binary clauses `(¬a ∨ b)` and `(¬b ∨ a)`.
    BinaryClause = 0,
    /// Two gates with one right-hand side.
    AndCongruence,
    XorCongruence,
    IteCongruence,
    /// An AND or XOR with one input left.
    UnaryAnd,
    UnaryXor,
    /// An AND with a false input, with an input that is the output's
    /// negation, or with no input left.
    AndUnit,
    /// A parity over no variable.
    XorUnit,
    /// `c ? t : e` with `c` fixed.
    IteCond,
    /// `c ? t : e` with both branches fixed to one value.
    IteBoth,
    /// `c ? t : e` with `t` and `e` fixed to different values.
    IteOpposite,
    /// `c ? t : t`.
    IteBranches,
    /// `¬t = c ? t : e` forces `¬c`; `¬e = c ? t : e` forces `c`.
    IteNegThen,
    IteNegElse,
    /// A unit through a merge: one side of a class was fixed.
    ViaMerge,
}

pub(super) const WHY_COUNT: usize = 1 + Why::ViaMerge as usize;

#[derive(Debug, Clone, Copy, Default)]
pub(super) struct Stats {
    /// AND, XOR, ITE gates as registered.
    pub gates: [usize; 3],
    pub merges: usize,
    pub units: usize,
    pub clauses: usize,
    pub conversions: usize,
    pub steps: usize,
    /// Merges by [`Why`].
    pub merges_by: [usize; WHY_COUNT],
    /// Units by [`Why`].
    pub units_by: [usize; WHY_COUNT],
}

/// The solver side of the closure.
pub(super) trait Host {
    /// Level-0 value of `lit`.
    fn value(&mut self, lit: Lit) -> LBool;
    /// Make `lit` true at decision level 0 and propagate.  `false` on a
    /// conflict, in which case the formula is unsatisfiable.
    fn assign(&mut self, lit: Lit, why: Why) -> bool;
    /// Append the literals made true since the last call, propagation
    /// included.
    fn fresh_units(&mut self, out: &mut Vec<Lit>);
    /// Add an entailed clause (two or three literals).  Only asked for
    /// under a tracer: the clauses that make the fact after them RUP.
    fn add_clause(&mut self, lits: &[Lit], why: Why);
    /// Record that `a ≡ b`.
    fn merge(&mut self, a: Lit, b: Lit, why: Why);
    /// Whether the host wants the clauses that make the facts RUP one step
    /// at a time (a DRAT tracer does; the fold does not need them, and the
    /// closure then adds no clause at all).
    fn wants_proof_clauses(&self) -> bool {
        false
    }
    /// The closure refuted the formula (`a ≡ ¬a`).
    fn conflict(&mut self) {}
}

#[derive(Clone, Debug)]
struct Gate {
    tag: Tag,
    lhs: Lit,
    rhs: SmallVec<[Lit; 4]>,
    /// The keys this gate owns in the table: its own and, for an ITE, its
    /// complement's.
    keys: SmallVec<[Key; 2]>,
    dead: bool,
}

/// A right-hand side, as a table key over class representatives.
#[derive(Clone, PartialEq, Eq, Hash, Debug)]
enum Key {
    /// Sorted literal codes.
    And(Vec<u32>),
    /// Sorted positive variables: the signs are folded into the output.
    Xor(Vec<u32>),
    /// The lesser of the two presentations `(c, t, e)` and `(¬c, e, t)`.
    Ite([u32; 3]),
}

#[cfg(test)]
mod tests;

const UNKNOWN: u8 = 0;
const TRUE: u8 = 1;
const FALSE: u8 = 2;

pub(super) struct Closure {
    /// Signed-symmetric union-find over literal codes: a union of `a` and `b`
    /// unions `¬a` and `¬b`, so `rep(¬x) = ¬rep(x)`.
    parent: Vec<u32>,
    /// Member codes per root, so that a value reaching a class reaches every
    /// literal of it in the solver's clauses.
    members: Vec<Vec<u32>>,
    /// Per root code: the value of the representative literal.
    value: Vec<u8>,
    gates: Vec<Gate>,
    /// Literal code -> the gates containing it.
    index: Vec<Vec<u32>>,
    queued: Vec<bool>,
    queue: VecDeque<u32>,
    table: FxHashMap<Key, (u32, Lit)>,
    scratch: Vec<Lit>,
    pub(super) stats: Stats,
    conflict: bool,
}

impl Closure {
    pub(super) fn new(num_vars: usize) -> Self {
        let num_lits = 2 * (num_vars + 1);
        Self {
            parent: (0..num_lits as u32).collect(),
            members: (0..num_lits as u32).map(|c| vec![c]).collect(),
            value: vec![UNKNOWN; num_lits],
            gates: Vec::new(),
            index: vec![Vec::new(); num_lits],
            queued: Vec::new(),
            queue: VecDeque::new(),
            table: FxHashMap::default(),
            scratch: Vec::new(),
            stats: Stats::default(),
            conflict: false,
        }
    }

    pub(super) fn add_gate(&mut self, def: &GateDef) {
        debug_assert!(def.rhs.iter().all(|&r| r.var() != def.lhs.var()));
        // An AND or an XOR is defined over distinct variables; an ITE may
        // have `c ? t : t`, whose clauses still entail `lhs ↔ t`.
        debug_assert!(
            def.tag == Tag::Ite
                || (1..def.rhs.len()).all(|i| def.rhs[i + 1..]
                    .iter()
                    .all(|&r| r.var() != def.rhs[i].var())),
            "an AND or XOR gate is defined over distinct variables"
        );
        let gid = self.gates.len() as u32;
        self.gates.push(Gate {
            tag: def.tag,
            lhs: def.lhs,
            rhs: def.rhs.clone(),
            keys: SmallVec::new(),
            dead: false,
        });
        self.queued.push(false);
        for &l in core::iter::once(&def.lhs).chain(def.rhs.iter()) {
            self.index[l.code() as usize].push(gid);
        }
        self.stats.gates[match def.tag {
            Tag::And => 0,
            Tag::Xor => 1,
            Tag::Ite => 2,
        }] += 1;
        self.push(gid);
    }

    fn find(&mut self, mut x: u32) -> u32 {
        let mut root = x;
        while self.parent[root as usize] != root {
            root = self.parent[root as usize];
        }
        while self.parent[x as usize] != root {
            let next = self.parent[x as usize];
            self.parent[x as usize] = root;
            x = next;
        }
        root
    }

    /// The representative of `lit`'s class, of `lit`'s own polarity.
    fn rep(&mut self, lit: Lit) -> Lit {
        Lit::from_code(self.find(lit.code()))
    }

    fn class_value(&mut self, lit: Lit) -> LBool {
        let r = self.find(lit.code());
        match self.value[r as usize] {
            TRUE => LBool::True,
            FALSE => LBool::False,
            _ => LBool::Undef,
        }
    }

    fn set_class_value(&mut self, root: u32, v: u8) {
        self.value[root as usize] = v;
        self.value[(root ^ 1) as usize] = if v == TRUE { FALSE } else { TRUE };
    }

    /// Take the host's value for `lit` into its class.
    fn adopt(&mut self, host: &mut impl Host, lit: Lit) {
        let v = host.value(lit);
        if v != LBool::Undef {
            let root = self.find(lit.code());
            if self.value[root as usize] == UNKNOWN {
                self.set_class_value(root, if v == LBool::True { TRUE } else { FALSE });
            }
        }
    }

    fn push(&mut self, gid: u32) {
        if !self.queued[gid as usize] {
            self.queued[gid as usize] = true;
            self.queue.push_back(gid);
        }
    }

    /// Schedule every gate containing a literal of the class of `root` or
    /// of its mirror.
    fn schedule_around(&mut self, root: u32) {
        for r in [root, root ^ 1] {
            let gids: SmallVec<[u32; 8]> = self.index[r as usize].iter().copied().collect();
            for gid in gids {
                self.push(gid);
            }
        }
    }

    /// Remove the gate from the index under its stored literals.
    fn unindex(&mut self, gid: u32) {
        let (lhs, rhs) = {
            let g = &self.gates[gid as usize];
            (g.lhs, g.rhs.clone())
        };
        for &l in core::iter::once(&lhs).chain(rhs.iter()) {
            let slot = &mut self.index[l.code() as usize];
            if let Some(p) = slot.iter().position(|&x| x == gid) {
                slot.swap_remove(p);
            }
        }
    }

    fn reindex(&mut self, gid: u32) {
        let (lhs, rhs) = {
            let g = &self.gates[gid as usize];
            (g.lhs, g.rhs.clone())
        };
        for &l in core::iter::once(&lhs).chain(rhs.iter()) {
            self.index[l.code() as usize].push(gid);
        }
    }

    /// Store the rewritten gate: `lhs ↔ f(rhs)`, both class representatives.
    fn store(&mut self, gid: u32, lhs: Lit, rhs: SmallVec<[Lit; 4]>) {
        self.unindex(gid);
        let g = &mut self.gates[gid as usize];
        g.lhs = lhs;
        g.rhs = rhs;
        self.reindex(gid);
    }

    fn die(&mut self, gid: u32) {
        if !self.gates[gid as usize].dead {
            self.gates[gid as usize].dead = true;
            self.unindex(gid);
        }
    }

    /// The gate becomes `lhs ↔ f(rhs)` of another kind and is processed
    /// again.
    fn convert(&mut self, gid: u32, tag: Tag, lhs: Lit, rhs: SmallVec<[Lit; 4]>) {
        self.unindex(gid);
        let g = &mut self.gates[gid as usize];
        g.tag = tag;
        g.lhs = lhs;
        g.rhs = rhs;
        self.reindex(gid);
        self.stats.conversions += 1;
        self.push(gid);
    }

    /// Take the units the host derived since the last call into the classes
    /// and schedule the gates around them.
    fn sync(&mut self, host: &mut impl Host) {
        let mut lits = core::mem::take(&mut self.scratch);
        lits.clear();
        host.fresh_units(&mut lits);
        for l in lits.drain(..) {
            let root = self.find(l.code());
            if self.value[root as usize] == UNKNOWN {
                self.set_class_value(root, TRUE);
            }
            self.schedule_around(root);
        }
        self.scratch = lits;
    }

    /// `lit` is true: its class takes the value, every member reaches the
    /// solver, and propagation's consequences come back.
    fn assign(&mut self, host: &mut impl Host, lit: Lit, why: Why) {
        if self.conflict {
            return;
        }
        let root = self.find(lit.code());
        if self.value[root as usize] == TRUE {
            return;
        }
        if self.value[root as usize] == FALSE {
            self.refute(host);
            return;
        }
        self.stats.units += 1;
        self.stats.units_by[why as usize] += 1;
        self.set_class_value(root, TRUE);
        self.schedule_around(root);
        self.fix_class(host, root, why);
        self.sync(host);
    }

    /// Give every member of the class of `root` (true) and of its mirror
    /// (false) its value in the solver.
    fn fix_class(&mut self, host: &mut impl Host, root: u32, why: Why) {
        let mut todo: SmallVec<[Lit; 8]> = SmallVec::new();
        for &c in &self.members[root as usize] {
            todo.push(Lit::from_code(c));
        }
        for &c in &self.members[(root ^ 1) as usize] {
            todo.push(Lit::from_code(c).negate());
        }
        for l in todo {
            if host.value(l) == LBool::Undef && !host.assign(l, why) {
                self.conflict = true;
                return;
            }
        }
    }

    fn refute(&mut self, host: &mut impl Host) {
        self.conflict = true;
        host.conflict();
    }

    /// `x ≡ y`.
    pub(super) fn merge(&mut self, host: &mut impl Host, x: Lit, y: Lit, why: Why) {
        if self.conflict {
            return;
        }
        self.adopt(host, x);
        self.adopt(host, y);
        let mut rx = self.find(x.code());
        let mut ry = self.find(y.code());
        if rx == ry {
            return;
        }
        if rx == ry ^ 1 {
            self.refute(host);
            return;
        }
        let (vx, vy) = (self.value[rx as usize], self.value[ry as usize]);
        if vx != UNKNOWN && vy != UNKNOWN && vx != vy {
            self.refute(host);
            return;
        }
        self.schedule_around(rx);
        self.schedule_around(ry);
        self.stats.merges += 1;
        self.stats.merges_by[why as usize] += 1;
        host.merge(x, y, why);
        // The larger class keeps its root.
        if self.members[rx as usize].len() > self.members[ry as usize].len() {
            core::mem::swap(&mut rx, &mut ry);
        }
        let (vx, vy) = (self.value[rx as usize], self.value[ry as usize]);
        let moved = core::mem::take(&mut self.members[rx as usize]);
        self.members[ry as usize].extend(moved);
        let moved = core::mem::take(&mut self.members[(rx ^ 1) as usize]);
        self.members[(ry ^ 1) as usize].extend(moved);
        self.parent[rx as usize] = ry;
        self.parent[(rx ^ 1) as usize] = ry ^ 1;
        if vx != UNKNOWN {
            self.set_class_value(ry, vx);
        } else if vy != UNKNOWN {
            self.set_class_value(rx, vy);
        }
        if (vx != UNKNOWN && vy == UNKNOWN) || (vy != UNKNOWN && vx == UNKNOWN) {
            self.stats.units += 1;
            self.stats.units_by[Why::ViaMerge as usize] += 1;
            // The class took the other side's value: its members go the way
            // that value says, not the way the root's polarity says.
            let true_root = if self.value[ry as usize] == TRUE {
                ry
            } else {
                ry ^ 1
            };
            self.fix_class(host, true_root, Why::ViaMerge);
            self.sync(host);
        }
    }

    /// Run to a fixpoint.
    pub(super) fn run(&mut self, host: &mut impl Host) {
        self.sync(host);
        while let Some(gid) = self.queue.pop_front() {
            self.queued[gid as usize] = false;
            if self.conflict {
                break;
            }
            self.process(host, gid);
            self.stats.steps += 1;
        }
    }

    fn drop_keys(&mut self, gid: u32) {
        let keys = core::mem::take(&mut self.gates[gid as usize].keys);
        for k in &keys {
            if self.table.get(k).is_some_and(|&(owner, _)| owner == gid) {
                self.table.remove(k);
            }
        }
    }

    /// The other gate with this key, if any.
    fn congruent(&self, key: &Key) -> Option<Lit> {
        self.table.get(key).map(|&(_, other)| other)
    }

    /// Take the key, or merge with the gate that holds it.  Returns `true`
    /// when the gate is spent (merged, so dead).
    fn claim(&mut self, host: &mut impl Host, gid: u32, key: Key, lhs: Lit, why: Why) -> bool {
        match self.congruent(&key) {
            Some(other) => {
                self.merge(host, lhs, other, why);
                let spent = self.conflict || self.find(lhs.code()) == self.find(other.code());
                if spent {
                    self.die(gid);
                }
                spent
            }
            None => {
                self.table.insert(key.clone(), (gid, lhs));
                self.gates[gid as usize].keys.push(key);
                false
            }
        }
    }

    fn process(&mut self, host: &mut impl Host, gid: u32) {
        if self.gates[gid as usize].dead {
            return;
        }
        self.drop_keys(gid);
        let (tag, old_lhs, old_rhs) = {
            let g = &self.gates[gid as usize];
            (g.tag, g.lhs, g.rhs.clone())
        };
        let lhs = self.rep(old_lhs);
        let rhs: SmallVec<[Lit; 4]> = old_rhs.iter().map(|&r| self.rep(r)).collect();
        match tag {
            Tag::And => self.process_and(host, gid, lhs, rhs),
            Tag::Xor => self.process_xor(host, gid, lhs, rhs),
            Tag::Ite => self.process_ite(host, gid, lhs, rhs),
        }
    }

    fn process_and(&mut self, host: &mut impl Host, gid: u32, lhs: Lit, rhs: SmallVec<[Lit; 4]>) {
        let mut keep: SmallVec<[Lit; 4]> = SmallVec::new();
        for r in rhs {
            match self.class_value(r) {
                LBool::True => {}
                LBool::False => {
                    self.die(gid);
                    self.assign(host, lhs.negate(), Why::AndUnit);
                    return;
                }
                LBool::Undef => keep.push(r),
            }
        }
        keep.sort_by_key(|l| l.code());
        keep.dedup();
        if keep.contains(&lhs.negate()) {
            self.die(gid);
            self.assign(host, lhs.negate(), Why::AndUnit);
            return;
        }
        if keep.contains(&lhs) {
            // `lhs ↔ lhs ∧ rest`: only `lhs → r` survives, and the gate's
            // own binaries already say it once the class is folded (or, under
            // a tracer, through the merge lemmas).  Nothing to add.
            self.die(gid);
            return;
        }
        if keep.is_empty() {
            self.die(gid);
            self.assign(host, lhs, Why::AndUnit);
            return;
        }
        if keep.len() == 1 {
            self.die(gid);
            self.merge(host, lhs, keep[0], Why::UnaryAnd);
            return;
        }
        let key = Key::And(keep.iter().map(|l| l.code()).collect());
        if self.claim(host, gid, key, lhs, Why::AndCongruence) {
            if !self.gates[gid as usize].dead {
                self.die(gid);
            }
            return;
        }
        self.store(gid, lhs, keep);
    }

    fn process_xor(
        &mut self,
        host: &mut impl Host,
        gid: u32,
        mut lhs: Lit,
        rhs: SmallVec<[Lit; 4]>,
    ) {
        let proof = host.wants_proof_clauses();
        // Under a tracer only two-input parities yield facts: their lifted
        // clauses (below) make each one RUP.  A wider one is dropped.
        let provable = !proof || rhs.len() == 2;
        let (lhs0, pre) = (lhs, rhs.clone());
        // A true input flips the output (`x ⊕ 1 = ¬x`); a false one drops.
        let mut keep: SmallVec<[Lit; 4]> = SmallVec::new();
        for r in rhs {
            match self.class_value(r) {
                LBool::True => lhs = lhs.negate(),
                LBool::False => {}
                LBool::Undef => keep.push(r),
            }
        }
        // `a ⊕ a = 0`: a literal an even number of times cancels.
        keep.sort_by_key(|l| l.code());
        let mut odd: SmallVec<[Lit; 4]> = SmallVec::new();
        let mut i = 0;
        while i < keep.len() {
            let mut j = i + 1;
            while j < keep.len() && keep[j] == keep[i] {
                j += 1;
            }
            if (j - i) % 2 == 1 {
                odd.push(keep[i]);
            }
            i = j;
        }
        keep = odd;
        // `a ⊕ ¬a = 1`: a literal and its negation flip the output.
        let mut i = 0;
        while i < keep.len() {
            if let Some(j) = keep[i + 1..].iter().position(|&l| l == keep[i].negate()) {
                keep.remove(i + 1 + j);
                keep.remove(i);
                lhs = lhs.negate();
            } else {
                i += 1;
            }
        }
        // Fold the signs of the inputs into the output.
        let mut out: SmallVec<[Lit; 4]> = SmallVec::new();
        for r in keep {
            if r.is_pos() {
                out.push(r);
            } else {
                lhs = lhs.negate();
                out.push(r.negate());
            }
        }
        out.sort_by_key(|l| l.code());
        if !provable {
            self.die(gid);
            return;
        }
        // The output among the inputs: `lhs ⊕ lhs ⊕ rest = 0`, a parity
        // over the rest alone.  Under a tracer, the gate's clauses lifted to
        // its current literals are what makes the fact RUP.
        let among = [false, true].into_iter().find_map(|negated| {
            let p = if negated {
                out.iter().position(|&l| l == lhs.negate())
            } else {
                out.iter().position(|&l| l == lhs)
            };
            p.map(|p| (negated, p))
        });
        if let Some((negated, p)) = among {
            if proof {
                self.xor_lifted_clauses(host, lhs0, &pre);
            }
            out.remove(p);
            self.die(gid);
            match out.as_slice() {
                // `rest = 0` holds, or `rest = 1` is false.
                [] => {
                    if negated {
                        self.refute(host);
                    }
                }
                // `r = 0`, or `r = 1`.
                [r] => self.assign(host, if negated { *r } else { r.negate() }, Why::XorUnit),
                // The same parity with another output: it goes round again
                // (never under a tracer, where only two inputs come this far).
                [r, rest @ ..] => {
                    let first = if negated { r.negate() } else { *r };
                    self.convert(gid, Tag::Xor, first, rest.iter().copied().collect());
                }
            }
            return;
        }
        match out.as_slice() {
            // No input: `lhs` is a constant.
            [] => {
                self.die(gid);
                if proof {
                    self.xor_lifted_clauses(host, lhs0, &pre);
                }
                self.assign(host, lhs.negate(), Why::XorUnit);
            }
            // One input: the output is that input, or its negation.
            [r] => {
                self.die(gid);
                if proof {
                    self.xor_lifted_clauses(host, lhs0, &pre);
                }
                self.merge(host, lhs, *r, Why::UnaryXor);
            }
            // Two inputs or more: the gate is a parity over them, and takes
            // its place in the table (under a tracer only two-input
            // parities come this far).
            _ => {
                let key = Key::Xor(out.iter().map(|l| l.code()).collect());
                match self.congruent(&key) {
                    Some(other) => {
                        if proof {
                            // The clauses that make the merge RUP one step
                            // at a time.
                            self.xor_proof_clauses(host, lhs, other, &out);
                        }
                        self.die(gid);
                        self.merge(host, lhs, other, Why::XorCongruence);
                    }
                    None => {
                        self.table.insert(key.clone(), (gid, lhs));
                        self.gates[gid as usize].keys.push(key);
                        self.store(gid, lhs, out);
                    }
                }
            }
        }
    }

    /// The gate's four clauses over its current literals, `lhs0 ⊕ p0 ⊕ p1 = 0`.
    /// Each is one propagation away from a clause of the parity class through
    /// the merge lemmas, so each is RUP; the host simplifies fixed literals.
    fn xor_lifted_clauses(&mut self, host: &mut impl Host, lhs0: Lit, pre: &[Lit]) {
        let (a, b) = (pre[0], pre[1]);
        let n = lhs0.negate();
        for lits in [
            [n, a, b],
            [n, a.negate(), b.negate()],
            [lhs0, a.negate(), b],
            [lhs0, a, b.negate()],
        ] {
            host.add_clause(&lits, Why::XorCongruence);
        }
        self.stats.clauses += 4;
    }

    /// The clauses that make `lhs ≡ other` – two outputs of `c ⊕ d` – RUP
    /// one step at a time.  `lhs`'s own clauses name its original inputs,
    /// which the merge lemmas tie to `c` and `d`; so do `other`'s.
    ///
    /// * the lifted definition of `lhs`: `(¬lhs ∨ c ∨ d)`, `(¬lhs ∨ ¬c ∨ ¬d)`,
    ///   `(lhs ∨ ¬c ∨ d)`, `(lhs ∨ c ∨ ¬d)` – each one propagation away
    ///   from `lhs`'s clauses through the input lemmas;
    /// * `(¬lhs ∨ other ∨ d)`: under `lhs ¬other ¬d` the first lifted clause
    ///   forces `c`, the second is falsified; and `(¬lhs ∨ other ∨ ¬d)`
    ///   symmetrically;
    /// * `(lhs ∨ ¬other ∨ d)` and `(lhs ∨ ¬other ∨ ¬d)`: the same through
    ///   `other`'s clauses;
    /// * then `(¬lhs ∨ other)` and `(lhs ∨ ¬other)` are RUP on those four.
    fn xor_proof_clauses(&mut self, host: &mut impl Host, lhs: Lit, other: Lit, rhs: &[Lit]) {
        let (c, d) = (rhs[0], rhs[1]);
        let nl = lhs.negate();
        for lits in [
            [nl, c, d],
            [nl, c.negate(), d.negate()],
            [lhs, c.negate(), d],
            [lhs, c, d.negate()],
        ] {
            host.add_clause(&lits, Why::XorCongruence);
        }
        self.xor_link(host, lhs, other, d);
        self.xor_link(host, other, lhs, d);
        self.stats.clauses += 8;
    }

    /// `(¬a ∨ b ∨ ±d)` pairs that make `(¬a ∨ b)` RUP: under `a ¬b ¬d` the
    /// lifted `(¬a ∨ c ∨ d)` forces `c` and `(¬a ∨ ¬c ∨ ¬d)` is falsified.
    fn xor_link(&mut self, host: &mut impl Host, a: Lit, b: Lit, d: Lit) {
        let na = a.negate();
        for lits in [[na, b, d], [na, b, d.negate()]] {
            host.add_clause(&lits, Why::XorCongruence);
        }
    }

    /// An ITE that is an AND in disguise becomes one.  Under a tracer the
    /// AND's own clauses are logged first, on the current representatives:
    /// each is RUP on the ITE clauses and the merge lemmas (a fixed or
    /// merged literal drops or propagates one step), and with them every
    /// later AND fact about this gate is RUP too.
    fn become_and(&mut self, host: &mut impl Host, gid: u32, lhs: Lit, rhs: SmallVec<[Lit; 4]>) {
        if host.wants_proof_clauses() {
            let [x, y] = [rhs[0], rhs[1]];
            for lits in [
                &[lhs, x.negate(), y.negate()][..],
                &[lhs.negate(), x],
                &[lhs.negate(), y],
            ] {
                host.add_clause(lits, Why::IteCongruence);
            }
            self.stats.clauses += 3;
        }
        self.convert(gid, Tag::And, lhs, rhs);
    }

    /// The clauses that make `o1 ≡ o2` – two outputs of `c ? t : e` – RUP
    /// one step at a time.  An ITE's output propagates nothing, so each
    /// binary of the merge rests on two ternaries: under `o1 ¬o2 ¬c`, the
    /// first gate gives `e`, the second `¬e`; under `o1 ¬o2 c`, `t` and `¬t`;
    /// and symmetrically for `o1 ¬o2`.  Both gates' clauses are instances
    /// of these through the merge lemmas (a complement's clauses are the
    /// gate's own four).
    fn ite_proof_clauses(&mut self, host: &mut impl Host, o1: Lit, o2: Lit, pos: [u32; 3]) {
        let c = Lit::from_code(pos[0]);
        for lits in [
            &[o1.negate(), o2, c][..],
            &[o1.negate(), o2, c.negate()],
            &[o1, o2.negate(), c],
            &[o1, o2.negate(), c.negate()],
        ] {
            host.add_clause(lits, Why::IteCongruence);
        }
        self.stats.clauses += 4;
    }

    fn process_ite(&mut self, host: &mut impl Host, gid: u32, lhs: Lit, rhs: SmallVec<[Lit; 4]>) {
        let [c, t, e] = [rhs[0], rhs[1], rhs[2]];
        let (vc, vt, ve) = (
            self.class_value(c),
            self.class_value(t),
            self.class_value(e),
        );
        if vc != LBool::Undef {
            self.die(gid);
            self.merge(
                host,
                lhs,
                if vc == LBool::True { t } else { e },
                Why::IteCond,
            );
            return;
        }
        if vt != LBool::Undef && ve != LBool::Undef {
            self.die(gid);
            if vt == ve {
                self.assign(
                    host,
                    if vt == LBool::True { lhs } else { lhs.negate() },
                    Why::IteBoth,
                );
            } else {
                self.merge(
                    host,
                    lhs,
                    if vt == LBool::True { c } else { c.negate() },
                    Why::IteOpposite,
                );
            }
            return;
        }
        // One branch fixed: `c ? 0 : e` is `¬c ∧ e`, `c ? 1 : e` is `c ∨ e`.
        if vt == LBool::False {
            self.become_and(host, gid, lhs, smallvec![c.negate(), e]);
            return;
        }
        if ve == LBool::False {
            self.become_and(host, gid, lhs, smallvec![c, t]);
            return;
        }
        if vt == LBool::True {
            self.become_and(host, gid, lhs.negate(), smallvec![c.negate(), e.negate()]);
            return;
        }
        if ve == LBool::True {
            self.become_and(host, gid, lhs.negate(), smallvec![c, t.negate()]);
            return;
        }
        if t == e {
            self.die(gid);
            self.merge(host, lhs, t, Why::IteBranches);
            return;
        }
        if t == e.negate() {
            // `c ? t : ¬t` is `¬(c ⊕ t)`.
            self.convert(gid, Tag::Xor, lhs.negate(), smallvec![c, t]);
            return;
        }
        // The condition equal to a branch: evaluate `c ? t : e` on both
        // values of `c`.
        if c == t {
            self.become_and(host, gid, lhs.negate(), smallvec![c.negate(), e.negate()]); // c ∨ e
            return;
        }
        if c == t.negate() {
            self.become_and(host, gid, lhs, smallvec![c.negate(), e]); // ¬c ∧ e
            return;
        }
        if c == e {
            self.become_and(host, gid, lhs, smallvec![c, t]); // c ∧ t
            return;
        }
        if c == e.negate() {
            self.become_and(host, gid, lhs.negate(), smallvec![c, t.negate()]); // ¬c ∨ t
            return;
        }
        // The output equal to one of the three.  What the gate still says
        // (`c → t` and `¬c → ¬e` for `lhs ≡ c`, `¬c → t` and `c → e` for
        // `lhs ≡ ¬c`, a conditional equivalence for `lhs ≡ t` or `lhs ≡ e`)
        // is already among its clauses once the class is folded, so nothing
        // is added.
        if lhs == c || lhs == c.negate() || lhs == t || lhs == e {
            self.die(gid);
            return;
        }
        // `¬t = c ? t : e` forces `¬c`, and `¬e = c ? t : e` forces `c`.  Under
        // the wrong value of `c` the gate's clauses leave `l` and `¬l` both
        // open, so under a tracer the unit rests on a binary first: under
        // `c ∧ l` (or `¬c ∧ ¬l`) two clauses give `t` and `¬t` (`e` and `¬e`).
        if lhs == t.negate() {
            self.die(gid);
            if host.wants_proof_clauses() {
                host.add_clause(&[c.negate(), lhs.negate()], Why::IteNegThen);
                self.stats.clauses += 1;
            }
            self.assign(host, c.negate(), Why::IteNegThen);
            return;
        }
        if lhs == e.negate() {
            self.die(gid);
            if host.wants_proof_clauses() {
                host.add_clause(&[c, lhs], Why::IteNegElse);
                self.stats.clauses += 1;
            }
            self.assign(host, c, Why::IteNegElse);
            return;
        }
        // Two presentations of one function, `(c, t, e)` and `(¬c, e, t)`;
        // the complement's are `(c, ¬t, ¬e)` and `(¬c, ¬e, ¬t)`.
        let pos = if (c.code(), t.code(), e.code()) <= (c.negate().code(), e.code(), t.code()) {
            [c.code(), t.code(), e.code()]
        } else {
            [c.negate().code(), e.code(), t.code()]
        };
        let neg = if (c.code(), t.negate().code(), e.negate().code())
            <= (c.negate().code(), e.negate().code(), t.negate().code())
        {
            [c.code(), t.negate().code(), e.negate().code()]
        } else {
            [c.negate().code(), e.negate().code(), t.negate().code()]
        };
        let (kpos, kneg) = (Key::Ite(pos), Key::Ite(neg));
        // The table holds the complement's output under the complement's key.
        let hit = match (self.congruent(&kpos), self.congruent(&kneg)) {
            (Some(other), _) => Some((kpos.clone(), other)),
            (None, Some(other)) => Some((kneg.clone(), other)),
            (None, None) => None,
        };
        if let Some((key, other)) = hit {
            if host.wants_proof_clauses() {
                self.ite_proof_clauses(host, lhs, other, pos);
            }
            if self.claim(host, gid, key, lhs, Why::IteCongruence) {
                if !self.gates[gid as usize].dead {
                    self.die(gid);
                }
            } else {
                self.store(
                    gid,
                    lhs,
                    SmallVec::from_iter(pos.iter().map(|&k| Lit::from_code(k))),
                );
            }
            return;
        }
        self.table.insert(kpos.clone(), (gid, lhs));
        self.table.insert(kneg.clone(), (gid, lhs.negate()));
        self.gates[gid as usize].keys.push(kpos);
        self.gates[gid as usize].keys.push(kneg);
        self.store(
            gid,
            lhs,
            SmallVec::from_iter(pos.iter().map(|&k| Lit::from_code(k))),
        );
    }
}
