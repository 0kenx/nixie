//! The `=`/`extract`/`concat` fragment, decided as pure equality logic
//! (issue #176).
//!
//! `QF_BV/bruttomesso/core` (672 files, all `unsat`) says nothing about the
//! bits.  Its assertions are Boolean combinations of equalities between
//! slices of wide variables.  To a bit-blaster each equality is one XNOR per
//! bit and an AND, and CDCL then has to learn, bit by bit, what equality
//! logic gives for free: 167 s over every eighth file, against z3's 34 s.
//! z3's QF_BV strategy probes for the fragment (`is-qfbv-eq`) and sends it
//! through `bv1-blast` to its SMT core, where the slices are constants and
//! congruence closure carries transitivity.
//!
//! Here the goal is read as pure equality logic, with no circuit built:
//!
//! - every variable is cut at the boundaries its extracts name anywhere in
//!   the goal, and then again wherever an equality puts two of its pieces
//!   against pieces cut otherwise, until both sides of every equality are
//!   cut alike (the finest common refinement; Cyrluk, Möller and Rueß);
//! - every term of the fragment is a sequence of those pieces, or of
//!   numerals: an extract takes a sub-range of its argument's pieces, a
//!   concatenation appends, a numeral splits where the other side is cut;
//! - an equality of two terms is the conjunction of the equalities of
//!   corresponding pieces;
//! - each piece is a free constant, being a run of bits no other piece
//!   shares; each numeral value is a constant distinct from every other.
//!
//! Over these the Boolean skeleton is Tseitin-encoded and the chordal-Sparse
//! transitivity clauses of [`super::equality_graph`] are added, so plain SAT
//! decides the goal – in a SAT instance of its own, since the main core
//! already holds the circuits the general path uses.  An `unsat` is the
//! goal's: every model of the goal is a model of this reading.  A `sat`
//! settles nothing here (a model would have to give the classes values a
//! piece wide), and the goal is decided as before.
//!
//! On the family the equality graphs are forests: the clauses are the
//! skeleton alone, and the search is a handful of conflicts.

use crate::SolverResult;
use crate::prelude::*;
use crate::solver::Solver;
use nixie_core::ast::{TermId, TermKind, TermManager};
use nixie_sat::{Lit, Solver as Sat, SolverResult as SatResult};
use num_bigint::BigInt;
use num_traits::One;

use super::equality_graph::sparse_transitivity;

/// Pieces past which the goal is left to the general path.
const MAX_PIECES: usize = 2_000_000;
/// Vertices of the 2-core past which min-fill elimination is skipped and
/// only the triangles the graph already has are added (a 31,000-vertex core
/// takes the elimination under 100 ms).
const MAX_CORE: usize = 65_536;
/// Numeral values of one width past which their pairwise distinctness is
/// too many clauses.
const MAX_NUMERALS: usize = 256;
/// Skeleton nesting the encoder recurses to.
const MAX_DEPTH: u32 = 512;
/// Rounds of cut refinement; a goal still cut differently is left alone.
const MAX_REFINE_ROUNDS: usize = 64;

/// A run of bits of one variable, or a numeral.
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
enum Piece {
    /// `(variable, high, low)`.
    Slice(TermId, u32, u32),
    /// `(value, width)`.
    Num(BigInt, u32),
}

impl Piece {
    fn width(&self) -> u32 {
        match self {
            Self::Slice(_, hi, lo) => hi - lo + 1,
            Self::Num(_, w) => *w,
        }
    }
}

/// Reads the goal's terms as pieces.
struct Reader<'a> {
    manager: &'a TermManager,
    /// The cut positions of each variable: the `lo` and `high + 1` of its
    /// extracts, with `0` and the width, and what refinement adds.
    cuts: FxHashMap<TermId, Vec<u32>>,
    /// The two sides of every equality in the goal.
    atoms: Vec<(TermId, TermId)>,
    /// What each term stands for; `None` outside the fragment.
    memo: FxHashMap<TermId, Option<Vec<Piece>>>,
}

impl<'a> Reader<'a> {
    fn new(manager: &'a TermManager) -> Self {
        Self {
            manager,
            cuts: FxHashMap::default(),
            atoms: Vec::new(),
            memo: FxHashMap::default(),
        }
    }

    fn width(&self, term: TermId) -> Option<u32> {
        let sort = self.manager.get(term)?.sort;
        self.manager.sorts.get(sort)?.bitvec_width()
    }

    /// Record every extract's boundaries, walking each assertion's DAG once.
    fn collect_cuts(&mut self, root: TermId) {
        let mut seen = FxHashSet::default();
        let mut stack = vec![root];
        while let Some(t) = stack.pop() {
            if !seen.insert(t) {
                continue;
            }
            let Some(kind) = self.manager.get(t).map(|d| d.kind.clone()) else {
                continue;
            };
            match &kind {
                TermKind::BvExtract { high, low, arg }
                    if self
                        .manager
                        .get(*arg)
                        .is_some_and(|d| matches!(d.kind, TermKind::Var(_))) =>
                {
                    let cuts = self.cuts.entry(*arg).or_default();
                    cuts.push(*low);
                    cuts.push(high + 1);
                }
                TermKind::Eq(a, b) => self.atoms.push((*a, *b)),
                _ => {}
            }
            stack.extend(nixie_core::ast::traversal::get_children(&kind));
        }
    }

    /// Sort and dedup the cuts, with `0` and the width at each end.
    fn finish_cuts(&mut self) {
        let widths: FxHashMap<TermId, u32> = self
            .cuts
            .keys()
            .filter_map(|v| self.width(*v).map(|w| (*v, w)))
            .collect();
        for (var, cuts) in &mut self.cuts {
            let Some(width) = widths.get(var) else {
                continue;
            };
            cuts.push(0);
            cuts.push(*width);
            cuts.sort_unstable();
            cuts.dedup();
        }
    }

    /// Cut every variable further, wherever an equality puts two of its
    /// pieces against pieces cut otherwise, until both sides of every
    /// equality are cut alike.  `false` when that did not settle.
    fn refine_cuts(&mut self) -> bool {
        for _ in 0..MAX_REFINE_ROUNDS {
            self.memo.clear();
            let mut changed = false;
            let atoms = core::mem::take(&mut self.atoms);
            for &(a, b) in &atoms {
                let (Some(pa), Some(pb)) = (self.pieces(a), self.pieces(b)) else {
                    continue;
                };
                let (ra, rb) = (relative_cuts(&pa), relative_cuts(&pb));
                if ra == rb {
                    continue;
                }
                changed |= self.add_cuts(&pa, &rb);
                changed |= self.add_cuts(&pb, &ra);
            }
            self.atoms = atoms;
            self.finish_cuts();
            if !changed {
                return true;
            }
        }
        false
    }

    /// Add to each variable in `pieces` the cuts that `other` has and the
    /// pieces do not; whether any was added.  A numeral takes no cut: it is
    /// split where it is used.
    fn add_cuts(&mut self, pieces: &[Piece], other: &BTreeSet<u32>) -> bool {
        let own = relative_cuts(pieces);
        let total: u32 = pieces.iter().map(Piece::width).sum();
        let mut top = total - 1;
        let mut changed = false;
        for piece in pieces {
            let piece_hi = top;
            let piece_lo = piece_hi + 1 - piece.width();
            top = piece_lo.saturating_sub(1);
            let Piece::Slice(var, _, abs_lo) = piece else {
                continue;
            };
            for &c in other {
                // A cut inside this piece, at the same offset in the
                // variable's own bits.
                if piece_lo < c && c <= piece_hi && !own.contains(&c) {
                    self.cuts
                        .entry(*var)
                        .or_default()
                        .push(abs_lo + (c - piece_lo));
                    changed = true;
                }
            }
        }
        changed
    }

    /// What `root` stands for, computing it for every term below it.
    fn pieces(&mut self, root: TermId) -> Option<Vec<Piece>> {
        enum Step {
            Enter(TermId),
            Exit(TermId),
        }
        let mut stack = vec![Step::Enter(root)];
        while let Some(step) = stack.pop() {
            match step {
                Step::Enter(t) => {
                    if self.memo.contains_key(&t) {
                        continue;
                    }
                    let Some(kind) = self.manager.get(t).map(|d| d.kind.clone()) else {
                        let _ = self.memo.insert(t, None);
                        continue;
                    };
                    match &kind {
                        TermKind::BitVecConst { .. } | TermKind::Var(_) => {
                            let leaf = self.leaf(t, &kind);
                            let _ = self.memo.insert(t, leaf);
                        }
                        TermKind::BvConcat(..) | TermKind::BvExtract { .. } => {
                            stack.push(Step::Exit(t));
                            for child in nixie_core::ast::traversal::get_children(&kind) {
                                if !self.memo.contains_key(&child) {
                                    stack.push(Step::Enter(child));
                                }
                            }
                        }
                        // Anything else stands for no pieces, but the walk
                        // goes on below it: the Boolean skeleton's leaves
                        // are the terms to read.
                        _ => {
                            let _ = self.memo.insert(t, None);
                            for child in nixie_core::ast::traversal::get_children(&kind) {
                                if !self.memo.contains_key(&child) {
                                    stack.push(Step::Enter(child));
                                }
                            }
                        }
                    }
                }
                Step::Exit(t) => {
                    let value = self.node(t);
                    self.memo.insert(t, value);
                }
            }
        }
        self.memo.get(&root).cloned().flatten()
    }

    /// The pieces computed for `term`, by a [`Self::pieces`] that reached it.
    fn pieces_of(&self, term: &TermId) -> Option<Vec<Piece>> {
        self.memo.get(term).cloned().flatten()
    }

    /// A numeral, or a variable cut at its boundaries.
    fn leaf(&self, term: TermId, kind: &TermKind) -> Option<Vec<Piece>> {
        match kind {
            TermKind::BitVecConst { value, width } => Some(vec![Piece::Num(value.clone(), *width)]),
            TermKind::Var(_) => {
                let width = self.width(term)?;
                let cuts = self
                    .cuts
                    .get(&term)
                    .cloned()
                    .unwrap_or_else(|| vec![0, width]);
                // From the top bit down, as every reader of a term's pieces
                // counts them.
                Some(
                    cuts.windows(2)
                        .rev()
                        .map(|w| Piece::Slice(term, w[1] - 1, w[0]))
                        .collect(),
                )
            }
            _ => None,
        }
    }

    /// A concatenation appends; an extract takes a sub-range of its
    /// argument's pieces, counted from the argument's top bit down.
    fn node(&self, term: TermId) -> Option<Vec<Piece>> {
        let kind = self.manager.get(term)?.kind.clone();
        let of = |t: &TermId| self.memo.get(t).cloned().flatten();
        match &kind {
            TermKind::BvConcat(a, b) => {
                let (mut out, more) = (of(a)?, of(b)?);
                out.extend(more);
                Some(out)
            }
            TermKind::BvExtract { high, low, arg } => {
                let pieces = of(arg)?;
                let mut top = self.width(*arg)? - 1;
                let mut out = Vec::new();
                for piece in pieces {
                    let piece_hi = top;
                    let piece_lo = piece_hi + 1 - piece.width();
                    top = piece_lo.saturating_sub(1);
                    let (hi, lo) = ((*high).min(piece_hi), (*low).max(piece_lo));
                    if hi < lo {
                        continue;
                    }
                    out.push(match &piece {
                        Piece::Slice(var, _, _) => Piece::Slice(*var, hi, lo),
                        Piece::Num(v, _) => {
                            let w = hi - lo + 1;
                            let mask = (BigInt::one() << w as usize) - BigInt::one();
                            Piece::Num((v >> (lo - piece_lo) as usize) & mask, w)
                        }
                    });
                }
                (!out.is_empty()).then_some(out)
            }
            _ => None,
        }
    }
}

/// Whether `root` and every term below it lie in the fragment – numerals,
/// bit-vector variables, extracts, concatenations, equalities of those, and
/// the Boolean connectives – memoized on `memo`, positively and negatively.
///
/// The one walk a goal outside the fragment costs the route.  Before it, a
/// goal with one foreign operator deep in it paid for the cut refinement,
/// the reading of every term's pieces and the start of the encoding: 2.4 %
/// of a Sydr predicate's instructions, 7 % of an MCMPC cell's, to decline
/// in the end.
fn in_fragment(root: TermId, manager: &TermManager, memo: &mut FxHashMap<TermId, bool>) -> bool {
    if let Some(known) = memo.get(&root) {
        return *known;
    }
    let width_of = |t: &TermId| {
        manager
            .get(*t)
            .and_then(|d| manager.sorts.get(d.sort))
            .and_then(|s| s.bitvec_width())
    };
    enum Step {
        Enter(TermId),
        Exit(TermId),
    }
    let mut stack = vec![Step::Enter(root)];
    while let Some(step) = stack.pop() {
        match step {
            Step::Enter(t) => {
                if memo.contains_key(&t) {
                    continue;
                }
                let Some(node) = manager.get(t) else {
                    let _ = memo.insert(t, false);
                    continue;
                };
                let children = nixie_core::ast::traversal::get_children(&node.kind);
                // The leaves and the equality of them; the connectives.
                // A Boolean variable is not an atom of the fragment.
                let kind_ok = match &node.kind {
                    TermKind::BitVecConst { .. }
                    | TermKind::BvConcat(..)
                    | TermKind::BvExtract { .. } => true,
                    TermKind::Var(_) => width_of(&t).is_some(),
                    TermKind::Eq(..) => children.iter().all(|c| width_of(c).is_some()),
                    TermKind::True
                    | TermKind::False
                    | TermKind::Not(_)
                    | TermKind::And(_)
                    | TermKind::Or(_)
                    | TermKind::Implies(..)
                    | TermKind::Xor(..)
                    | TermKind::Ite(..) => true,
                    _ => false,
                };
                if !kind_ok {
                    let _ = memo.insert(t, false);
                    continue;
                }
                stack.push(Step::Exit(t));
                for child in children.iter().rev() {
                    if !memo.contains_key(child) {
                        stack.push(Step::Enter(*child));
                    }
                }
            }
            Step::Exit(t) => {
                let inside = nixie_core::ast::traversal::get_children(
                    &manager.get(t).expect("interned").kind,
                )
                .iter()
                .all(|c| memo.get(c) == Some(&true));
                memo.insert(t, inside);
            }
        }
    }
    memo.get(&root) == Some(&true)
}

/// Where a term's pieces begin and end, counted from its low end.
fn relative_cuts(pieces: &[Piece]) -> BTreeSet<u32> {
    let mut top: u32 = pieces.iter().map(Piece::width).sum();
    let mut cuts = BTreeSet::from([0]);
    for piece in pieces {
        top -= piece.width();
        cuts.insert(top);
    }
    cuts
}

/// The pieces cut at `cuts`, a superset of their own.
fn split_at(pieces: Vec<Piece>, cuts: &BTreeSet<u32>) -> Vec<Piece> {
    let mut top: u32 = pieces.iter().map(Piece::width).sum();
    let mut out = Vec::with_capacity(pieces.len());
    for piece in pieces {
        let piece_hi = top - 1;
        top -= piece.width();
        let piece_lo = top;
        let inner: Vec<u32> = cuts
            .range(piece_lo..=piece_hi + 1)
            .filter(|&c| *c > piece_lo && *c <= piece_hi)
            .copied()
            .collect();
        let bounds: Vec<u32> = core::iter::once(piece_lo)
            .chain(inner)
            .chain([piece_hi + 1])
            .collect();
        // Top-down, as the pieces are listed.
        for w in bounds.windows(2).rev() {
            let (lo, hi) = (w[0], w[1] - 1);
            out.push(match &piece {
                // Back into the variable's own bits.
                Piece::Slice(var, _, abs_lo) => {
                    Piece::Slice(*var, abs_lo + (hi - piece_lo), abs_lo + (lo - piece_lo))
                }
                Piece::Num(v, _) => {
                    let width = hi - lo + 1;
                    let mask = (BigInt::one() << width as usize) - BigInt::one();
                    Piece::Num((v >> (lo - piece_lo) as usize) & mask, width)
                }
            });
        }
    }
    out
}

/// The SAT instance that decides the reading.
struct Enc<'a> {
    reader: &'a Reader<'a>,
    sat: Sat,
    yes: Lit,
    no: Lit,
    /// The literal of each skeleton term encoded so far.
    lit: FxHashMap<TermId, Option<Lit>>,
    /// The pieces that are graph vertices, in first-seen order.
    nodes: Vec<Piece>,
    index: FxHashMap<Piece, usize>,
    /// The literal of the equality between two vertices; fixed for two
    /// numerals.
    edge: FxHashMap<(usize, usize), Lit>,
    /// The vertices of each numeral value, by width.
    numerals: FxHashMap<u32, Vec<usize>>,
    /// Whether the goal held an equality of the fragment at all.
    has_eq: bool,
}

impl<'a> Enc<'a> {
    fn new(reader: &'a Reader<'a>) -> Self {
        let mut sat = Sat::new();
        let yes = Lit::pos(sat.new_var());
        sat.add_clause([yes]);
        Self {
            reader,
            sat,
            yes,
            no: !yes,
            lit: FxHashMap::default(),
            nodes: Vec::new(),
            index: FxHashMap::default(),
            edge: FxHashMap::default(),
            numerals: FxHashMap::default(),
            has_eq: false,
        }
    }

    /// The literal of a Boolean term: constants, the connectives, and the
    /// equalities of the fragment.  `None` for anything else.
    fn lit(&mut self, term: TermId, depth: u32) -> Option<Lit> {
        nixie_core::stack_guard!(None);
        if let Some(l) = self.lit.get(&term) {
            return *l;
        }
        if depth >= MAX_DEPTH {
            return None;
        }
        let kind = self.reader.manager.get(term)?.kind.clone();
        let d = depth + 1;
        let l = match &kind {
            TermKind::True => Some(self.yes),
            TermKind::False => Some(self.no),
            TermKind::Not(a) => self.lit(*a, d).map(|l| !l),
            TermKind::And(args) => {
                let lits: Vec<Lit> = args
                    .iter()
                    .map(|a| self.lit(*a, d))
                    .collect::<Option<_>>()?;
                self.junction(&lits, true)
            }
            TermKind::Or(args) => {
                let lits: Vec<Lit> = args
                    .iter()
                    .map(|a| self.lit(*a, d))
                    .collect::<Option<_>>()?;
                self.junction(&lits, false)
            }
            // `(=> a b)` is `(or (not a) b)`.
            TermKind::Implies(a, b) => {
                let (x, y) = (self.lit(*a, d)?, self.lit(*b, d)?);
                self.junction(&[!x, y], false)
            }
            TermKind::Xor(a, b) => {
                let (x, y) = (self.lit(*a, d)?, self.lit(*b, d)?);
                let v = Lit::pos(self.sat.new_var());
                for clause in [[!v, x, y], [!v, !x, !y], [v, !x, y], [v, x, !y]] {
                    self.sat.add_clause(clause);
                }
                Some(v)
            }
            // `(ite c a b)` is `(or (and c a) (and (not c) b))`.
            TermKind::Ite(c, a, b) => {
                let (lc, x, y) = (self.lit(*c, d)?, self.lit(*a, d)?, self.lit(*b, d)?);
                let p = self.junction(&[lc, x], true)?;
                let q = self.junction(&[!lc, y], true)?;
                self.junction(&[p, q], false)
            }
            TermKind::Eq(a, b) => self.equality(a, b),
            _ => None,
        };
        self.lit.insert(term, l);
        l
    }

    /// A fresh variable for a conjunction or a disjunction of literals,
    /// with the constants folded.
    fn junction(&mut self, lits: &[Lit], is_and: bool) -> Option<Lit> {
        let (absorbing, neutral) = if is_and {
            (self.no, self.yes)
        } else {
            (self.yes, self.no)
        };
        let mut kept: Vec<Lit> = Vec::with_capacity(lits.len());
        for &l in lits {
            if l == absorbing {
                return Some(absorbing);
            }
            if l != neutral {
                kept.push(l);
            }
        }
        match kept.as_slice() {
            [] => Some(neutral),
            [l] => Some(*l),
            _ => {
                let v = Lit::pos(self.sat.new_var());
                if is_and {
                    for &l in &kept {
                        self.sat.add_clause([!v, l]);
                    }
                    let mut clause: Vec<Lit> = kept.iter().map(|l| !*l).collect();
                    clause.push(v);
                    self.sat.add_clause(clause);
                } else {
                    for &l in &kept {
                        self.sat.add_clause([v, !l]);
                    }
                    let mut clause = kept.clone();
                    clause.push(!v);
                    self.sat.add_clause(clause);
                }
                Some(v)
            }
        }
    }

    /// The vertex of a piece.
    fn node(&mut self, piece: &Piece) -> Option<usize> {
        if let Some(i) = self.index.get(piece) {
            return Some(*i);
        }
        let i = self.nodes.len();
        if let Piece::Num(_, w) = piece {
            let values = self.numerals.entry(*w).or_default();
            if values.len() >= MAX_NUMERALS {
                return None;
            }
            values.push(i);
        }
        self.nodes.push(piece.clone());
        self.index.insert(piece.clone(), i);
        Some(i)
    }

    /// The literal of the equality of two pieces: fixed between numerals,
    /// a variable otherwise.
    fn edge_lit(&mut self, x: &Piece, y: &Piece) -> Option<Lit> {
        if let (Piece::Num(a, _), Piece::Num(b, _)) = (x, y) {
            return Some(if a == b { self.yes } else { self.no });
        }
        let (i, j) = (self.node(x)?, self.node(y)?);
        let key = (i.min(j), i.max(j));
        if let Some(l) = self.edge.get(&key) {
            return Some(*l);
        }
        let l = Lit::pos(self.sat.new_var());
        self.edge.insert(key, l);
        Some(l)
    }

    /// `(= a b)`: the conjunction of the equalities of corresponding
    /// pieces, when the two sides are cut alike.
    fn equality(&mut self, a: &TermId, b: &TermId) -> Option<Lit> {
        let (pa, pb) = (self.reader.pieces_of(a)?, self.reader.pieces_of(b)?);
        // Both sides at the cuts of both: a numeral splits, and a variable's
        // pieces are cut alike once the refinement settled.
        let both = relative_cuts(&pa)
            .union(&relative_cuts(&pb))
            .copied()
            .collect();
        let (pa, pb) = (split_at(pa, &both), split_at(pb, &both));
        if pa.len() != pb.len() || pa.is_empty() {
            return None;
        }
        let mut lits = Vec::with_capacity(pa.len());
        for (x, y) in pa.iter().zip(pb.iter()) {
            if x.width() != y.width() {
                return None;
            }
            lits.push(self.edge_lit(x, y)?);
        }
        self.has_eq = true;
        self.junction(&lits, true)
    }

    /// Two numeral values are never equal.
    fn distinct_numerals(&mut self) -> Option<()> {
        let mut widths: Vec<u32> = self.numerals.keys().copied().collect();
        widths.sort_unstable();
        for w in widths {
            let values = self.numerals[&w].clone();
            for (i, &p) in values.iter().enumerate() {
                for &q in &values[i + 1..] {
                    let l = self.edge_lit(&self.nodes[p].clone(), &self.nodes[q].clone())?;
                    self.sat.add_clause([!l]);
                }
            }
        }
        Some(())
    }

    /// The literal of the equality between two vertices, once the graph
    /// is built; `None` for a pair never equated.
    fn edge_of(&self, i: usize, j: usize) -> Option<Lit> {
        self.edge.get(&(i.min(j), i.max(j))).copied()
    }

    /// The three implications of one triangle.
    fn triangle(&mut self, v: usize, a: usize, b: usize) {
        let (Some(e_va), Some(e_vb), Some(e_ab)) =
            (self.edge_of(v, a), self.edge_of(v, b), self.edge_of(a, b))
        else {
            return;
        };
        self.sat.add_clause([!e_va, !e_vb, e_ab]);
        self.sat.add_clause([!e_va, !e_ab, e_vb]);
        self.sat.add_clause([!e_vb, !e_ab, e_va]);
    }

    /// The triangles the equality graph already has.  On a goal whose
    /// pieces form a forest there are none, and its clauses are its
    /// skeleton alone.
    fn natural_triangles(&mut self) {
        let n = self.nodes.len();
        let mut adjacent: Vec<BTreeSet<usize>> = vec![BTreeSet::new(); n];
        for &(i, j) in self.edge.keys() {
            adjacent[i].insert(j);
            adjacent[j].insert(i);
        }
        for v in 0..n {
            let higher: Vec<usize> = adjacent[v].range(v + 1..).copied().collect();
            for (i, &a) in higher.iter().enumerate() {
                for &b in &higher[i + 1..] {
                    if adjacent[a].contains(&b) {
                        self.triangle(v, a, b);
                    }
                }
            }
        }
    }

    /// The chords and triangles of min-fill elimination over the core.
    /// `None` when the core is too large for it to be worth its cost.
    fn chordal(&mut self) -> Option<()> {
        let n = self.nodes.len();
        let edges: Vec<(usize, usize)> = self.edge.keys().copied().collect();
        let started = nixie_time::Instant::now();
        let sparse = sparse_transitivity(n, &edges);
        let (core, chords, triangles) = (sparse.core, sparse.chords.len(), sparse.triangles.len());
        if core > MAX_CORE {
            return None;
        }
        for (a, b) in sparse.chords {
            let l = Lit::pos(self.sat.new_var());
            self.edge.insert((a.min(b), a.max(b)), l);
        }
        for (v, a, b) in sparse.triangles {
            self.triangle(v, a, b);
        }
        if tracing::enabled!(target: "nixie_solver::bv::eqfrag", tracing::Level::DEBUG) {
            tracing::debug!(target: "nixie_solver::bv::eqfrag",
                "[eqfrag] chordal: core={core} chords={chords} triangles={triangles} in {:?}", started.elapsed());
        }
        Some(())
    }
}

/// Why the route left a goal alone, under `nixie_solver::bv::eqfrag=debug`.
macro_rules! decline {
    ($started:expr, $reason:literal) => {{
        if tracing::enabled!(target: "nixie_solver::bv::eqfrag", tracing::Level::DEBUG) {
            tracing::debug!(
                target: "nixie_solver::bv::eqfrag",
                "[eqfrag] declined: {} in {:?}",
                $reason,
                $started.elapsed()
            );
        }
        return None;
    }};
}

impl Solver {
    /// The goal read as pure equality logic over the pieces of its
    /// variables, decided by plain SAT in an instance of its own.  `Some`
    /// only for a refutation; a goal the reading does not refute, or that
    /// falls outside it, is decided by the caller as before.
    ///
    /// Not under a proof or a certificate, which must rest on the main
    /// pipeline; not with quantifiers, arrays or a user propagation.
    pub(super) fn bv_eqfrag_solve(&mut self, manager: &TermManager) -> Option<SolverResult> {
        if !self.config.knobs.bv_eqfrag
            || self.quant.has_quantifiers
            || self.arrays.has_array_ops
            || !self.arrays.array_select_terms.is_empty()
            || !self.arrays.array_store_terms.is_empty()
            || self.proof.is_some()
            || self.config.certification_mode != crate::solver::CertificationMode::Uncertified
            || self.user_state.active()
            || self.asserted.assertions.is_empty()
        {
            return None;
        }
        let started = nixie_time::Instant::now();

        // Membership first: one walk, remembered across checks.
        let mut member = core::mem::take(&mut self.bv_route.eqfrag_member);
        let inside = self
            .asserted
            .assertions
            .iter()
            .all(|&a| in_fragment(a, manager, &mut member));
        self.bv_route.eqfrag_member = member;
        if !inside {
            decline!(started, "outside the fragment");
        }

        let mut reader = Reader::new(manager);
        for &a in &self.asserted.assertions {
            reader.collect_cuts(a);
        }
        reader.finish_cuts();
        if !reader.refine_cuts() {
            decline!(started, "cuts did not settle");
        }
        // The last round read every term below the final cuts; its memo
        // is the reading.
        let pieces: usize = reader
            .memo
            .values()
            .map(|p| p.as_ref().map_or(0, Vec::len))
            .sum();
        if pieces > MAX_PIECES {
            decline!(started, "too many pieces");
        }

        let mut enc = Enc::new(&reader);
        for &a in &self.asserted.assertions {
            let Some(l) = enc.lit(a, 0) else {
                decline!(started, "outside the fragment");
            };
            enc.sat.add_clause([l]);
        }
        if !enc.has_eq {
            decline!(started, "no equality of the fragment");
        }
        if enc.distinct_numerals().is_none() {
            decline!(started, "too many numerals");
        }
        if tracing::enabled!(target: "nixie_solver::bv::eqfrag", tracing::Level::DEBUG) {
            tracing::debug!(target: "nixie_solver::bv::eqfrag",
                "[eqfrag] instance: vars={} clauses={} nodes={} pieces={} in {:?}",
                enc.sat.num_vars(), enc.sat.num_clauses(), enc.nodes.len(), pieces, started.elapsed());
        }

        // Chordal first: its triangles include the graph's own, and on a
        // forest there are none.  Only a core too large for the elimination
        // is left with the triangles the graph already has.
        let result = match enc.chordal() {
            Some(()) => enc.sat.solve(),
            None => {
                enc.natural_triangles();
                enc.sat.solve()
            }
        };
        // The search happened, whatever it found: report its counters.
        self.sat.absorb_stats(enc.sat.stats());
        match result {
            SatResult::Unsat => {
                self.outcome.model = None;
                self.outcome.unsat_core = None;
                self.build_unsat_core();
                Some(SolverResult::Unsat)
            }
            _ => None,
        }
    }
}

#[cfg(test)]
mod tests;
