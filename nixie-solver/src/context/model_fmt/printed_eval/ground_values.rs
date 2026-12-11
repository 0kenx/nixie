//! A closed quantifier-free assertion over datatype, enumeration and
//! uninterpreted-sort VALUES, decided by value – without interning a term
//! (re-fix pass 17, decision (79)(a)).
//!
//! # Why the quantifier-free net needs it
//!
//! The exact evaluator the printed-model checks run on
//! (`solver::array_completion_certify::evaluate_closed`, the model gate's
//! evaluator) has no value for a datatype- or uninterpreted-sorted term, so
//! an equality, a `distinct`, an `ite` or an array read of such a sort stays
//! open there.  The quantifier-free datatype net (decision (72)(a),
//! `Context::withhold_a_falsifying_datatype_model`) therefore only ever saw
//! the comparisons the term builder had already folded while the printed
//! model was substituted in – two literal constructor applications, which
//! `mk_eq` decides at construction (`#P2b-76`).  Whether a check's model was
//! caught depended on how its printed tables happened to read: `gen_dt.py`
//! seed 30093154 `d00239`'s first model prints `h` as an `ite` chain over its
//! argument, so `(= (cons (k (v nil)) l3) (h (+ 1 (- 1))))` closed to an
//! equality between an `ite` whose conditions compare `(+ 1 (- 1))` with
//! numerals and the list `(cons 5 (cons 2 nil))` – open, published, and
//! false; its second and third checks closed the same assertion to two
//! literal constructor applications, which folded to `false` and were
//! withheld.  A `distinct` of two constructor values was never decided at
//! all, and an array whose element sort is a datatype, an enumeration or an
//! uninterpreted sort (`#P2b-89`) was never read.
//!
//! # What is read
//!
//! A closed term is evaluated to a VALUE: a scalar (the model gate's own
//! exact evaluator reads every sub-term with no datatype- or
//! uninterpreted-sorted part, so every scalar operator means here what it
//! means there), a constructor applied to values, or an uninterpreted-sort
//! witness (`@uc_S_n`, read back as a constant of its own).  On top of the
//! scalars: a constructor application, a selector or tester of a constructor
//! value, the Boolean connectives (three-valued: an open operand decides
//! nothing it could change), an `ite` by its condition, a read of a printed
//! store chain by comparing its keys with the index, and `+`, `-`, `*`, the
//! order comparisons over numbers whose operands are values.  Two values
//! compare constructor by constructor and then field by field, numbers by
//! their exact value, witnesses by identity: two distinct witnesses are two
//! distinct elements, which is what the printed model says and the
//! hypothesis every certificate of it takes.  Anything else is open.  Sound
//! for the reason every evaluation of the printed model is: each step reads
//! the model as printed.
//!
//! # Why nothing is interned
//!
//! The reading runs at every quantifier-free `sat` over such a sort, and the
//! search of a LATER check is sensitive to what the term arena holds (the
//! note on `(get-value)`'s printed reading says the same): a first version
//! that rewrote the assertion through the term builder moved later checks'
//! trajectories – `gen_dt.py` seed 30093154 `d00261`'s third check printed
//! a model pass 16 printed and z3 confirms, and that version found another.
//! So the reading borrows the term manager shared and builds nothing.

use super::*;
use crate::prelude::{FxHashMap, FxHashSet};
use crate::solver::EvalVal;
use nixie_core::interner::Spur;

/// Nesting depth of a closed term the reading follows (a deeper term is
/// open; the round's assertions are a few dozen levels deep).
const MAX_GROUND_DEPTH: u32 = 100_000;

/// Constructor fields one value comparison may visit.
const MAX_VALUE_PAIRS: usize = 4_096;

/// Entries one array value may hold (a longer printed store chain is open).
const MAX_ARRAY_ENTRIES: usize = 4_096;
/// Greatest bit-vector index width whose every index is enumerated when two
/// arrays over it are compared (1 024 indices, inside the pair budget).
const MAX_FINITE_INDEX_WIDTH: u32 = 10;

/// The value of a closed term.
#[derive(Clone, Debug, PartialEq)]
enum GroundValue {
    /// A Boolean, number or bit-vector.
    Scalar(EvalVal),
    /// A constructor applied to values.
    Constructor(Spur, Vec<usize>),
    /// An uninterpreted-sort witness: an element of its own.
    Witness(TermId),
    /// A string literal: its own value, equal to another exactly when the two
    /// spell the same characters. Without it an assertion over a string
    /// read nothing, and a model the search got wrong – two `store`s of
    /// different strings at one index, equated (issue #191) – passed the
    /// net unread.
    Str(String),
    /// An array (re-fix pass 18, decision (85)): its default, its stored
    /// entries (the latest first), and whether its index sort is infinite
    /// (`Int` / `Real`: two arrays whose defaults differ then differ at an
    /// index neither names).  An array of arrays reads by value at every
    /// level (recheck 17's `b05`, `#P2b-89` one level down).
    ///
    /// `unnamed_indices` is the rest of a small finite index sort – every
    /// index, as a value – where the index sort is `Bool` or a bit-vector
    /// sort of at most [`MAX_FINITE_INDEX_WIDTH`] bits: two arrays over it
    /// whose defaults differ are decided by the indices neither names.
    Array {
        default: usize,
        entries: Vec<(usize, usize)>,
        infinite_index: bool,
        unnamed_indices: Option<Vec<usize>>,
    },
}

impl Context {
    pub(in crate::context) fn ground_witness(
        &self,
        term: TermId,
        witnesses: &FxHashSet<TermId>,
    ) -> Option<TermId> {
        let mut reader = GroundReader {
            ctx: self,
            witnesses,
            memo: FxHashMap::default(),
            valued_sorts: FxHashMap::default(),
            values: Vec::new(),
        };
        match reader.evaluate(term)? {
            GroundValue::Witness(value) => Some(value),
            _ => None,
        }
    }

    /// The truth value of `term` – a closed Boolean term, with no free
    /// symbol but the uninterpreted-sort witnesses in `witnesses` – read by
    /// value (see the module docs); `None` where the reading is open.
    pub(in crate::context) fn ground_truth(
        &self,
        term: TermId,
        witnesses: &FxHashSet<TermId>,
    ) -> Option<bool> {
        let mut reader = GroundReader {
            ctx: self,
            witnesses,
            memo: FxHashMap::default(),
            valued_sorts: FxHashMap::default(),
            values: Vec::new(),
        };
        match reader.evaluate(term)? {
            GroundValue::Scalar(EvalVal::Bool(holds)) => Some(holds),
            _ => None,
        }
    }
}

/// One reading of closed terms: memoised per term, so a shared sub-term is
/// read once.
struct GroundReader<'a> {
    ctx: &'a Context,
    witnesses: &'a FxHashSet<TermId>,
    memo: FxHashMap<TermId, Option<GroundValue>>,
    values: Vec<GroundValue>,
    /// Whether a term has a datatype- or uninterpreted-sorted part (or a
    /// witness), by term.
    valued_sorts: FxHashMap<TermId, bool>,
}

impl GroundReader<'_> {
    fn evaluate(&mut self, term: TermId) -> Option<GroundValue> {
        let mut stack = vec![(term, false)];
        let mut seen = FxHashSet::default();
        while let Some((term, expanded)) = stack.pop() {
            if expanded {
                let valued = self.witnesses.contains(&term)
                    || self.ctx.terms.get(term).is_none_or(|node| {
                        matches!(
                            self.ctx.terms.sorts.get(node.sort).map(|s| &s.kind),
                            Some(SortKind::Datatype(_) | SortKind::Uninterpreted(_))
                        ) || nixie_core::ast::traversal::get_children(&node.kind)
                            .iter()
                            .any(|child| self.valued_sorts.get(child).copied().unwrap_or(true))
                    });
                self.valued_sorts.insert(term, valued);
                let value = self.compute(term, 0);
                self.memo.insert(term, value);
            } else if seen.insert(term) {
                if seen.len() > MAX_GROUND_DEPTH as usize {
                    return None;
                }
                stack.push((term, true));
                if let Some(node) = self.ctx.terms.get(term) {
                    for child in nixie_core::ast::traversal::get_children(&node.kind) {
                        stack.push((child, false));
                    }
                }
            }
        }
        self.value(term, 0)
    }

    fn value(&self, term: TermId, _depth: u32) -> Option<GroundValue> {
        self.memo.get(&term).cloned().flatten()
    }

    fn store_value(&mut self, value: GroundValue) -> usize {
        let id = self.values.len();
        self.values.push(value);
        id
    }

    fn compute(&mut self, term: TermId, depth: u32) -> Option<GroundValue> {
        if self.witnesses.contains(&term) {
            return Some(GroundValue::Witness(term));
        }
        let data = self.ctx.terms.get(term)?;
        let sort = data.sort;
        let kind = data.kind.clone();
        // A scalar sub-term with no datatype or uninterpreted part is the
        // model gate's to read: every operator means what it means there.
        if self.is_scalar_sort(sort)
            && !self.has_valued_sort(term, depth)
            && let Some(value) = crate::solver::array_completion_certify::evaluate_closed_value_pure(
                &self.ctx.solver,
                term,
                &self.ctx.terms,
            )
        {
            return Some(GroundValue::Scalar(value));
        }
        let next = depth + 1;
        match kind {
            TermKind::True => Some(boolean(true)),
            TermKind::False => Some(boolean(false)),
            TermKind::StringLit(text) => Some(GroundValue::Str(text)),
            TermKind::DtConstructor { constructor, args } => {
                let mut fields = Vec::with_capacity(args.len());
                for arg in args {
                    let value = self.value(arg, next)?;
                    fields.push(self.store_value(value));
                }
                Some(GroundValue::Constructor(constructor, fields))
            }
            TermKind::DtSelector { selector, arg } => {
                let GroundValue::Constructor(built, fields) = self.value(arg, next)? else {
                    return None;
                };
                let arg_sort = self.ctx.terms.get(arg)?.sort;
                let position = self.field_position(arg_sort, built, selector)?;
                self.values.get(*fields.get(position)?).cloned()
            }
            TermKind::DtTester { constructor, arg } => {
                let GroundValue::Constructor(built, _) = self.value(arg, next)? else {
                    return None;
                };
                let arg_sort = self.ctx.terms.get(arg)?.sort;
                self.has_constructor(arg_sort, constructor)
                    .then(|| boolean(built == constructor))
            }
            TermKind::Not(inner) => Some(boolean(!self.truth(inner, next)?)),
            TermKind::And(args) => {
                let mut open = false;
                for arg in args {
                    match self.truth(arg, next) {
                        Some(false) => return Some(boolean(false)),
                        Some(true) => {}
                        None => open = true,
                    }
                }
                (!open).then(|| boolean(true))
            }
            TermKind::Or(args) => {
                let mut open = false;
                for arg in args {
                    match self.truth(arg, next) {
                        Some(true) => return Some(boolean(true)),
                        Some(false) => {}
                        None => open = true,
                    }
                }
                (!open).then(|| boolean(false))
            }
            TermKind::Implies(premise, conclusion) => {
                match (self.truth(premise, next), self.truth(conclusion, next)) {
                    (Some(false), _) | (_, Some(true)) => Some(boolean(true)),
                    (Some(true), Some(false)) => Some(boolean(false)),
                    _ => None,
                }
            }
            TermKind::Xor(left, right) => {
                let (a, b) = (self.truth(left, next)?, self.truth(right, next)?);
                Some(boolean(a != b))
            }
            TermKind::Ite(condition, then_branch, else_branch) => {
                match self.truth(condition, next) {
                    Some(true) => self.value(then_branch, next),
                    Some(false) => self.value(else_branch, next),
                    None => {
                        let a = self.value(then_branch, next)?;
                        let b = self.value(else_branch, next)?;
                        (self.equal(&a, &b) == Some(true)).then_some(a)
                    }
                }
            }
            TermKind::Eq(left, right) => {
                let a = self.value(left, next)?;
                let b = self.value(right, next)?;
                Some(boolean(self.equal(&a, &b)?))
            }
            TermKind::Distinct(args) => {
                let mut values = Vec::with_capacity(args.len());
                for arg in args {
                    values.push(self.value(arg, next)?);
                }
                for (position, a) in values.iter().enumerate() {
                    for b in values.iter().skip(position + 1) {
                        if self.equal(a, b)? {
                            return Some(boolean(false));
                        }
                    }
                }
                Some(boolean(true))
            }
            TermKind::Select(array, index) => {
                let index = self.value(index, next)?;
                self.read(array, &index, next)
            }
            TermKind::Store(inner, key, stored) => {
                let GroundValue::Array {
                    default,
                    mut entries,
                    infinite_index,
                    unnamed_indices,
                } = self.value(inner, next)?
                else {
                    return None;
                };
                if entries.len() >= MAX_ARRAY_ENTRIES {
                    return None;
                }
                let key = self.value(key, next)?;
                let stored = self.value(stored, next)?;
                let key = self.store_value(key);
                let stored = self.store_value(stored);
                entries.insert(0, (key, stored));
                Some(GroundValue::Array {
                    default,
                    entries,
                    infinite_index,
                    unnamed_indices,
                })
            }
            TermKind::Apply { func, args }
                if args.len() == 1
                    && self.ctx.terms.resolve_str(func) == nixie_core::smtlib::CONST_ARRAY_FUNC =>
            {
                let default = self.value(*args.first()?, next)?;
                let unnamed_indices = self.unnamed_indices(sort);
                Some(GroundValue::Array {
                    default: self.store_value(default),
                    entries: Vec::new(),
                    infinite_index: self.infinite_index(sort),
                    unnamed_indices,
                })
            }
            TermKind::Neg(inner) => {
                let number = self.number(inner, next)?;
                Some(number_value(-number))
            }
            TermKind::Add(args) => {
                let mut sum = num_rational::BigRational::from_integer(0.into());
                for arg in args {
                    let term = self.number(arg, next)?;
                    sum += term;
                }
                Some(number_value(sum))
            }
            TermKind::Mul(args) => {
                let mut product = num_rational::BigRational::from_integer(1.into());
                for arg in args {
                    let factor = self.number(arg, next)?;
                    product *= factor;
                }
                Some(number_value(product))
            }
            TermKind::Sub(left, right) => {
                let (a, b) = (self.number(left, next)?, self.number(right, next)?);
                Some(number_value(a - b))
            }
            TermKind::Lt(left, right) => self.compare(left, right, next, |a, b| a < b),
            TermKind::Le(left, right) => self.compare(left, right, next, |a, b| a <= b),
            TermKind::Gt(left, right) => self.compare(left, right, next, |a, b| a > b),
            TermKind::Ge(left, right) => self.compare(left, right, next, |a, b| a >= b),
            _ => None,
        }
    }

    /// The Boolean value of `term`, where it is read.
    fn truth(&mut self, term: TermId, depth: u32) -> Option<bool> {
        match self.value(term, depth)? {
            GroundValue::Scalar(EvalVal::Bool(holds)) => Some(holds),
            _ => None,
        }
    }

    /// The number `term` reads, where it is read.
    fn number(&mut self, term: TermId, depth: u32) -> Option<num_rational::BigRational> {
        match self.value(term, depth)? {
            GroundValue::Scalar(value) => value.to_big(),
            _ => None,
        }
    }

    /// An order comparison of two numbers.
    fn compare(
        &mut self,
        left: TermId,
        right: TermId,
        depth: u32,
        holds: impl Fn(&num_rational::BigRational, &num_rational::BigRational) -> bool,
    ) -> Option<GroundValue> {
        let (a, b) = (self.number(left, depth)?, self.number(right, depth)?);
        Some(boolean(holds(&a, &b)))
    }

    /// The value `(select array index)` reads where `array` is a printed
    /// store chain (or an `ite` over such chains): the entry whose key equals
    /// `index`, passing every key that differs, then the constant array's
    /// default.
    fn read(&mut self, array: TermId, index: &GroundValue, depth: u32) -> Option<GroundValue> {
        let mut level = array;
        let mut steps = depth;
        loop {
            steps += 1;
            if steps > MAX_GROUND_DEPTH {
                return None;
            }
            match self.ctx.terms.get(level)?.kind.clone() {
                TermKind::Store(inner, key, value) => {
                    let key = self.value(key, steps)?;
                    if self.equal(&key, index)? {
                        return self.value(value, steps);
                    }
                    level = inner;
                }
                TermKind::Ite(condition, then_branch, else_branch) => {
                    level = if self.truth(condition, steps)? {
                        then_branch
                    } else {
                        else_branch
                    };
                }
                TermKind::Apply { func, args }
                    if args.len() == 1
                        && self.ctx.terms.resolve_str(func)
                            == nixie_core::smtlib::CONST_ARRAY_FUNC =>
                {
                    return self.value(*args.first()?, steps);
                }
                // Any other array term – a read of an array of arrays –
                // is read by value.
                _ => {
                    let array = self.value(level, steps)?;
                    return self.read_value(&array, index);
                }
            }
        }
    }

    /// The value the array value `array` reads at `index`: the latest entry
    /// whose key equals it, passing every key that differs, then the
    /// default; open where a key comparison is.
    fn read_value(&mut self, array: &GroundValue, index: &GroundValue) -> Option<GroundValue> {
        let GroundValue::Array {
            default, entries, ..
        } = array
        else {
            return None;
        };
        for (key, stored) in entries {
            let key = self.values.get(*key)?.clone();
            if self.equal(&key, index)? {
                return self.values.get(*stored).cloned();
            }
        }
        self.values.get(*default).cloned()
    }

    /// Whether the index sort of the array sort `sort` is infinite.
    fn infinite_index(&self, sort: SortId) -> bool {
        let sorts = &self.ctx.terms.sorts;
        let Some(SortKind::Array { domain, .. }) = sorts.get(sort).map(|s| &s.kind) else {
            return false;
        };
        matches!(
            sorts.get(*domain).map(|s| &s.kind),
            Some(SortKind::Int | SortKind::Real)
        )
    }

    /// Every index of a small finite index sort – `Bool`, or a bit-vector
    /// sort of at most [`MAX_FINITE_INDEX_WIDTH`] bits – as a value of this
    /// reading; `None` for any other index sort.
    fn unnamed_indices(&mut self, sort: SortId) -> Option<Vec<usize>> {
        let SortKind::Array { domain, .. } = self.ctx.terms.sorts.get(sort).map(|s| &s.kind)?
        else {
            return None;
        };
        let values: Vec<EvalVal> = match self.ctx.terms.sorts.get(*domain).map(|s| &s.kind) {
            Some(SortKind::Bool) => vec![EvalVal::Bool(false), EvalVal::Bool(true)],
            Some(SortKind::BitVec(width)) if *width <= MAX_FINITE_INDEX_WIDTH => (0..1u64 << width)
                .map(|i| EvalVal::Bv {
                    value: num_bigint::BigInt::from(i),
                    width: *width,
                })
                .collect(),
            _ => return None,
        };
        Some(
            values
                .into_iter()
                .map(|value| self.store_value(GroundValue::Scalar(value)))
                .collect(),
        )
    }
    /// Whether two values are one: `Some(true)` / `Some(false)` where they
    /// decide it, `None` otherwise (see the module docs).
    fn equal(&mut self, left: &GroundValue, right: &GroundValue) -> Option<bool> {
        let root = (
            self.store_value(left.clone()),
            self.store_value(right.clone()),
        );
        let mut stack = vec![root];
        let mut ready: FxHashMap<(usize, usize), Option<bool>> = FxHashMap::default();
        let mut work = 0usize;
        while let Some(pair) = stack.pop() {
            work += 1;
            if work > MAX_VALUE_PAIRS {
                return None;
            }
            if ready.contains_key(&pair) {
                continue;
            }
            let answer =
                self.equal_ready(pair, &mut |a, b| ready.get(&(a, b)).copied().ok_or((a, b)));
            match answer {
                Ok(value) => {
                    ready.insert(pair, value);
                }
                Err(child) => {
                    stack.push(pair);
                    stack.push(child);
                }
            }
        }
        ready.remove(&root).flatten()
    }

    fn equal_ready(
        &self,
        pair: (usize, usize),
        lookup: &mut dyn FnMut(usize, usize) -> Result<Option<bool>, (usize, usize)>,
    ) -> Result<Option<bool>, (usize, usize)> {
        let (Some(a), Some(b)) = (self.values.get(pair.0), self.values.get(pair.1)) else {
            return Ok(None);
        };
        Ok(match (a, b) {
            (GroundValue::Scalar(a), GroundValue::Scalar(b)) => match (a.to_big(), b.to_big()) {
                (Some(a), Some(b)) => Some(a == b),
                _ => Some(a == b),
            },
            (GroundValue::Witness(a), GroundValue::Witness(b)) => Some(a == b),
            (GroundValue::Str(a), GroundValue::Str(b)) => Some(a == b),
            (GroundValue::Constructor(a, fa), GroundValue::Constructor(b, fb)) => {
                if a != b {
                    return Ok(Some(false));
                }
                if fa.len() != fb.len() {
                    return Ok(None);
                }
                let mut open = false;
                for (&a, &b) in fa.iter().zip(fb) {
                    match lookup(a, b)? {
                        Some(false) => return Ok(Some(false)),
                        Some(true) => {}
                        None => open = true,
                    }
                }
                (!open).then_some(true)
            }
            (
                GroundValue::Array {
                    default: da,
                    entries: ea,
                    infinite_index,
                    unnamed_indices,
                },
                GroundValue::Array {
                    default: db,
                    entries: eb,
                    ..
                },
            ) => {
                let mut open = false;
                for &(key, _) in ea.iter().chain(eb) {
                    let a = self.read_ready(*da, ea, key, lookup)?;
                    let b = self.read_ready(*db, eb, key, lookup)?;
                    match (a, b) {
                        (Some(a), Some(b)) => match lookup(a, b)? {
                            Some(false) => return Ok(Some(false)),
                            Some(true) => {}
                            None => open = true,
                        },
                        _ => open = true,
                    }
                }
                match lookup(*da, *db)? {
                    Some(true) => (!open).then_some(true),
                    // Over an infinite index sort a differing default is an
                    // index neither names.
                    Some(false) if *infinite_index => Some(false),
                    // Over a small finite one the arrays differ exactly where
                    // an unnamed index reads two values: `(distinct a b)`
                    // for `a = ((as const ..) #b00)` against
                    // `b = (store ((as const ..) #b01) #b0 #b00)` – equal at
                    // the one index either names, and the reading was open.
                    Some(false) => {
                        let Some(indices) = unnamed_indices else {
                            return Ok(None);
                        };
                        for &index in indices {
                            let a = self.read_ready(*da, ea, index, lookup)?;
                            let b = self.read_ready(*db, eb, index, lookup)?;
                            match (a, b) {
                                (Some(a), Some(b)) => match lookup(a, b)? {
                                    Some(false) => return Ok(Some(false)),
                                    Some(true) => {}
                                    None => open = true,
                                },
                                _ => open = true,
                            }
                        }
                        (!open).then_some(true)
                    }
                    _ => None,
                }
            }
            _ => None,
        })
    }

    fn read_ready(
        &self,
        default: usize,
        entries: &[(usize, usize)],
        index: usize,
        lookup: &mut dyn FnMut(usize, usize) -> Result<Option<bool>, (usize, usize)>,
    ) -> Result<Option<usize>, (usize, usize)> {
        for &(key, value) in entries {
            match lookup(key, index)? {
                Some(true) => return Ok(Some(value)),
                Some(false) => {}
                None => return Ok(None),
            }
        }
        Ok(Some(default))
    }

    /// The position of `selector` among `constructor`'s fields in the
    /// datatype `sort`; `None` when `constructor` has no such field (the
    /// selector is then unspecified there, and the reading is open).
    fn field_position(&self, sort: SortId, constructor: Spur, selector: Spur) -> Option<usize> {
        let sorts = &self.ctx.terms.sorts;
        let def = sorts.get_datatype(sorts.datatype_name(sort)?)?;
        let declared = def
            .constructors
            .iter()
            .find(|c| sorts.resolve_spur(c.name) == self.ctx.terms.resolve_str(constructor))?;
        declared.selectors.iter().position(|&(field, _)| {
            sorts.resolve_spur(field) == self.ctx.terms.resolve_str(selector)
        })
    }

    /// Whether `constructor` is a constructor of the datatype `sort`.
    fn has_constructor(&self, sort: SortId, constructor: Spur) -> bool {
        let sorts = &self.ctx.terms.sorts;
        sorts
            .datatype_name(sort)
            .and_then(|name| sorts.get_datatype(name))
            .is_some_and(|def| {
                def.constructors
                    .iter()
                    .any(|c| sorts.resolve_spur(c.name) == self.ctx.terms.resolve_str(constructor))
            })
    }

    fn is_scalar_sort(&self, sort: SortId) -> bool {
        matches!(
            self.ctx.terms.sorts.get(sort).map(|s| &s.kind),
            Some(SortKind::Bool | SortKind::Int | SortKind::Real | SortKind::BitVec(_))
        )
    }

    /// Whether `term` has a datatype- or uninterpreted-sorted sub-term (or a
    /// witness) – memoised, depth-bounded (a term past the bound counts as
    /// having one, so it is read structurally rather than handed whole to
    /// the scalar evaluator).
    fn has_valued_sort(&self, term: TermId, _depth: u32) -> bool {
        self.valued_sorts.get(&term).copied().unwrap_or(true)
    }
}

fn boolean(holds: bool) -> GroundValue {
    GroundValue::Scalar(EvalVal::Bool(holds))
}

fn number_value(number: num_rational::BigRational) -> GroundValue {
    GroundValue::Scalar(EvalVal::NumBig(Box::new(number)))
}

#[cfg(test)]
mod tests;
