//! TLA+ values, and printing them the way TLC does.
//!
//! The point of having values at all is **semantic** validation. Everything
//! the front end has been checked against so far – SANY parity, level parity,
//! lowering coverage – is structural. None of it would have caught the
//! `INSTANCE` visibility bug, which produced a perfectly well-formed kernel
//! term that read the wrong module's variables.
//!
//! Evaluating a lowered term and comparing the result against TLC's is the
//! check that closes that gap, and the printed form here is chosen to match
//! TLC's output so the comparison can be textual.

use std::collections::BTreeMap;
use std::fmt;
use std::sync::Arc;

use crate::kera::Name;

/// A TLA+ value.
///
/// Ordered so that sets can be sorted ([`Members`]), and ordered **as TLC orders
/// values** (`Value.compareTo` in tla2tools): that is the order TLC normalizes a
/// set's elements into, and so the order its `CHOOSE x \in S : P` takes the
/// members of `S` in (TLC 2.19 normalizes `S` and enumerates it, and picks the
/// first member `P` holds for). A checker whose least member is another one
/// reaches another state graph wherever a choice is not a singleton, which is
/// why this is TLC's order and not merely a total one. The rules, within a kind:
///
/// * an integer, a string (by its text) and a boolean (`FALSE` before `TRUE`) as
///   ever;
/// * a set by its **size first**, then member by member, both sorted;
/// * a function – a tuple, a record or a map alike, all three being functions
///   in TLA+ – by its **size first**, then pair by pair in domain order, the
///   domain before the value at each pair. A tuple's domain is `1..n`.
///
/// Across kinds TLC refuses the comparison ("Attempted to compare integer with
/// non-integer"), and so can never normalize a set of mixed kinds; here the
/// order across kinds is arbitrary but total and stable, which is all such a
/// set needs. It is **not** the TLA+ `<` relation and must not be used as one.
///
/// A string and the containers are **shared** (`Arc`): a copy of a value is
/// a reference count, and a container is copied only when it is changed
/// (`Arc::make_mut`). The explicit-state engine reads whole variables – a
/// function of records, a set of sets – at every step, and with owned
/// containers each read copied all of it. The count is atomic because a
/// value crosses a thread: the explicit-state search's workers hand a
/// successor's values to the table that keeps them (`nixie-tla-check`).
///
/// # A record is the function it denotes
///
/// `[a |-> 1, b |-> 2]` and the function on `{"a", "b"}` with those values are
/// one value of TLA+, and one to TLC. The two keep their spelling here – a
/// trace writes a record and a map differently, and the decoder builds each by
/// its sort – so equality, order and hash read **through** it: a `Record` and
/// a `Fun` of the same pairs are equal, neither before the other, and hash
/// alike. (A tuple needs no such rule: [`Value::fun`] builds one wherever the
/// domain is `1..n`.) Compared by spelling, a record was never a member of a
/// `[S -> T]` folded to the set of its functions, a type invariant that holds
/// was reported violated, and one state was counted as two.
#[derive(Debug, Clone)]
pub enum Value {
    /// `TRUE` / `FALSE`.
    Bool(bool),
    /// An integer.
    ///
    /// `i128` rather than `i64`: TLA+ integers are unbounded, and this
    /// codebase has been bitten by silent truncation before. Arithmetic that
    /// would overflow raises an error instead of wrapping.
    Int(i128),
    /// A string, interned ([`Name`]): equal strings are one allocation, so
    /// comparing two for equality is a pointer compare, as TLC's
    /// `StringValue` over a `UniqueString`. Ordered by the text.
    Str(Name),
    /// A set: its members sorted, in one array ([`Members`]).
    Set(Arc<Members>),
    /// A tuple, which in TLA+ is a function on `1..n`.
    Tuple(Arc<Vec<Value>>),
    /// A record, which is a function on a set of field-name strings.
    Record(Arc<Fields>),
    /// A variant value (issue #17): a tag and the payload it wraps. Ordered
    /// by tag then payload, so set membership and the evaluator's
    /// deterministic `CHOOSE` see one order.
    Variant(String, Box<Value>),
    /// A finite function: its pairs sorted by key, in one array
    /// ([`Pairs`]).
    Fun(Arc<Pairs>),
}

impl Value {
    /// The set of values, built from an iterator.
    pub fn set<I: IntoIterator<Item = Value>>(items: I) -> Self {
        Self::Set(Arc::new(items.into_iter().collect()))
    }

    /// The set of these members, already sorted and distinct.
    #[must_use]
    pub fn set_of_members(m: Members) -> Self {
        Self::Set(Arc::new(m))
    }

    /// A string value.
    pub fn str(s: impl AsRef<str>) -> Self {
        Self::Str(Name::new(s.as_ref()))
    }

    /// A tuple value.
    #[must_use]
    pub fn tuple(xs: Vec<Value>) -> Self {
        Self::Tuple(Arc::new(xs))
    }

    /// A record value.
    #[must_use]
    pub fn record(fs: Fields) -> Self {
        Self::Record(Arc::new(fs))
    }

    /// The `(key, value)` entries of any **function-shaped** value – `Fun`,
    /// and the tuple and record functions – in key order. TLA+ has one
    /// function type and three literal spellings for it, and a bag *is* a
    /// function (`Bags.tla`), so the bag operators read their operand
    /// through this view. `None` for values that are not functions.
    pub fn function_entries(v: &Value) -> Option<Vec<(Value, Value)>> {
        match v {
            Value::Fun(m) => Some(m.iter().map(|(k, v)| (k.clone(), v.clone())).collect()),
            Value::Tuple(xs) => Some(
                (1..=xs.len())
                    .map(|i| (Value::Int(i as i128), xs[i - 1].clone()))
                    .collect(),
            ),
            Value::Record(m) => Some(
                m.iter()
                    .map(|(k, v)| (Value::Str(k.clone()), v.clone()))
                    .collect(),
            ),
            _ => None,
        }
    }

    /// A function value, normalised.
    ///
    /// **A tuple *is* a function on `1..n` in TLA+** – there is no separate
    /// sequence type – so `<<2, 4>>` and `[i \in 1..2 |-> 2 * i]` denote one
    /// value and must compare equal. The empty map is `<<>>` for the same
    /// reason: its domain is `1..0`.
    ///
    /// This is done at *construction* rather than by a hand-written
    /// `PartialEq`, and that is not a style choice. `Value` is a function's
    /// key and a set's member, both kept sorted, so `Eq` and `Ord` have to agree; an
    /// equality that crossed the two variants while a derived `Ord` still
    /// ordered them by discriminant would break every set and function built
    /// out of them – `{<<1, 2>>, [i \in 1..2 |-> i]}` would have two members.
    /// Normalising makes the invariant representational, and `Ord` stays
    /// derived and consistent.
    ///
    /// Found by the TLC differential: `Apalache!MkSeq(4, Double)` is defined
    /// as `[i \in 1..4 |-> Double(i)]` and its own test compares it to
    /// `<<2, 4, 6, 8>>`.
    #[must_use]
    pub fn fun(map: BTreeMap<Value, Value>) -> Self {
        // A tuple exactly when the domain is `1, 2, …, n` with nothing else.
        // `BTreeMap` iterates in key order and `Ord` on `Value` puts every
        // `Int` together, so one pass over the keys decides it.
        let mut want = 1i128;
        for k in map.keys() {
            match k {
                Self::Int(i) if *i == want => want += 1,
                _ => return Self::Fun(Arc::new(Pairs(map.into_iter().collect()))),
            }
        }
        Self::Tuple(Arc::new(map.into_values().collect()))
    }

    /// Whether this is `TRUE`.
    #[must_use]
    pub fn is_true(&self) -> bool {
        matches!(self, Self::Bool(true))
    }

    /// A short name for the kind, for diagnostics.
    #[must_use]
    pub const fn kind(&self) -> &'static str {
        match self {
            Self::Bool(_) => "a boolean",
            Self::Int(_) => "an integer",
            Self::Str(_) => "a string",
            Self::Set(_) => "a set",
            Self::Tuple(_) => "a tuple",
            Self::Record(_) => "a record",
            Self::Variant(..) => "a variant",
            Self::Fun(_) => "a function",
        }
    }
}

/// Where a kind sorts among the others when two of different kinds meet. TLC
/// refuses that comparison, so any total order serves; this is the one the
/// derived order had.
fn kind_rank(v: &Value) -> u8 {
    match v {
        Value::Bool(_) => 0,
        Value::Int(_) => 1,
        Value::Str(_) => 2,
        Value::Set(_) => 3,
        Value::Tuple(_) => 4,
        Value::Record(_) => 5,
        Value::Variant(..) => 6,
        Value::Fun(_) => 7,
    }
}

/// The `i`th pair of a function-shaped value, in domain order: the domain
/// element and what it maps to. A tuple's domain is `1..n`.
fn entry(f: &Value, i: usize) -> (Value, &Value) {
    match f {
        Value::Tuple(xs) => (Value::Int(i as i128 + 1), &xs[i]),
        Value::Record(fs) => match fs.at(i) {
            Some((k, v)) => (Value::Str(k.clone()), v),
            None => (Value::Bool(false), f),
        },
        Value::Fun(p) => {
            let (k, v) = &p.0[i];
            (k.clone(), v)
        }
        _ => (Value::Bool(false), f),
    }
}

fn len_of(f: &Value) -> usize {
    match f {
        Value::Tuple(xs) => xs.len(),
        Value::Record(fs) => fs.len(),
        Value::Fun(p) => p.len(),
        _ => 0,
    }
}

/// Two functions as TLC compares them (`FcnRcdValue.compareTo`, both
/// normalized): by size, then pair by pair in domain order, the domain before
/// the value at each pair. TLC reads a tuple and a record as functions too,
/// which is why all three spellings compare through here – a record against
/// a tuple being the one pair TLC refuses, ordered here as the pairs read.
fn cmp_functions(a: &Value, b: &Value) -> std::cmp::Ordering {
    use std::cmp::Ordering;
    // Two of one spelling, without a copy of each key: a tuple's keys are
    // its positions, a record's the names in their order.
    match (a, b) {
        (Value::Tuple(x), Value::Tuple(y)) => {
            return x.len().cmp(&y.len()).then_with(|| x.cmp(y));
        }
        (Value::Record(x), Value::Record(y)) => return x.cmp(y),
        (Value::Fun(x), Value::Fun(y)) => return x.cmp(y),
        _ => {}
    }
    let n = len_of(a);
    let by_size = n.cmp(&len_of(b));
    if by_size != Ordering::Equal {
        return by_size;
    }
    for i in 0..n {
        let (da, va) = entry(a, i);
        let (db, vb) = entry(b, i);
        let c = da.cmp(&db).then_with(|| va.cmp(vb));
        if c != Ordering::Equal {
            return c;
        }
    }
    Ordering::Equal
}

impl PartialEq for Value {
    fn eq(&self, other: &Self) -> bool {
        use Value::*;
        match (self, other) {
            (Bool(a), Bool(b)) => a == b,
            (Int(a), Int(b)) => a == b,
            (Str(a), Str(b)) => a == b,
            // Shared containers: one allocation is equal to itself unread.
            (Set(a), Set(b)) => a == b,
            (Tuple(a), Tuple(b)) => a == b,
            (Record(a), Record(b)) => a == b,
            (Fun(a), Fun(b)) => a == b,
            (Variant(at, a), Variant(bt, b)) => at == bt && a == b,
            (Record(r), Fun(f)) | (Fun(f), Record(r)) => {
                r.len() == f.len()
                    && r.iter()
                        .zip(f.iter())
                        .all(|((n, x), (k, y))| matches!(k, Str(s) if s == n) && x == y)
            }
            _ => false,
        }
    }
}

impl Eq for Value {}

/// Agrees with [`PartialEq`]: a record and a map hash as the same pairs, a
/// string key as its name alone.
impl std::hash::Hash for Value {
    fn hash<H: std::hash::Hasher>(&self, state: &mut H) {
        match self {
            Self::Bool(b) => {
                state.write_u8(0);
                b.hash(state);
            }
            Self::Int(i) => {
                state.write_u8(1);
                i.hash(state);
            }
            Self::Str(s) => {
                state.write_u8(2);
                s.hash(state);
            }
            Self::Set(xs) => {
                state.write_u8(3);
                xs.hash(state);
            }
            Self::Tuple(xs) => {
                state.write_u8(4);
                xs.hash(state);
            }
            Self::Record(fs) => {
                state.write_u8(5);
                fs.hash(state);
            }
            Self::Variant(tag, x) => {
                state.write_u8(6);
                tag.hash(state);
                x.hash(state);
            }
            Self::Fun(m) => {
                state.write_u8(5);
                state.write_usize(m.len());
                for (k, v) in m.iter() {
                    match k {
                        Self::Str(s) => s.hash(state),
                        _ => k.hash(state),
                    }
                    v.hash(state);
                }
            }
        }
    }
}

impl PartialOrd for Value {
    fn partial_cmp(&self, other: &Self) -> Option<std::cmp::Ordering> {
        Some(self.cmp(other))
    }
}

impl Ord for Value {
    /// TLC's order within a kind (see the type's documentation); the kind
    /// itself across kinds. A record and a map that read alike are equal, as
    /// [`PartialEq`] finds them; a tuple reads like neither, its domain being
    /// `1..n`, but for the empty one.
    fn cmp(&self, other: &Self) -> std::cmp::Ordering {
        use Value::*;
        // One allocation is one value: values are shared, and most of what
        // two states' values hold is.
        let same = match (self, other) {
            (Set(a), Set(b)) => Arc::ptr_eq(a, b),
            (Tuple(a), Tuple(b)) => Arc::ptr_eq(a, b),
            (Record(a), Record(b)) => Arc::ptr_eq(a, b),
            (Fun(a), Fun(b)) => Arc::ptr_eq(a, b),
            _ => false,
        };
        if same {
            return std::cmp::Ordering::Equal;
        }
        match (self, other) {
            (Bool(a), Bool(b)) => a.cmp(b),
            (Int(a), Int(b)) => a.cmp(b),
            (Str(a), Str(b)) => a.cmp(b),
            (Set(a), Set(b)) => a.cmp(b),
            (Variant(at, a), Variant(bt, b)) => at.cmp(bt).then_with(|| a.cmp(b)),
            (Tuple(_) | Record(_) | Fun(_), Tuple(_) | Record(_) | Fun(_)) => {
                cmp_functions(self, other).then_with(|| {
                    let tuple = |v: &Self| matches!(v, Tuple(_));
                    tuple(other).cmp(&tuple(self))
                })
            }
            _ => kind_rank(self).cmp(&kind_rank(other)),
        }
    }
}
// A value crosses a thread: the explicit-state search's threads hand a
// successor's values to the table that keeps them. A `Arc` in here, or a
// name interned per thread, would fail here at compile time.
const _: () = {
    const fn shared<T: Send + Sync>() {}
    shared::<Value>();
    shared::<Members>();
    shared::<Pairs>();
    shared::<Fields>();
    shared::<Name>();
};

/// The prefix of the string a TLC model value is kept as, which keeps the
/// model value `n1` apart from the string `"n1"`.
///
/// Apalache's `ConfigModelValue.STR_PREFIX`, so a specification read by both
/// tools sees the same distinctions.
pub const MODEL_VALUE_PREFIX: &str = "ModelValue_";

impl Value {
    /// The value as TLC writes it, a model value by its bare name: `n1`,
    /// where the value's own display shows the string it is kept as,
    /// `"ModelValue_n1"`.
    #[must_use]
    pub fn as_tlc(&self) -> AsTlc<'_> {
        AsTlc {
            value: self,
            bare: true,
        }
    }
}

impl fmt::Display for Value {
    /// Print as TLC does, so that a differential comparison can be textual;
    /// a model value as the string it is kept as ([`Value::as_tlc`]).
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        AsTlc {
            value: self,
            bare: false,
        }
        .fmt(f)
    }
}

/// A value in TLC's syntax ([`Value::as_tlc`]).
#[derive(Debug, Clone, Copy)]
pub struct AsTlc<'v> {
    value: &'v Value,
    /// Whether a model value is written by its bare name.
    bare: bool,
}

impl<'v> AsTlc<'v> {
    /// A part of the value, written as the whole is.
    fn part(self, value: &'v Value) -> Self {
        Self { value, ..self }
    }

    /// The name of the model value `s` stands for, where it is written bare.
    fn model_value(self, s: &'v Name) -> Option<&'v str> {
        s.as_str()
            .strip_prefix(MODEL_VALUE_PREFIX)
            .filter(|_| self.bare)
    }
}

impl fmt::Display for AsTlc<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self.value {
            Value::Bool(b) => f.write_str(if *b { "TRUE" } else { "FALSE" }),
            Value::Int(i) => write!(f, "{i}"),
            Value::Str(s) => match self.model_value(s) {
                Some(name) => f.write_str(name),
                None => write!(f, "{:?}", s.as_str()),
            },
            Value::Set(xs) => {
                f.write_str("{")?;
                for (i, x) in xs.iter().enumerate() {
                    if i > 0 {
                        f.write_str(", ")?;
                    }
                    self.part(x).fmt(f)?;
                }
                f.write_str("}")
            }
            Value::Variant(tag, payload) => write!(f, "{tag}({})", self.part(payload)),
            Value::Tuple(xs) => {
                f.write_str("<<")?;
                for (i, x) in xs.iter().enumerate() {
                    if i > 0 {
                        f.write_str(", ")?;
                    }
                    self.part(x).fmt(f)?;
                }
                f.write_str(">>")
            }
            Value::Record(fs) => {
                f.write_str("[")?;
                for (i, (k, v)) in fs.iter().enumerate() {
                    if i > 0 {
                        f.write_str(", ")?;
                    }
                    write!(f, "{k} |-> {}", self.part(v))?;
                }
                f.write_str("]")
            }
            // TLC prints a function as `(k1 :> v1 @@ k2 :> v2)`, and one
            // whose domain is all strings as the record it also is
            // (`FcnRcdValue.toString`: `[k1 |-> v1, k2 |-> v2]`). A model
            // value is no string.
            Value::Fun(m) => {
                if m.is_empty() {
                    return f.write_str("<<>>");
                }
                let string =
                    |k: &Value| matches!(k, Value::Str(s) if self.model_value(s).is_none());
                if m.iter().all(|(k, _)| string(k)) {
                    f.write_str("[")?;
                    for (i, (k, v)) in m.iter().enumerate() {
                        if i > 0 {
                            f.write_str(", ")?;
                        }
                        let Value::Str(k) = k else {
                            unreachable!("a domain of all strings, checked just above")
                        };
                        write!(f, "{k} |-> {}", self.part(v))?;
                    }
                    f.write_str("]")
                } else {
                    f.write_str("(")?;
                    for (i, (k, v)) in m.iter().enumerate() {
                        if i > 0 {
                            f.write_str(" @@ ")?;
                        }
                        write!(f, "{} :> {}", self.part(k), self.part(v))?;
                    }
                    f.write_str(")")
                }
            }
        }
    }
}

/// A record's fields, sorted by name: what TLC's `RecordValue` keeps, two
/// arrays of interned names and values.
///
/// Records are small and their field names interned, so a field is found
/// by a scan comparing addresses – no text compared. Ordered, compared and
/// hashed as the sorted `(name, value)` pairs, which is the order a map from
/// names to values has – by the count of fields first, then pair by pair, as
/// TLC orders records.
///
/// # An `EXCEPT` on a shared record is an overlay, not a copy
///
/// A record is kept either flat or as an **overlay**: the record it was
/// taken from, shared, and the fields changed since, which are few. `[s
/// EXCEPT !.a = x]` on a shared `s` shares `s` and notes `a` – one
/// reference count, where a copy paid one per field, each a change to a
/// cache line that every thread of a search holds, the fields of a state's
/// record being what all of its successors share. The clauses of one
/// `EXCEPT` land in the same overlay. One grown to the size of its base, or
/// laid two overlays deep, is flattened into a copy; a record of three
/// fields or fewer is copied at once, the overlay being as large. Whatever
/// its shape, a record is read, ordered, compared and hashed as its
/// fields: an overlay equals the flat record it stands for, and hashes as
/// it does.
#[derive(Clone)]
pub struct Fields(Shape);

/// How many overlays may be laid one on another before the next is
/// flattened.
const OVERLAY_DEPTH: usize = 2;
/// A record with at most this many fields is copied rather than overlaid:
/// the overlay would be as large as the copy.
const OVERLAY_MIN: usize = 3;

#[derive(Clone)]
enum Shape {
    /// The fields, sorted by name, and where to find one of them without a
    /// scan: per bucket of its name's hash, the place of the last field
    /// inserted in it, one more than its index, or 0 for none. A field the
    /// scan has to find after all is found by the scan.
    Flat(Vec<(Name, Value)>, Index),
    /// A shared record and the fields changed over it: keys the base
    /// holds, sorted by name.
    Over {
        base: Arc<Fields>,
        changes: Vec<(Name, Value)>,
    },
}

/// A record's places by bucket of the field's name: eight of them, by the
/// low three bits of the name's hash, so that a record of few fields finds
/// each in one probe, and one of many finds most.
type Index = [u8; 8];

/// The index's bucket of a name.
fn bucket(n: &Name) -> usize {
    (n.hash32() & 7) as usize
}

/// An index of no field.
const NOWHERE: Index = [0; 8];

impl Default for Fields {
    fn default() -> Self {
        Self(Shape::Flat(Vec::new(), NOWHERE))
    }
}

/// A flat record's fields.
#[derive(Clone)]
struct Flat<'a>(std::slice::Iter<'a, (Name, Value)>);

impl<'a> Iterator for Flat<'a> {
    type Item = (&'a Name, &'a Value);

    fn next(&mut self) -> Option<Self::Item> {
        self.0.next().map(|(n, v)| (n, v))
    }

    fn size_hint(&self) -> (usize, Option<usize>) {
        self.0.size_hint()
    }
}

impl ExactSizeIterator for Flat<'_> {}

/// The fields of a record, in name order: a flat record's own, or an
/// overlay's, gathered as references into one row.
#[derive(Clone)]
enum FieldsIter<'a> {
    Flat(Flat<'a>),
    Gathered(std::vec::IntoIter<(&'a Name, &'a Value)>),
}

impl<'a> Iterator for FieldsIter<'a> {
    type Item = (&'a Name, &'a Value);

    fn next(&mut self) -> Option<Self::Item> {
        match self {
            Self::Flat(it) => it.next(),
            Self::Gathered(it) => it.next(),
        }
    }

    fn size_hint(&self) -> (usize, Option<usize>) {
        match self {
            Self::Flat(it) => it.size_hint(),
            Self::Gathered(it) => it.size_hint(),
        }
    }
}

impl ExactSizeIterator for FieldsIter<'_> {}

/// The fields of a record, in name order.
#[derive(Clone)]
pub struct PairsOfRecord<'a>(FieldsIter<'a>);

impl<'a> Iterator for PairsOfRecord<'a> {
    type Item = (&'a Name, &'a Value);

    fn next(&mut self) -> Option<Self::Item> {
        self.0.next()
    }

    fn size_hint(&self) -> (usize, Option<usize>) {
        self.0.size_hint()
    }
}

impl ExactSizeIterator for PairsOfRecord<'_> {}

impl Fields {
    /// No fields.
    #[must_use]
    pub fn new() -> Self {
        Self::default()
    }

    /// The value of field `k`: by the index where it names `k`, by a scan
    /// else, and through the overlays' changes before the base. A loop over
    /// the overlays, which are two deep at most.
    #[must_use]
    pub fn get(&self, k: &Name) -> Option<&Value> {
        let at = bucket(k);
        let mut here = self;
        loop {
            match &here.0 {
                Shape::Flat(fields, index) => {
                    let p = usize::from(index[at]);
                    return fields
                        .get(p.wrapping_sub(1))
                        .filter(|(n, _)| n == k)
                        .or_else(|| fields.iter().find(|(n, _)| n == k))
                        .map(|(_, v)| v);
                }
                Shape::Over { base, changes } => {
                    if let Some((_, v)) = changes.iter().find(|(n, _)| n == k) {
                        return Some(v);
                    }
                    here = base;
                }
            }
        }
    }

    /// Whether there is a field `k`.
    #[must_use]
    pub fn contains_key(&self, k: &Name) -> bool {
        self.get(k).is_some()
    }

    /// Set field `k` to `v`, returning the value it replaces. An overlay
    /// notes the change unless the note would make it as large as its base,
    /// or names a field the base lacks: a copy first then, and the set as a
    /// flat record's is.
    pub fn insert(&mut self, k: Name, v: Value) -> Option<Value> {
        let (key, value) = (k, v);
        loop {
            match &mut self.0 {
                Shape::Flat(fields, index) => {
                    let p = usize::from(index[bucket(&key)]);
                    let found = fields
                        .get(p.wrapping_sub(1))
                        .is_some_and(|(n, _)| *n == key);
                    let hit = if found {
                        Some(p - 1)
                    } else {
                        fields.iter().position(|(n, _)| *n == key)
                    };
                    if let Some(i) = hit {
                        return Some(std::mem::replace(&mut fields[i].1, value));
                    }
                    let at = fields.partition_point(|(n, _)| *n < key);
                    fields.insert(at, (key, value));
                    // The places after the one inserted moved: so does the
                    // index, and the new field is in its bucket.
                    for p in index.iter_mut() {
                        if *p != 0 && *p as usize > at {
                            *p = match *p {
                                255 => 0,
                                p => p + 1,
                            };
                        }
                    }
                    index[bucket(&fields[at].0)] = u8::try_from(at + 1).unwrap_or(0);
                    return None;
                }
                Shape::Over { base, changes } => {
                    if let Some((_, slot)) = changes.iter_mut().find(|(n, _)| *n == key) {
                        return Some(std::mem::replace(slot, value));
                    }
                    if changes.len() + 1 >= base.len() || !base.contains_key(&key) {
                        let flat = self.flattened();
                        *self = flat;
                        continue;
                    }
                    let at = changes.partition_point(|(n, _)| *n < key);
                    changes.insert(at, (key, value));
                    return None;
                }
            }
        }
    }

    /// The record's fields by reference, in name order, appended to
    /// `out`: the base's, then each change in place of the field it names.
    /// References only – no value is cloned or counted.
    fn gather<'a>(&'a self, out: &mut Vec<(&'a Name, &'a Value)>) {
        // The overlays from the base up, then the base's fields and each
        // one's changes in place of the field it names.
        let mut overlays: Vec<&'a Vec<(Name, Value)>> = Vec::new();
        let mut here = self;
        loop {
            match &here.0 {
                Shape::Flat(fields, _) => {
                    out.extend(fields.iter().map(|(n, v)| (n, v)));
                    break;
                }
                Shape::Over { base, changes } => {
                    overlays.push(changes);
                    here = base;
                }
            }
        }
        for changes in overlays.into_iter().rev() {
            for (c, x) in changes {
                // The base holds every field a change names.
                if let Ok(at) = out.binary_search_by(|(n, _)| (*n).cmp(c)) {
                    out[at] = (c, x);
                }
            }
        }
    }

    /// A flat copy of the record.
    fn flattened(&self) -> Self {
        match &self.0 {
            Shape::Flat(..) => self.clone(),
            Shape::Over { .. } => self.iter().map(|(n, v)| (n.clone(), v.clone())).collect(),
        }
    }

    /// The record with `k` set to `v`, over the shared `base`: an overlay,
    /// or a copy where the overlay would be as deep as [`OVERLAY_DEPTH`] or
    /// as large as the copy ([`OVERLAY_MIN`]). The caller has checked that
    /// `base` holds `k`.
    pub(crate) fn over(base: &Arc<Self>, k: Name, v: Value) -> Self {
        if base.len() > OVERLAY_MIN && base.depth() < OVERLAY_DEPTH {
            return Self(Shape::Over {
                base: Arc::clone(base),
                changes: vec![(k, v)],
            });
        }
        let mut out = base.flattened();
        out.insert(k, v);
        out
    }

    /// The `i`th field, in name order. An overlay changes values only – its
    /// changes name fields the base holds – so the `i`th name is the
    /// base's, and only the value is read through the changes.
    fn at(&self, i: usize) -> Option<(&Name, &Value)> {
        // An overlay changes values only – its changes name fields the base
        // holds – so the `i`th name is the base's, and only the value is
        // read through the changes.
        let mut here = self;
        let (n, _) = loop {
            match &here.0 {
                Shape::Flat(fields, _) => break fields.get(i)?,
                Shape::Over { base, .. } => here = base,
            }
        };
        Some((n, self.get(n)?))
    }

    /// How many overlays are laid one on another here.
    fn depth(&self) -> usize {
        let mut here = self;
        let mut depth = 0;
        loop {
            match &here.0 {
                Shape::Flat(..) => return depth,
                Shape::Over { base, .. } => {
                    depth += 1;
                    here = base;
                }
            }
        }
    }

    /// The number of fields.
    #[must_use]
    pub fn len(&self) -> usize {
        let mut here = self;
        loop {
            match &here.0 {
                Shape::Flat(fields, _) => return fields.len(),
                Shape::Over { base, .. } => here = base,
            }
        }
    }

    /// Whether there are none.
    #[must_use]
    pub fn is_empty(&self) -> bool {
        self.len() == 0
    }

    /// The fields, in name order.
    pub fn iter(&self) -> PairsOfRecord<'_> {
        match &self.0 {
            Shape::Flat(fields, _) => PairsOfRecord(FieldsIter::Flat(Flat(fields.iter()))),
            Shape::Over { .. } => {
                let mut refs = Vec::with_capacity(self.len());
                self.gather(&mut refs);
                PairsOfRecord(FieldsIter::Gathered(refs.into_iter()))
            }
        }
    }

    /// The field names, in order.
    pub fn keys(&self) -> impl ExactSizeIterator<Item = &Name> + Clone {
        self.iter().map(|(n, _)| n)
    }

    /// The field values, in name order.
    pub fn values(&self) -> impl ExactSizeIterator<Item = &Value> + Clone {
        self.iter().map(|(_, v)| v)
    }
}

/// A record's base and its changes, where it is an overlay.
fn overlaid(f: &Fields) -> Option<(&Arc<Fields>, &[(Name, Value)])> {
    match &f.0 {
        Shape::Over { base, changes } => Some((base, changes)),
        Shape::Flat(..) => None,
    }
}

/// Equal as the fields they hold, in order: an overlay and the flat record
/// it stands for are one. Two overlays of one base are compared by their
/// changes alone, and an overlay against its own base – `x' = x` after an
/// `EXCEPT` on `x`, the comparison a search makes most – by whether each
/// change wrote what was there.
impl PartialEq for Fields {
    fn eq(&self, other: &Self) -> bool {
        match (overlaid(self), overlaid(other)) {
            (Some((base, changes)), None) if std::ptr::eq(&**base, other) => {
                return changes
                    .iter()
                    .all(|(n, v)| base.get(n).is_some_and(|w| w == v));
            }
            (None, Some((base, changes))) if std::ptr::eq(self, &**base) => {
                return changes
                    .iter()
                    .all(|(n, v)| base.get(n).is_some_and(|w| w == v));
            }
            (Some((a, mine)), Some((b, theirs))) if Arc::ptr_eq(a, b) => {
                // Both sorted by name: a change of one alone holds what the
                // base does, or the records differ.
                let (mut i, mut j) = (0, 0);
                while i < mine.len() && j < theirs.len() {
                    let same = match mine[i].0.cmp(&theirs[j].0) {
                        std::cmp::Ordering::Equal => {
                            i += 1;
                            j += 1;
                            mine[i - 1].1 == theirs[j - 1].1
                        }
                        std::cmp::Ordering::Less => {
                            let same = a.get(&mine[i].0).is_some_and(|w| *w == mine[i].1);
                            i += 1;
                            same
                        }
                        std::cmp::Ordering::Greater => {
                            let same = a.get(&theirs[j].0).is_some_and(|w| *w == theirs[j].1);
                            j += 1;
                            same
                        }
                    };
                    if !same {
                        return false;
                    }
                }
                return mine[i..]
                    .iter()
                    .chain(&theirs[j..])
                    .all(|(n, v)| a.get(n).is_some_and(|w| w == v));
            }
            _ => {}
        }
        self.len() == other.len() && self.iter().eq(other.iter())
    }
}

impl Eq for Fields {}

/// Hashed as the sorted pairs, with the count first: as a flat record is,
/// whichever shape either has.
impl std::hash::Hash for Fields {
    fn hash<H: std::hash::Hasher>(&self, state: &mut H) {
        state.write_usize(self.len());
        for (k, v) in self.iter() {
            k.hash(state);
            v.hash(state);
        }
    }
}

impl PartialOrd for Fields {
    fn partial_cmp(&self, other: &Self) -> Option<std::cmp::Ordering> {
        Some(self.cmp(other))
    }
}

/// By the count of fields first, then pair by pair in name order: TLC's
/// order on records (`RecordValue.compareTo`).
impl Ord for Fields {
    fn cmp(&self, other: &Self) -> std::cmp::Ordering {
        self.len()
            .cmp(&other.len())
            .then_with(|| self.iter().cmp(other.iter()))
    }
}

/// As a map would be built: a later field of the same name replaces an
/// earlier one.
impl FromIterator<(Name, Value)> for Fields {
    fn from_iter<I: IntoIterator<Item = (Name, Value)>>(it: I) -> Self {
        let mut out = Self::new();
        for (k, v) in it {
            out.insert(k, v);
        }
        out
    }
}

impl<'a> IntoIterator for &'a Fields {
    type Item = (&'a Name, &'a Value);
    type IntoIter = PairsOfRecord<'a>;
    fn into_iter(self) -> Self::IntoIter {
        self.iter()
    }
}

impl fmt::Debug for Fields {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_map().entries(self.iter()).finish()
    }
}
/// A set's members, sorted and distinct, in one array: TLC's
/// `SetEnumValue`, normalised.
///
/// A balanced tree allocated a node per few members and chased them on
/// every read; an array is one allocation, read in order, merged in a
/// pass. Membership compares by equality while the set is small – a
/// pointer compare for an interned string, where the tree's search
/// compared text by order – and by binary search beyond. Ordered,
/// compared and hashed as the sorted sequence, the order the tree had – by
/// size first, then member by member, as TLC orders sets.
#[derive(Clone, Default)]
pub struct Members(
    Vec<Value>,
    /// Whether the set was written `a..b` and nothing has been made of it
    /// since: TLC keeps such a set as its bounds and prints it so. No part
    /// of what the set is: equal sets are equal, and hash and sort alike,
    /// however they were written.
    bool,
);

impl PartialEq for Members {
    fn eq(&self, other: &Self) -> bool {
        self.0 == other.0
    }
}

impl Eq for Members {}

impl std::hash::Hash for Members {
    fn hash<H: std::hash::Hasher>(&self, state: &mut H) {
        self.0.hash(state);
    }
}

/// Up to this many members, membership is a scan by equality.
const SCAN: usize = 8;

impl Members {
    /// No members.
    #[must_use]
    pub fn new() -> Self {
        Self::default()
    }

    /// The members of `v`, which may be unsorted and repeat.
    #[must_use]
    pub fn from_vec(mut v: Vec<Value>) -> Self {
        if !v.is_sorted() {
            v.sort_unstable();
        }
        v.dedup();
        Self(v, false)
    }

    /// The integers from `lo` to `hi`, remembered as the interval it is.
    #[must_use]
    pub fn interval(lo: i128, hi: i128) -> Self {
        Self((lo..=hi).map(Value::Int).collect(), true)
    }

    /// The bounds of a set evaluated from `a..b` and not changed since.
    #[must_use]
    pub fn as_interval(&self) -> Option<(i128, i128)> {
        match (self.1, self.0.first(), self.0.last()) {
            (true, Some(Value::Int(lo)), Some(Value::Int(hi))) => Some((*lo, *hi)),
            _ => None,
        }
    }

    fn find(&self, x: &Value) -> Result<usize, usize> {
        if self.0.len() <= SCAN {
            if let Some(i) = self.0.iter().position(|y| y == x) {
                return Ok(i);
            }
            return Err(self.0.partition_point(|y| y < x));
        }
        self.0.binary_search(x)
    }

    /// Whether `x` is a member.
    #[must_use]
    pub fn contains(&self, x: &Value) -> bool {
        if self.0.len() <= SCAN {
            return self.0.iter().any(|y| y == x);
        }
        self.0.binary_search(x).is_ok()
    }

    /// Add `x`; whether it was not a member.
    pub fn insert(&mut self, x: Value) -> bool {
        match self.find(&x) {
            Ok(_) => false,
            Err(at) => {
                self.0.insert(at, x);
                self.1 = false;
                true
            }
        }
    }

    /// Take `x` out; whether it was a member.
    pub fn remove(&mut self, x: &Value) -> bool {
        match self.find(x) {
            Ok(at) => {
                self.0.remove(at);
                self.1 = false;
                true
            }
            Err(_) => false,
        }
    }

    /// The number of members.
    #[must_use]
    pub fn len(&self) -> usize {
        self.0.len()
    }

    /// Whether there are none.
    #[must_use]
    pub fn is_empty(&self) -> bool {
        self.0.is_empty()
    }

    /// The members, in order.
    pub fn iter(&self) -> std::slice::Iter<'_, Value> {
        self.0.iter()
    }

    /// The least member.
    #[must_use]
    pub fn first(&self) -> Option<&Value> {
        self.0.first()
    }

    /// The greatest member.
    #[must_use]
    pub fn last(&self) -> Option<&Value> {
        self.0.last()
    }

    /// The members as a sorted slice.
    #[must_use]
    pub fn as_slice(&self) -> &[Value] {
        &self.0
    }

    /// `self \cup other`, merged.
    #[must_use]
    pub fn union(&self, other: &Self) -> Self {
        let (a, b) = (&self.0, &other.0);
        let mut out = Vec::with_capacity(a.len() + b.len());
        let (mut i, mut j) = (0, 0);
        while i < a.len() && j < b.len() {
            match a[i].cmp(&b[j]) {
                std::cmp::Ordering::Less => {
                    out.push(a[i].clone());
                    i += 1;
                }
                std::cmp::Ordering::Greater => {
                    out.push(b[j].clone());
                    j += 1;
                }
                std::cmp::Ordering::Equal => {
                    out.push(a[i].clone());
                    i += 1;
                    j += 1;
                }
            }
        }
        out.extend_from_slice(&a[i..]);
        out.extend_from_slice(&b[j..]);
        Self(out, false)
    }

    /// `self \cap other`, merged.
    #[must_use]
    pub fn intersection(&self, other: &Self) -> Self {
        let (a, b) = (&self.0, &other.0);
        let mut out = Vec::with_capacity(a.len().min(b.len()));
        let (mut i, mut j) = (0, 0);
        while i < a.len() && j < b.len() {
            match a[i].cmp(&b[j]) {
                std::cmp::Ordering::Less => i += 1,
                std::cmp::Ordering::Greater => j += 1,
                std::cmp::Ordering::Equal => {
                    out.push(a[i].clone());
                    i += 1;
                    j += 1;
                }
            }
        }
        Self(out, false)
    }

    /// `self \ other`, merged.
    #[must_use]
    pub fn difference(&self, other: &Self) -> Self {
        let (a, b) = (&self.0, &other.0);
        let mut out = Vec::with_capacity(a.len());
        let (mut i, mut j) = (0, 0);
        while i < a.len() {
            if j >= b.len() {
                out.extend_from_slice(&a[i..]);
                break;
            }
            match a[i].cmp(&b[j]) {
                std::cmp::Ordering::Less => {
                    out.push(a[i].clone());
                    i += 1;
                }
                std::cmp::Ordering::Greater => j += 1,
                std::cmp::Ordering::Equal => {
                    i += 1;
                    j += 1;
                }
            }
        }
        Self(out, false)
    }

    /// Whether every member is one of `other`'s.
    #[must_use]
    pub fn is_subset(&self, other: &Self) -> bool {
        if self.0.len() > other.0.len() {
            return false;
        }
        let (a, b) = (&self.0, &other.0);
        let mut j = 0;
        for x in a {
            loop {
                if j >= b.len() {
                    return false;
                }
                match b[j].cmp(x) {
                    std::cmp::Ordering::Less => j += 1,
                    std::cmp::Ordering::Equal => {
                        j += 1;
                        break;
                    }
                    std::cmp::Ordering::Greater => return false,
                }
            }
        }
        true
    }

    /// Whether `other` is a subset of this.
    #[must_use]
    pub fn is_superset(&self, other: &Self) -> bool {
        other.is_subset(self)
    }
}

impl PartialOrd for Members {
    fn partial_cmp(&self, other: &Self) -> Option<std::cmp::Ordering> {
        Some(self.cmp(other))
    }
}

/// By size first, then member by member: TLC's order on sets
/// (`SetEnumValue.compareTo`), which a set's members are sorted by.
impl Ord for Members {
    fn cmp(&self, other: &Self) -> std::cmp::Ordering {
        self.0
            .len()
            .cmp(&other.0.len())
            .then_with(|| self.0.cmp(&other.0))
    }
}

impl FromIterator<Value> for Members {
    fn from_iter<I: IntoIterator<Item = Value>>(it: I) -> Self {
        Self::from_vec(it.into_iter().collect())
    }
}

impl<'a> IntoIterator for &'a Members {
    type Item = &'a Value;
    type IntoIter = std::slice::Iter<'a, Value>;
    fn into_iter(self) -> Self::IntoIter {
        self.0.iter()
    }
}

impl IntoIterator for Members {
    type Item = Value;
    type IntoIter = std::vec::IntoIter<Value>;
    fn into_iter(self) -> Self::IntoIter {
        self.0.into_iter()
    }
}

impl fmt::Debug for Members {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_set().entries(self.0.iter()).finish()
    }
}

/// A function's pairs, sorted by key, in one array: TLC's `FcnRcdValue`.
///
/// As [`Members`]: one allocation, a copy (an `EXCEPT` on a shared
/// function) one more, and a key found by equality while the function is
/// small – a pointer compare for a string key – by binary search beyond.
/// Ordered, compared and hashed as the sorted pairs, the order a map from
/// keys to values has – by the size of the domain first, then pair by pair,
/// as TLC orders functions.
#[derive(Clone, Default, PartialEq, Eq, Hash)]
pub struct Pairs(Vec<(Value, Value)>);

impl Pairs {
    fn find(&self, k: &Value) -> Result<usize, usize> {
        if self.0.len() <= SCAN {
            if let Some(i) = self.0.iter().position(|(x, _)| x == k) {
                return Ok(i);
            }
            return Err(self.0.partition_point(|(x, _)| x < k));
        }
        self.0.binary_search_by(|(x, _)| x.cmp(k))
    }

    /// The value at `k`.
    #[must_use]
    pub fn get(&self, k: &Value) -> Option<&Value> {
        if self.0.len() <= SCAN {
            return self.0.iter().find(|(x, _)| x == k).map(|(_, v)| v);
        }
        self.find(k).ok().map(|i| &self.0[i].1)
    }

    /// The value at the string `k`: a search reads a function of strings at
    /// every `f["key"]`, and a key compared by its name and not as a value
    /// is most of that read saved.
    #[must_use]
    pub fn get_str(&self, k: &Name) -> Option<&Value> {
        if self.0.len() <= SCAN {
            return self
                .0
                .iter()
                .find(|(x, _)| matches!(x, Value::Str(s) if s == k))
                .map(|(_, v)| v);
        }
        self.get(&Value::Str(k.clone()))
    }

    /// The value at the integer `k`, as [`Self::get_str`] reads a string.
    #[must_use]
    pub fn get_int(&self, k: i128) -> Option<&Value> {
        if self.0.len() <= SCAN {
            return self
                .0
                .iter()
                .find(|(x, _)| matches!(x, Value::Int(i) if *i == k))
                .map(|(_, v)| v);
        }
        self.get(&Value::Int(k))
    }

    /// Whether `k` is in the domain.
    #[must_use]
    pub fn contains_key(&self, k: &Value) -> bool {
        self.get(k).is_some()
    }

    /// Map `k` to `v`, returning the value it replaces.
    pub fn insert(&mut self, k: Value, v: Value) -> Option<Value> {
        match self.find(&k) {
            Ok(i) => Some(std::mem::replace(&mut self.0[i].1, v)),
            Err(at) => {
                self.0.insert(at, (k, v));
                None
            }
        }
    }

    /// The size of the domain.
    #[must_use]
    pub fn len(&self) -> usize {
        self.0.len()
    }

    /// Whether the domain is empty.
    #[must_use]
    pub fn is_empty(&self) -> bool {
        self.0.is_empty()
    }

    /// The pairs, in key order.
    pub fn iter(
        &self,
    ) -> impl DoubleEndedIterator<Item = (&Value, &Value)> + ExactSizeIterator + Clone {
        self.0.iter().map(|(k, v)| (k, v))
    }

    /// The domain, in order.
    pub fn keys(&self) -> impl DoubleEndedIterator<Item = &Value> + ExactSizeIterator + Clone {
        self.0.iter().map(|(k, _)| k)
    }

    /// The values, in key order.
    pub fn values(&self) -> impl DoubleEndedIterator<Item = &Value> + ExactSizeIterator + Clone {
        self.0.iter().map(|(_, v)| v)
    }

    /// The pairs as a map.
    #[must_use]
    pub fn to_map(&self) -> BTreeMap<Value, Value> {
        self.0.iter().cloned().collect()
    }
}

impl PartialOrd for Pairs {
    fn partial_cmp(&self, other: &Self) -> Option<std::cmp::Ordering> {
        Some(self.cmp(other))
    }
}

/// By the size of the domain first, then pair by pair in key order: TLC's
/// order on functions (`FcnRcdValue.compareTo`).
impl Ord for Pairs {
    fn cmp(&self, other: &Self) -> std::cmp::Ordering {
        self.0
            .len()
            .cmp(&other.0.len())
            .then_with(|| self.0.cmp(&other.0))
    }
}

impl<'a> IntoIterator for &'a Pairs {
    type Item = (&'a Value, &'a Value);
    type IntoIter = std::iter::Map<
        std::slice::Iter<'a, (Value, Value)>,
        fn(&'a (Value, Value)) -> (&'a Value, &'a Value),
    >;
    fn into_iter(self) -> Self::IntoIter {
        self.0.iter().map(|(k, v)| (k, v))
    }
}

impl fmt::Debug for Pairs {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_map().entries(self.iter()).finish()
    }
}

#[cfg(test)]
mod overlay_tests {
    use super::{Fields, Shape, Value};
    use crate::kera::Name;
    use std::collections::hash_map::DefaultHasher;
    use std::hash::{Hash, Hasher};
    use std::sync::Arc;

    fn record(pairs: &[(&str, i128)]) -> Value {
        Value::record(
            pairs
                .iter()
                .map(|(k, v)| (Name::from(*k), Value::Int(*v)))
                .collect(),
        )
    }

    fn hash(v: &Value) -> u64 {
        let mut h = DefaultHasher::new();
        v.hash(&mut h);
        h.finish()
    }

    /// `[base EXCEPT !.k = v]` on a record another holder keeps.
    fn over(base: &Value, k: &str, v: i128) -> Value {
        let Value::Record(fs) = base else {
            panic!("a record")
        };
        Value::Record(Arc::new(Fields::over(fs, Name::from(k), Value::Int(v))))
    }

    fn shape(v: &Value) -> String {
        let Value::Record(fs) = v else {
            panic!("a record")
        };
        match &fs.0 {
            Shape::Flat(..) => "flat".to_string(),
            Shape::Over { base, changes } => format!("over {} ({})", base.depth(), changes.len()),
        }
    }

    #[test]
    fn an_except_on_a_shared_record_keeps_the_base_and_equals_the_copy() {
        let base = record(&[("a", 1), ("b", 2), ("c", 3), ("d", 4)]);
        let r = over(&base, "a", 10);
        assert_eq!(
            shape(&r),
            "over 0 (1)",
            "the base is kept, the one change noted"
        );
        if let Value::Record(fs) = &r
            && let Shape::Over { base: kept, .. } = &fs.0
        {
            assert!(Arc::ptr_eq(
                kept,
                match &base {
                    Value::Record(fs) => fs,
                    _ => unreachable!(),
                }
            ));
        }
        let flat = record(&[("a", 10), ("b", 2), ("c", 3), ("d", 4)]);
        assert_eq!(r, flat, "an overlay equals the flat record it stands for");
        assert_eq!(hash(&r), hash(&flat), "and hashes as it does");
        assert_eq!(r.cmp(&flat), std::cmp::Ordering::Equal);
        assert_ne!(r, base);
        assert_eq!(r.to_string(), flat.to_string());
        assert_eq!(format!("{r:?}"), format!("{flat:?}"));
        assert_eq!(Value::function_entries(&r), Value::function_entries(&flat));
        let Value::Record(fs) = &r else {
            panic!("a record")
        };
        assert_eq!(fs.len(), 4);
        assert_eq!(fs.get(&Name::from("a")), Some(&Value::Int(10)));
        assert_eq!(fs.get(&Name::from("c")), Some(&Value::Int(3)));
        assert_eq!(fs.at(1), Some((&Name::from("b"), &Value::Int(2))));
        let seen: Vec<(String, i128)> = fs
            .iter()
            .map(|(n, v)| match v {
                Value::Int(i) => (n.to_string(), *i),
                _ => unreachable!(),
            })
            .collect();
        assert_eq!(
            seen,
            vec![
                ("a".to_string(), 10),
                ("b".into(), 2),
                ("c".into(), 3),
                ("d".into(), 4)
            ]
        );
        let keys: Vec<String> = fs.keys().map(ToString::to_string).collect();
        assert_eq!(keys, ["a", "b", "c", "d"]);
    }

    #[test]
    fn a_second_clause_lands_in_the_overlay_and_the_one_beyond_the_depth_flattens() {
        let base = record(&[("a", 1), ("b", 2), ("c", 3), ("d", 4)]);
        // Fresh from the `EXCEPT`, the overlay is this test's alone: the
        // next clause of the same `EXCEPT` lands in it, in place.
        let mut twice = over(&base, "a", 10);
        assert_eq!(shape(&twice), "over 0 (1)");
        if let Value::Record(fs) = &mut twice {
            Arc::get_mut(fs)
                .expect("unique")
                .insert(Name::from("b"), Value::Int(20));
        }
        assert_eq!(shape(&twice), "over 0 (2)");
        assert_eq!(twice, record(&[("a", 10), ("b", 20), ("c", 3), ("d", 4)]));
        // Shared from here on, as a state's record is, and changed once more
        // per step: this record is one overlay deep already, so the next
        // step is laid on it (two deep), the one after that flattens, and
        // the one after that is an overlay again.
        let held = twice.clone();
        let mut now = twice;
        let mut shapes = Vec::new();
        for (i, k) in ["c", "d", "b"].iter().enumerate() {
            now = over(&now, k, 30 + i as i128);
            shapes.push(now.depth_of());
        }
        assert!(matches!(&held, Value::Record(_)));
        assert_eq!(shapes, ["over 1 (1)", "flat", "over 0 (1)"]);
        assert_eq!(now, record(&[("a", 10), ("b", 32), ("c", 30), ("d", 31)]));
    }

    #[test]
    fn an_overlay_grown_to_its_base_is_flattened_and_a_new_field_flattens_too() {
        let base = record(&[("a", 1), ("b", 2), ("c", 3), ("d", 4)]);
        let r = over(&base, "a", 10);
        let mut r = r;
        for (k, v) in [("b", 20), ("c", 30)] {
            if let Value::Record(fs) = &mut r {
                Arc::get_mut(fs)
                    .expect("unique")
                    .insert(Name::from(k), Value::Int(v));
            }
        }
        assert_eq!(r.depth_of(), "over 0 (3)", "three changes of four fields");
        if let Value::Record(fs) = &mut r {
            Arc::get_mut(fs)
                .expect("unique")
                .insert(Name::from("d"), Value::Int(40));
        }
        assert_eq!(r.depth_of(), "flat", "the fourth would be the copy");
        assert_eq!(r, record(&[("a", 10), ("b", 20), ("c", 30), ("d", 40)]));
        // A record of three fields is copied, not overlaid: the overlay
        // would be as large.
        let small = record(&[("a", 1), ("b", 2), ("c", 3)]);
        assert_eq!(over(&small, "a", 10).depth_of(), "flat");
        // A field the base lacks, set on an overlay: flattened, then added.
        let r = over(&base, "a", 10);
        let mut r = r;
        if let Value::Record(fs) = &mut r {
            Arc::get_mut(fs)
                .expect("unique")
                .insert(Name::from("e"), Value::Int(5));
        }
        assert_eq!(r.depth_of(), "flat");
        assert_eq!(r.len_of(), 5);
        assert_eq!(
            r,
            record(&[("a", 10), ("b", 2), ("c", 3), ("d", 4), ("e", 5)])
        );
    }

    impl Value {
        fn depth_of(&self) -> String {
            shape(self)
        }

        fn len_of(&self) -> usize {
            match self {
                Value::Record(fs) => fs.len(),
                _ => unreachable!(),
            }
        }
    }

    /// Two overlays of one base are equal as their changes make them so –
    /// a change of one alone holds what the base does – and an overlay
    /// against its own base, `x' = x` after an `EXCEPT` on `x`, by whether
    /// each change wrote what was there. Each way, as the flat records they
    /// stand for compare.
    #[test]
    fn overlays_of_one_base_compare_by_their_changes() {
        let base = record(&[("a", 1), ("b", 2), ("c", 3), ("d", 4)]);
        assert_eq!(over(&base, "a", 10), over(&base, "a", 10));
        assert_ne!(over(&base, "a", 10), over(&base, "a", 11));
        assert_ne!(over(&base, "a", 10), over(&base, "b", 20));
        // A change writing what was there: the base itself, and an overlay
        // writing another field's own value.
        assert_eq!(over(&base, "c", 3), base);
        assert_eq!(over(&base, "c", 3), over(&base, "d", 4));
        assert_ne!(over(&base, "c", 3), over(&base, "d", 5));
        assert_ne!(over(&base, "c", 30), base);
        // The same by the flat records: what the fast ways answer is what
        // the records say.
        assert_eq!(
            over(&base, "a", 10),
            record(&[("a", 10), ("b", 2), ("c", 3), ("d", 4)])
        );
        assert_eq!(
            over(&base, "a", 1),
            record(&[("a", 1), ("b", 2), ("c", 3), ("d", 4)])
        );
    }

    /// A flat record finds each field after insertions moved the ones after
    /// it: by the index where the index names the field, by the scan else.
    #[test]
    fn a_flat_record_finds_its_fields_after_insertions() {
        let pairs = [
            ("m", 1),
            ("a", 2),
            ("z", 3),
            ("b", 4),
            ("y", 5),
            ("n", 6),
            ("c", 7),
            ("x", 8),
            ("o", 9),
        ];
        let mut fs = Fields::new();
        for (k, v) in pairs {
            fs.insert(Name::from(k), Value::Int(v));
        }
        for (k, v) in pairs {
            assert_eq!(fs.get(&Name::from(k)), Some(&Value::Int(v)), "{k}");
        }
        assert_eq!(fs.get(&Name::from("q")), None);
        fs.insert(Name::from("m"), Value::Int(90));
        assert_eq!(fs.get(&Name::from("m")), Some(&Value::Int(90)));
        assert_eq!(fs.get(&Name::from("n")), Some(&Value::Int(6)));
        // In order, as inserted: sorted by name.
        let names: Vec<String> = fs.keys().map(|n| n.to_string()).collect();
        assert_eq!(names, ["a", "b", "c", "m", "n", "o", "x", "y", "z"]);
    }
}

#[cfg(test)]
mod pairs_tests {
    use crate::kera::Name;
    use crate::value::Value;

    /// A function of strings and one of integers are read by a key's name or
    /// number, by a scan when small and by the order beyond: as by the key
    /// as a value, which another kind of key is.
    #[test]
    fn a_function_is_read_by_its_key() {
        let strings = Value::fun(
            [
                (Value::str("b"), Value::Int(1)),
                (Value::str("a"), Value::Int(2)),
            ]
            .into_iter()
            .collect(),
        );
        let Value::Fun(p) = &strings else {
            panic!("a function of strings")
        };
        assert_eq!(p.get_str(&Name::from("a")), Some(&Value::Int(2)));
        assert_eq!(p.get_str(&Name::from("c")), None);
        assert_eq!(p.get_int(1), None);
        assert_eq!(p.get(&Value::str("b")), Some(&Value::Int(1)));

        let ints = Value::fun(
            (0..20)
                .map(|i| (Value::Int(i), Value::Int(i * 10)))
                .collect(),
        );
        let Value::Fun(p) = &ints else {
            panic!("a function on 0..19: not a tuple")
        };
        for i in 0..20 {
            assert_eq!(p.get_int(i), Some(&Value::Int(i * 10)));
        }
        assert_eq!(p.get_int(20), None);
        assert_eq!(p.get_int(-1), None);
        assert_eq!(p.get_str(&Name::from("a")), None);
        assert_eq!(p.get(&Value::Int(7)), Some(&Value::Int(70)));
    }
}
