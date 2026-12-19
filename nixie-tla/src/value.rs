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
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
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
        Value::Record(fs) => {
            let (k, v) = &fs.0[i];
            (Value::Str(k.clone()), v)
        }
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

impl PartialOrd for Value {
    fn partial_cmp(&self, other: &Self) -> Option<std::cmp::Ordering> {
        Some(self.cmp(other))
    }
}

impl Ord for Value {
    /// TLC's order within a kind (see the type's documentation); the kind
    /// itself across kinds. Two functions of different spellings that read
    /// alike are ordered by their kind, since [`PartialEq`] finds them
    /// different and `Ord` must agree with it.
    fn cmp(&self, other: &Self) -> std::cmp::Ordering {
        use Value::*;
        match (self, other) {
            (Bool(a), Bool(b)) => a.cmp(b),
            (Int(a), Int(b)) => a.cmp(b),
            (Str(a), Str(b)) => a.cmp(b),
            (Set(a), Set(b)) => a.cmp(b),
            (Variant(at, a), Variant(bt, b)) => at.cmp(bt).then_with(|| a.cmp(b)),
            (Tuple(_) | Record(_) | Fun(_), Tuple(_) | Record(_) | Fun(_)) => {
                cmp_functions(self, other).then_with(|| kind_rank(self).cmp(&kind_rank(other)))
            }
            _ => kind_rank(self).cmp(&kind_rank(other)),
        }
    }
}
// A value crosses a thread: the explicit-state search's threads hand a
// successor's values to the table that keeps them. A `Rc` in here, or a
// name interned per thread, would fail here at compile time.
const _: () = {
    const fn shared<T: Send + Sync>() {}
    shared::<Value>();
    shared::<Members>();
    shared::<Pairs>();
    shared::<Fields>();
    shared::<Name>();
};

impl fmt::Display for Value {
    /// Print as TLC does, so that a differential comparison can be textual.
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Bool(b) => f.write_str(if *b { "TRUE" } else { "FALSE" }),
            Self::Int(i) => write!(f, "{i}"),
            Self::Str(s) => write!(f, "{:?}", s.as_str()),
            Self::Set(xs) => {
                f.write_str("{")?;
                for (i, x) in xs.iter().enumerate() {
                    if i > 0 {
                        f.write_str(", ")?;
                    }
                    write!(f, "{x}")?;
                }
                f.write_str("}")
            }
            Self::Variant(tag, payload) => write!(f, "{tag}({payload})"),
            Self::Tuple(xs) => {
                f.write_str("<<")?;
                for (i, x) in xs.iter().enumerate() {
                    if i > 0 {
                        f.write_str(", ")?;
                    }
                    write!(f, "{x}")?;
                }
                f.write_str(">>")
            }
            Self::Record(fs) => {
                f.write_str("[")?;
                for (i, (k, v)) in fs.iter().enumerate() {
                    if i > 0 {
                        f.write_str(", ")?;
                    }
                    write!(f, "{k} |-> {v}")?;
                }
                f.write_str("]")
            }
            // TLC prints a function as `(k1 :> v1 @@ k2 :> v2)`, and one
            // whose domain is all strings as the record it also is
            // (`FcnRcdValue.toString`: `[k1 |-> v1, k2 |-> v2]`).
            Self::Fun(m) => {
                if m.is_empty() {
                    return f.write_str("<<>>");
                }
                if m.iter().all(|(k, _)| matches!(k, Self::Str(_))) {
                    f.write_str("[")?;
                    for (i, (k, v)) in m.iter().enumerate() {
                        if i > 0 {
                            f.write_str(", ")?;
                        }
                        let Self::Str(k) = k else {
                            unreachable!("a domain of all strings, checked just above")
                        };
                        write!(f, "{k} |-> {v}")?;
                    }
                    f.write_str("]")
                } else {
                    f.write_str("(")?;
                    for (i, (k, v)) in m.iter().enumerate() {
                        if i > 0 {
                            f.write_str(" @@ ")?;
                        }
                        write!(f, "{k} :> {v}")?;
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
/// by a scan comparing addresses – no text compared – and a copy (an
/// `EXCEPT` on a shared record) is one allocation and a reference count per
/// field. Ordered, compared and hashed as the sorted `(name, value)` pairs,
/// which is the order a map from names to values has – by the count of fields
/// first, then pair by pair, as TLC orders records.
#[derive(Clone, Default, PartialEq, Eq, Hash)]
pub struct Fields(Vec<(Name, Value)>);

impl Fields {
    /// No fields.
    #[must_use]
    pub fn new() -> Self {
        Self::default()
    }

    /// The value of field `k`.
    #[must_use]
    pub fn get(&self, k: &Name) -> Option<&Value> {
        self.0.iter().find(|(n, _)| n == k).map(|(_, v)| v)
    }

    /// Whether there is a field `k`.
    #[must_use]
    pub fn contains_key(&self, k: &Name) -> bool {
        self.0.iter().any(|(n, _)| n == k)
    }

    /// Set field `k` to `v`, returning the value it replaces.
    pub fn insert(&mut self, k: Name, v: Value) -> Option<Value> {
        if let Some((_, slot)) = self.0.iter_mut().find(|(n, _)| *n == k) {
            return Some(std::mem::replace(slot, v));
        }
        let at = self.0.partition_point(|(n, _)| *n < k);
        self.0.insert(at, (k, v));
        None
    }

    /// The number of fields.
    #[must_use]
    pub fn len(&self) -> usize {
        self.0.len()
    }

    /// Whether there are none.
    #[must_use]
    pub fn is_empty(&self) -> bool {
        self.0.is_empty()
    }

    /// The fields, in name order.
    pub fn iter(&self) -> impl ExactSizeIterator<Item = (&Name, &Value)> + Clone {
        self.0.iter().map(|(n, v)| (n, v))
    }

    /// The field names, in order.
    pub fn keys(&self) -> impl ExactSizeIterator<Item = &Name> + Clone {
        self.0.iter().map(|(n, _)| n)
    }

    /// The field values, in name order.
    pub fn values(&self) -> impl ExactSizeIterator<Item = &Value> + Clone {
        self.0.iter().map(|(_, v)| v)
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
        self.0
            .len()
            .cmp(&other.0.len())
            .then_with(|| self.0.cmp(&other.0))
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
    type IntoIter = std::iter::Map<
        std::slice::Iter<'a, (Name, Value)>,
        fn(&'a (Name, Value)) -> (&'a Name, &'a Value),
    >;
    fn into_iter(self) -> Self::IntoIter {
        self.0.iter().map(|(n, v)| (n, v))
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
#[derive(Clone, Default, PartialEq, Eq, Hash)]
pub struct Members(Vec<Value>);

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
        Self(v)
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
                true
            }
        }
    }

    /// Take `x` out; whether it was a member.
    pub fn remove(&mut self, x: &Value) -> bool {
        match self.find(x) {
            Ok(at) => {
                self.0.remove(at);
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
        Self(out)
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
        Self(out)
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
        Self(out)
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
