//! What a search of millions of states is kept in: flat arrays, and tables
//! of indices into them.
//!
//! A state is a row of value indices ([`Rows`]), four bytes a variable, and
//! what is found *by* a row – the state itself ([`StateIndex`]), an
//! invariant's verdict on the row's projection ([`Projections`]) – is found
//! through a table of state numbers that reads its keys back off the rows.
//! A table that owned its keys kept every row again, behind a pointer, a
//! length and two counts; one per invariant kept most of a row again for
//! each of them. The graph's lists and marks are the same: one array and
//! where each list of it starts ([`Lists`]), a bit per mark ([`Bits`]).

use hashbrown::HashTable;
use nixie_tla::Value;
use nixie_tla::eval::BuildHasher;
use nixie_tla::memo::Ident;
use std::hash::{BuildHasher as _, Hasher};

/// Rows of one width, by number.
///
/// Kept in chunks, so that a search that grows does not copy what it has
/// found, nor hold it twice while it does. The first chunk grows as a
/// vector does: a small search is as small as its rows.
#[derive(Debug, Default)]
pub(crate) struct Rows {
    width: usize,
    len: usize,
    chunks: Vec<Vec<u32>>,
}

/// Rows per chunk, as a shift.
const ROW_SHIFT: usize = 12;

impl Rows {
    pub(crate) fn new(width: usize) -> Self {
        Self {
            width,
            len: 0,
            chunks: Vec::new(),
        }
    }

    pub(crate) fn len(&self) -> usize {
        self.len
    }

    pub(crate) fn push(&mut self, row: &[u32]) {
        debug_assert_eq!(row.len(), self.width, "a row of another width");
        if self.len >> ROW_SHIFT == self.chunks.len() {
            self.chunks.push(if self.chunks.is_empty() {
                Vec::new()
            } else {
                Vec::with_capacity(self.width << ROW_SHIFT)
            });
        }
        self.chunks[self.len >> ROW_SHIFT].extend_from_slice(row);
        self.len += 1;
    }

    /// Row `i`, which must be there.
    pub(crate) fn row(&self, i: usize) -> &[u32] {
        let at = (i & ((1 << ROW_SHIFT) - 1)) * self.width;
        &self.chunks[i >> ROW_SHIFT][at..at + self.width]
    }
}

fn hash_row(row: &[u32]) -> u64 {
    BuildHasher::default().hash_one(row)
}

/// The states by their rows: the numbers alone, each row read back off the
/// [`Rows`] the states are kept in.
#[derive(Debug, Default)]
pub(crate) struct StateIndex(HashTable<u32>);

impl StateIndex {
    pub(crate) fn find(&self, rows: &Rows, row: &[u32]) -> Option<u32> {
        self.0
            .find(hash_row(row), |&i| rows.row(i as usize) == row)
            .copied()
    }

    /// Number `i`, whose row `rows` holds and no number here has.
    pub(crate) fn insert(&mut self, rows: &Rows, i: u32) {
        self.0
            .insert_unique(hash_row(rows.row(i as usize)), i, |&j| {
                hash_row(rows.row(j as usize))
            });
    }
}

/// The candidates of one thread in one layer: their rows, end to end, and
/// where each was found. Freed with the layer.
#[derive(Default)]
pub(crate) struct Candidates {
    width: usize,
    rows: Vec<u32>,
    /// Per candidate: the state of the layer it was found from, and which
    /// of that state's successors it is.
    pub(crate) at: Vec<(u32, u32)>,
    index: HashTable<u32>,
}

/// Row `i` of rows of `width` laid end to end.
fn flat(rows: &[u32], width: usize, i: u32) -> &[u32] {
    &rows[i as usize * width..][..width]
}

impl Candidates {
    pub(crate) fn new(width: usize) -> Self {
        Self {
            width,
            ..Self::default()
        }
    }

    pub(crate) fn row(&self, i: u32) -> &[u32] {
        flat(&self.rows, self.width, i)
    }

    pub(crate) fn find(&self, row: &[u32]) -> Option<u32> {
        self.index
            .find(hash_row(row), |&i| self.row(i) == row)
            .copied()
    }

    /// Offer `row`, which no candidate here has.
    pub(crate) fn push(&mut self, i: u32, row: &[u32], at: (u32, u32)) {
        self.rows.extend_from_slice(row);
        self.at.push(at);
        let (rows, width) = (&self.rows, self.width);
        self.index
            .insert_unique(hash_row(row), i, |&j| hash_row(flat(rows, width, j)));
    }

    /// Every row's entries, each with its variable's position, to be
    /// spelled over other tables. The rows are not found by afterwards.
    pub(crate) fn respell(&mut self, mut f: impl FnMut(usize, &mut u32)) {
        self.index = HashTable::new();
        if self.width == 0 {
            return;
        }
        for row in self.rows.chunks_exact_mut(self.width) {
            for (v, x) in row.iter_mut().enumerate() {
                f(v, x);
            }
        }
    }
}

/// The hash of rows' values at `pos`, one row after another.
fn hash_at<const N: usize>(rows: [&[u32]; N], pos: &[usize]) -> u64 {
    let mut h = BuildHasher::default().build_hasher();
    for row in rows {
        for &p in pos {
            h.write_u32(row[p]);
        }
    }
    h.finish()
}

fn same_at(a: &[u32], b: &[u32], pos: &[usize]) -> bool {
    pos.iter().all(|&p| a[p] == b[p])
}

/// The rows whose projection onto some positions was seen, one number per
/// projection: the first row that had it, wherever the caller keeps rows.
#[derive(Debug, Default)]
pub(crate) struct Projections(HashTable<u32>);

impl Projections {
    /// Whether a row that agrees with `row` at `pos` was kept.
    pub(crate) fn holds<'r>(
        &self,
        row: &[u32],
        pos: &[usize],
        rows: impl Fn(u32) -> &'r [u32],
    ) -> bool {
        self.0
            .find(hash_at([row], pos), |&i| same_at(rows(i), row, pos))
            .is_some()
    }

    /// Keep row `i`, whose projection is not kept.
    pub(crate) fn keep<'r>(&mut self, i: u32, pos: &[usize], rows: impl Fn(u32) -> &'r [u32]) {
        self.0
            .insert_unique(hash_at([rows(i)], pos), i, |&j| hash_at([rows(j)], pos));
    }
}

/// As [`Projections`], of the steps between two rows: each kept as the
/// caller's name `S` for it.
pub(crate) struct Steps<S>(HashTable<S>);

impl<S> Default for Steps<S> {
    fn default() -> Self {
        Self(HashTable::new())
    }
}

impl<S: Copy> Steps<S> {
    /// Whether a step that agrees with `step` at `pos`, in both its states,
    /// was kept.
    pub(crate) fn holds<'r>(
        &self,
        step: S,
        pos: &[usize],
        rows: impl Fn(S) -> [&'r [u32]; 2],
    ) -> bool {
        let [a, b] = rows(step);
        self.0
            .find(hash_at([a, b], pos), |&k| {
                let [c, d] = rows(k);
                same_at(a, c, pos) && same_at(b, d, pos)
            })
            .is_some()
    }

    /// Keep `step`, whose projection is not kept.
    pub(crate) fn keep<'r>(&mut self, step: S, pos: &[usize], rows: impl Fn(S) -> [&'r [u32]; 2]) {
        self.0
            .insert_unique(hash_at(rows(step), pos), step, |&k| hash_at(rows(k), pos));
    }
}

/// The hash a value is found by, in 32 bits: what a table keeps of it, so
/// that growing hashes no value again.
pub(crate) fn hash_value(v: &Value) -> u32 {
    let h = BuildHasher::default().hash_one(v);
    (h ^ (h >> 32)) as u32
}

/// The table reads a hash at both its ends: the 32 bits at each.
fn spread(h: u32) -> u64 {
    u64::from(h) << 32 | u64::from(h)
}

fn hash_ident(id: &Ident) -> u64 {
    BuildHasher::default().hash_one(id)
}

/// Distinct values, each held once and found by what it is.
#[derive(Default)]
pub(crate) struct Values {
    values: Vec<Value>,
    index: HashTable<(u32, u32)>,
}

impl Values {
    pub(crate) fn len(&self) -> usize {
        self.values.len()
    }

    pub(crate) fn get(&self, i: u32) -> &Value {
        &self.values[i as usize]
    }

    /// `v`, whose hash is `h` ([`hash_value`]).
    pub(crate) fn find(&self, v: &Value, h: u32) -> Option<u32> {
        self.index
            .find(spread(h), |&(k, i)| k == h && self.values[i as usize] == *v)
            .map(|&(_, i)| i)
    }

    /// Hold `v`, of hash `h`, which is not held, as number `i`: the count.
    pub(crate) fn push(&mut self, v: Value, h: u32, i: u32) {
        self.values.push(v);
        self.index
            .insert_unique(spread(h), (h, i), |&(k, _)| spread(k));
    }

    /// Each value's hash and number, in no order.
    pub(crate) fn hashes(&self) -> impl Iterator<Item = (u32, u32)> + '_ {
        self.index.iter().copied()
    }

    pub(crate) fn into_values(self) -> Vec<Value> {
        self.values
    }
}

/// The values of a [`Values`] by their identities ([`Ident`]): their
/// numbers, each identity read back off the value.
#[derive(Default)]
pub(crate) struct Idents(HashTable<u32>);

impl Idents {
    pub(crate) fn find(&self, values: &Values, id: &Ident) -> Option<u32> {
        self.0
            .find(hash_ident(id), |&i| {
                Ident::of(values.get(i)).as_ref() == Some(id)
            })
            .copied()
    }

    /// Number `i` of `values`, whose identity is `id`.
    pub(crate) fn insert(&mut self, values: &Values, id: &Ident, i: u32) {
        self.0.insert_unique(hash_ident(id), i, |&j| {
            // A value here has an identity: it was found by it.
            Ident::of(values.get(j)).map_or(0, |id| hash_ident(&id))
        });
    }
}

/// A list of numbers per state, end to end in chunks.
#[derive(Debug, Default)]
pub(crate) struct Lists {
    /// Per state: the chunk its list is in, where it starts there, and its
    /// length.
    at: Vec<(u32, u32, u32)>,
    chunks: Vec<Vec<u32>>,
}

/// Entries per chunk of [`Lists`]; a longer list has a chunk of its own.
const LIST_CHUNK: usize = 1 << 16;

impl Lists {
    /// One more state, its list empty.
    pub(crate) fn push_empty(&mut self) {
        self.at.push((0, 0, 0));
    }

    /// State `s`'s list, set once.
    pub(crate) fn set(&mut self, s: usize, list: &[u32]) {
        if list.is_empty() {
            return;
        }
        if self
            .chunks
            .last()
            .is_none_or(|c| c.len() + list.len() > LIST_CHUNK)
        {
            // The first grows as a vector does; the rest are filled.
            self.chunks.push(if self.chunks.is_empty() {
                Vec::new()
            } else {
                Vec::with_capacity(LIST_CHUNK.max(list.len()))
            });
        }
        let c = self.chunks.len() - 1;
        let chunk = &mut self.chunks[c];
        self.at[s] = (c as u32, chunk.len() as u32, list.len() as u32);
        chunk.extend_from_slice(list);
    }

    pub(crate) fn list(&self, s: usize) -> &[u32] {
        let (c, from, n) = self.at[s];
        if n == 0 {
            return &[];
        }
        &self.chunks[c as usize][from as usize..][..n as usize]
    }

    /// How many numbers the lists hold.
    pub(crate) fn total(&self) -> usize {
        self.at.iter().map(|&(_, _, n)| n as usize).sum()
    }
}

/// Marks, a bit each.
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub(crate) struct Bits {
    words: Vec<u64>,
    len: usize,
}

impl Bits {
    /// `len` marks, none set.
    pub(crate) fn zeros(len: usize) -> Self {
        Self {
            words: vec![0; len.div_ceil(64)],
            len,
        }
    }

    pub(crate) fn push(&mut self, b: bool) {
        if self.len.is_multiple_of(64) {
            self.words.push(0);
        }
        self.len += 1;
        if b {
            self.set(self.len - 1);
        }
    }

    pub(crate) fn set(&mut self, i: usize) {
        debug_assert!(i < self.len, "a mark past the last");
        self.words[i / 64] |= 1 << (i % 64);
    }

    pub(crate) fn get(&self, i: usize) -> Option<bool> {
        (i < self.len).then(|| self.words[i / 64] >> (i % 64) & 1 == 1)
    }

    /// Whether any is set.
    pub(crate) fn any(&self) -> bool {
        self.words.iter().any(|&w| w != 0)
    }
}

impl std::ops::Index<usize> for Bits {
    type Output = bool;

    fn index(&self, i: usize) -> &bool {
        assert!(i < self.len, "mark {i} of {}", self.len);
        if self.words[i / 64] >> (i % 64) & 1 == 1 {
            &true
        } else {
            &false
        }
    }
}

impl FromIterator<bool> for Bits {
    fn from_iter<I: IntoIterator<Item = bool>>(marks: I) -> Self {
        let mut out = Self::default();
        for b in marks {
            out.push(b);
        }
        out
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// Past a chunk's end, and with no variables at all.
    #[test]
    fn rows_are_found_by_what_they_hold() {
        let mut rows = Rows::new(3);
        let mut index = StateIndex::default();
        let n = (2 << ROW_SHIFT) + 5;
        for i in 0..n {
            let row = [i, i / 7, 1];
            assert_eq!(index.find(&rows, &row), None);
            rows.push(&row);
            index.insert(&rows, i);
        }
        assert_eq!(rows.len(), n as usize);
        for i in 0..n {
            assert_eq!(rows.row(i as usize), &[i, i / 7, 1]);
            assert_eq!(index.find(&rows, &[i, i / 7, 1]), Some(i));
        }
        assert_eq!(index.find(&rows, &[0, 1, 1]), None);
        let mut none = Rows::new(0);
        none.push(&[]);
        assert_eq!((none.len(), none.row(0)), (1, &[][..]));
    }

    #[test]
    fn a_projection_is_kept_once_whatever_the_rest_of_the_row() {
        let rows: Vec<[u32; 3]> = (0..200).map(|i| [i % 10, i, i % 3]).collect();
        let row = |i: u32| &rows[i as usize][..];
        let mut seen = Projections::default();
        let mut kept = 0;
        for i in 0..200 {
            if !seen.holds(row(i), &[0, 2], row) {
                seen.keep(i, &[0, 2], row);
                kept += 1;
            }
        }
        assert_eq!(kept, 30);
        let steps = |(a, b): (u32, u32)| [row(a), row(b)];
        let mut taken = Steps::default();
        taken.keep((1, 2), &[0], steps);
        assert!(taken.holds((11, 12), &[0], steps));
        assert!(!taken.holds((2, 1), &[0], steps));
        assert!(!taken.holds((1, 3), &[0], steps));
    }

    #[test]
    fn values_are_found_by_hash_and_by_identity() {
        let mut values = Values::default();
        let mut idents = Idents::default();
        for i in 0..100u32 {
            let v = Value::tuple(vec![Value::Int(i128::from(i))]);
            let (h, id) = (hash_value(&v), Ident::of(&v).expect("shared"));
            assert_eq!(values.find(&v, h), None);
            values.push(v, h, i);
            idents.insert(&values, &id, i);
        }
        for i in 0..100u32 {
            let equal = Value::tuple(vec![Value::Int(i128::from(i))]);
            assert_eq!(values.find(&equal, hash_value(&equal)), Some(i));
            let id = Ident::of(&equal).expect("shared");
            assert_eq!(idents.find(&values, &id), None, "another allocation");
            let id = Ident::of(values.get(i)).expect("shared");
            assert_eq!(idents.find(&values, &id), Some(i));
        }
        // An equal hash is not an equal value.
        let other = Value::Int(3);
        let h = hash_value(values.get(3));
        assert_eq!(values.find(&other, h), None);
    }

    /// In any order, over a chunk's end, one longer than a chunk.
    #[test]
    fn lists_are_each_states_own() {
        let mut lists = Lists::default();
        let long: Vec<u32> = (0..LIST_CHUNK as u32 + 9).collect();
        for _ in 0..4 {
            lists.push_empty();
        }
        lists.set(2, &[7, 8]);
        lists.set(0, &long);
        lists.set(3, &[9]);
        assert_eq!(lists.list(0), long);
        assert_eq!(lists.list(1), &[] as &[u32]);
        assert_eq!(lists.list(2), &[7, 8]);
        assert_eq!(lists.list(3), &[9]);
        assert_eq!(lists.total(), long.len() + 3);
    }

    #[test]
    fn a_mark_is_its_own() {
        let mut b: Bits = (0..130).map(|i| i % 3 == 0).collect();
        assert!((0..130).all(|i| b[i] == (i % 3 == 0)));
        b.set(1);
        assert_eq!(
            (b.get(1), b.get(2), b.get(130)),
            (Some(true), Some(false), None)
        );
        assert!(!Bits::zeros(70).any());
        assert!(b.any());
    }
}
