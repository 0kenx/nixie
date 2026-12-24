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
//!
//! What each holds is counted (`memory`, on each): a search given a memory
//! limit (`--max-memory`) reads it to say when its tables have grown past
//! the limit, and moves the earliest of its rows to the disk
//! (`disk`) whole chunks at a time.

use hashbrown::HashTable;
use nixie_tla::Value;
use nixie_tla::eval::BuildHasher;
use nixie_tla::memo::Ident;
use std::hash::{BuildHasher as _, Hasher};

/// Rows of one width, by number.
///
/// Kept in chunks, so that a search that grows does not copy what it has
/// found, nor hold it twice while it does. The first chunk grows as a
/// vector does: a small search is as small as its rows. A search that moves
/// states to the disk drops its leading chunks ([`Rows::drop_first`]): the
/// rows before [`Rows::base`] are there, and the tables over rows – the
/// index, the invariants' memo – keep the rest only. Such a search's chunks
/// are smaller ([`Rows::on_disk`]): a chunk is the least that moves, and
/// the frontier's chunk stays, so a chunk is what the disk may hold back.
#[derive(Debug, Default)]
pub struct Rows {
    width: usize,
    /// Rows per chunk, as a shift.
    shift: usize,
    /// The first row the chunks hold; a whole number of chunks.
    base: usize,
    /// Every row, the disk's and the chunks'.
    len: usize,
    chunks: Vec<Vec<u32>>,
}

/// Rows per chunk in memory, as a shift.
const ROW_SHIFT: usize = 12;

/// Rows per chunk of a search that moves states to the disk, as a shift.
const DISK_SHIFT: usize = 6;

impl Rows {
    pub fn new(width: usize) -> Self {
        Self::chunked(width, ROW_SHIFT)
    }

    /// Rows of a search that moves them to the disk: chunks of
    /// [`DISK_SHIFT`] rows, that what the disk holds back be little.
    pub fn on_disk(width: usize) -> Self {
        Self::chunked(width, DISK_SHIFT)
    }

    fn chunked(width: usize, shift: usize) -> Self {
        Self {
            width,
            shift,
            base: 0,
            len: 0,
            chunks: Vec::new(),
        }
    }

    pub(crate) fn len(&self) -> usize {
        self.len
    }

    /// The first row held in memory; the rows before it are on the disk.
    pub fn base(&self) -> usize {
        self.base
    }

    /// How many rows the chunks hold.
    pub fn in_memory(&self) -> usize {
        self.len - self.base
    }

    /// The bytes the chunks hold.
    pub fn memory(&self) -> usize {
        self.chunks.iter().map(|c| c.capacity() * 4).sum()
    }

    /// The bytes chunk `c` holds.
    pub fn chunk_memory(&self, c: usize) -> usize {
        self.chunks[c].capacity() * 4
    }

    pub fn push(&mut self, row: &[u32]) {
        debug_assert_eq!(row.len(), self.width, "a row of another width");
        if self.in_memory() >> self.shift == self.chunks.len() {
            self.chunks.push(if self.chunks.is_empty() {
                Vec::new()
            } else {
                Vec::with_capacity(self.width << self.shift)
            });
        }
        let c = self.in_memory() >> self.shift;
        self.chunks[c].extend_from_slice(row);
        self.len += 1;
    }

    /// Row `i`, which must be there and in memory: a row on the disk is
    /// read by whoever keeps a trace of it, through the search's record.
    pub fn row(&self, i: usize) -> &[u32] {
        assert!(
            i >= self.base,
            "row {i} is on the disk: the reader of a row keeps it in memory"
        );
        let at = (i & ((1 << self.shift) - 1)) * self.width;
        &self.chunks[(i - self.base) >> self.shift][at..at + self.width]
    }

    /// How many leading chunks hold rows before `keep_from` alone: the
    /// chunks a spill may move to the disk.
    pub fn droppable(&self, keep_from: usize) -> usize {
        (keep_from.saturating_sub(self.base) >> self.shift).min(self.chunks.len())
    }

    /// The rows of the first `c` chunks, by number.
    pub fn first(&self, c: usize) -> impl Iterator<Item = &[u32]> {
        self.chunks[..c]
            .iter()
            .flat_map(|chunk| chunk.chunks_exact(self.width))
    }

    /// Forget the first `c` chunks: their rows are on the disk now.
    pub fn drop_first(&mut self, c: usize) {
        self.chunks.drain(..c);
        self.base += c << self.shift;
    }

    /// Rows per chunk.
    pub fn chunk_rows(&self) -> usize {
        1 << self.shift
    }
}

/// The hash a row is found by, in 64 bits: the tables over rows and the
/// disk's filter of them.
pub fn hash_row(row: &[u32]) -> u64 {
    BuildHasher::default().hash_one(row)
}

/// The states by their rows: the numbers alone, each row read back off the
/// [`Rows`] the states are kept in.
#[derive(Debug, Default)]
pub struct StateIndex(HashTable<u32>);

impl StateIndex {
    pub fn find(&self, rows: &Rows, row: &[u32]) -> Option<u32> {
        self.0
            .find(hash_row(row), |&i| rows.row(i as usize) == row)
            .copied()
    }

    /// Number `i`, whose row `rows` holds and no number here has.
    pub fn insert(&mut self, rows: &Rows, i: u32) {
        self.0
            .insert_unique(hash_row(rows.row(i as usize)), i, |&j| {
                hash_row(rows.row(j as usize))
            });
    }

    /// The bytes the table holds.
    pub fn memory(&self) -> usize {
        table_bytes(&self.0)
    }

    /// Hold the numbers from `from` on, alone: those are the rows `rows`
    /// keeps in memory once the rest has moved to the disk. Built again
    /// rather than pruned: a pruned table keeps the room its entries took.
    pub fn rebuild(&mut self, rows: &Rows, from: u32) {
        let mut table = HashTable::with_capacity(rows.len().saturating_sub(from as usize));
        for i in from..(rows.len() as u32) {
            table.insert_unique(hash_row(rows.row(i as usize)), i, |&j| {
                hash_row(rows.row(j as usize))
            });
        }
        self.0 = table;
    }
}

/// The bytes a table holds: its buckets, an entry and a control byte each,
/// and the group of control bytes hashbrown keeps twice. A bucket holds
/// eight slots and keeps one empty, so a capacity of `c` sits in the next
/// power of two at or above `c + c / 7` buckets.
fn table_bytes<T>(table: &HashTable<T>) -> usize {
    let capacity = table.capacity();
    if capacity == 0 {
        return 0;
    }
    let buckets = (capacity + capacity / 7).next_power_of_two();
    buckets * (size_of::<T>() + 1) + 16
}

/// The candidates of one thread in one layer: their rows, end to end, and
/// where each was found. Freed with the layer.
#[derive(Default)]
pub struct Candidates {
    width: usize,
    rows: Vec<u32>,
    /// Per candidate: the state of the layer it was found from, and which
    /// of that state's successors it is.
    pub at: Vec<(u32, u32)>,
    index: HashTable<u32>,
}

/// Row `i` of rows of `width` laid end to end.
fn flat(rows: &[u32], width: usize, i: u32) -> &[u32] {
    &rows[i as usize * width..][..width]
}

impl Candidates {
    pub fn new(width: usize) -> Self {
        Self {
            width,
            ..Self::default()
        }
    }

    pub fn row(&self, i: u32) -> &[u32] {
        flat(&self.rows, self.width, i)
    }

    pub fn find(&self, row: &[u32]) -> Option<u32> {
        self.index
            .find(hash_row(row), |&i| self.row(i) == row)
            .copied()
    }

    /// Offer `row`, which no candidate here has.
    pub fn push(&mut self, i: u32, row: &[u32], at: (u32, u32)) {
        self.rows.extend_from_slice(row);
        self.at.push(at);
        let (rows, width) = (&self.rows, self.width);
        self.index
            .insert_unique(hash_row(row), i, |&j| hash_row(flat(rows, width, j)));
    }

    /// Every row's entries, each with its variable's position, to be
    /// spelled over other tables. The rows are not found by afterwards.
    pub fn respell(&mut self, mut f: impl FnMut(usize, &mut u32)) {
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

    /// Every row, end to end.
    pub fn rows(&self) -> &[u32] {
        &self.rows
    }

    /// The bytes the candidates hold: their rows, where each was found and
    /// the index over them.
    pub fn memory(&self) -> usize {
        self.rows.capacity() * 4 + self.at.capacity() * 8 + table_bytes(&self.index)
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
pub struct Projections(HashTable<u32>);

impl Projections {
    /// Whether a row that agrees with `row` at `pos` was kept.
    pub fn holds<'r>(&self, row: &[u32], pos: &[usize], rows: impl Fn(u32) -> &'r [u32]) -> bool {
        self.0
            .find(hash_at([row], pos), |&i| same_at(rows(i), row, pos))
            .is_some()
    }

    /// Keep row `i`, whose projection is not kept.
    pub fn keep<'r>(&mut self, i: u32, pos: &[usize], rows: impl Fn(u32) -> &'r [u32]) {
        self.0
            .insert_unique(hash_at([rows(i)], pos), i, |&j| hash_at([rows(j)], pos));
    }

    /// The bytes the table holds.
    pub fn memory(&self) -> usize {
        table_bytes(&self.0)
    }

    /// Forget the rows before `from`: they have moved to the disk, and a
    /// verdict kept by one is read from the row again no more. What is
    /// forgotten is evaluated again where it is asked for; nothing rests
    /// on what the table holds. Built again rather than pruned: a pruned
    /// table keeps the room its entries took.
    pub fn forget_below(&mut self, from: u32, pos: &[usize], rows: &Rows) {
        let kept: Vec<u32> = self.0.iter().filter(|&&i| i >= from).copied().collect();
        let mut table = HashTable::with_capacity(kept.len());
        for i in kept {
            table.insert_unique(hash_at([rows.row(i as usize)], pos), i, |&j| {
                hash_at([rows.row(j as usize)], pos)
            });
        }
        self.0 = table;
    }
}

/// As [`Projections`], of the steps between two rows: each kept as the
/// caller's name `S` for it.
pub struct Steps<S>(HashTable<S>);

impl<S> Default for Steps<S> {
    fn default() -> Self {
        Self(HashTable::new())
    }
}

impl<S: Copy> Steps<S> {
    /// Whether a step that agrees with `step` at `pos`, in both its states,
    /// was kept.
    pub fn holds<'r>(&self, step: S, pos: &[usize], rows: impl Fn(S) -> [&'r [u32]; 2]) -> bool {
        let [a, b] = rows(step);
        self.0
            .find(hash_at([a, b], pos), |&k| {
                let [c, d] = rows(k);
                same_at(a, c, pos) && same_at(b, d, pos)
            })
            .is_some()
    }

    /// Keep `step`, whose projection is not kept.
    pub fn keep<'r>(&mut self, step: S, pos: &[usize], rows: impl Fn(S) -> [&'r [u32]; 2]) {
        self.0
            .insert_unique(hash_at(rows(step), pos), step, |&k| hash_at(rows(k), pos));
    }

    /// The bytes the table holds.
    pub fn memory(&self) -> usize {
        table_bytes(&self.0)
    }
}

/// The states on the disk that a merge found again, by their rows: kept in
/// memory for the threads of the layers that follow. The states a layer
/// steps back to are, past the first time, the ones the layer before
/// stepped back to; without this each was a candidate of every layer,
/// offered and checked again, and a layer's work grew with its edges into
/// the disk rather than with its new states. Kept until [`Echo::FULL`]
/// states, then started over: what it holds is counted with the search's
/// tables, so a memory limit sees it.
#[derive(Debug, Default)]
pub struct Echo {
    width: usize,
    /// The rows, end to end, over the search's tables, and under each its
    /// state's number.
    rows: Vec<u32>,
    ids: Vec<u32>,
    /// The row's place in `rows`, by the row.
    index: HashTable<u32>,
}

impl Echo {
    /// The most states an echo holds before it starts over: a quarter of
    /// a million, some ten megabytes.
    pub const FULL: usize = 1 << 18;

    pub fn new(width: usize) -> Self {
        Self {
            width,
            ..Self::default()
        }
    }

    /// The number of the state whose row is `row`, where the last merge
    /// found one on the disk.
    pub fn find(&self, row: &[u32]) -> Option<u32> {
        let (rows, width) = (&self.rows, self.width);
        self.index
            .find(hash_row(row), |&i| flat(rows, width, i) == row)
            .map(|&i| self.ids[i as usize])
    }

    /// Keep state `id`, whose row no echo holds.
    pub fn push(&mut self, row: &[u32], id: u32) {
        if self.find(row).is_some() {
            return;
        }
        let i = u32::try_from(self.ids.len()).unwrap_or(u32::MAX);
        self.rows.extend_from_slice(row);
        self.ids.push(id);
        let (rows, width) = (&self.rows, self.width);
        self.index
            .insert_unique(hash_row(row), i, |&j| hash_row(flat(rows, width, j)));
    }

    pub fn width(&self) -> usize {
        self.width
    }

    /// How many states it holds.
    pub(crate) fn len(&self) -> usize {
        self.ids.len()
    }

    /// The bytes the echo holds.
    pub fn memory(&self) -> usize {
        self.rows.capacity() * 4 + self.ids.capacity() * 4 + table_bytes(&self.index)
    }
}

/// The hash a value is found by, in 32 bits: what a table keeps of it, so
/// that growing hashes no value again.
///
/// A hash of the hashes of the value's parts: a value made from another by
/// replacing an entry shares the rest with it, whose hashes are then known
/// ([`Parts`]).
pub fn hash_value(v: &Value) -> u32 {
    folded(hash_whole(v, None, TALLEST))
}

/// How deep in one another the parts of a value are that is hashed by them.
/// All that are taller have one hash, and are told apart by comparing them: a
/// value has the same hash wherever it is asked for, which one that depended
/// on the stack left would not have.
const TALLEST: u32 = 64;

/// A value's hash, and how deep in one another its parts are.
type Hashed = (u64, u32);

fn folded(h: Option<Hashed>) -> u32 {
    h.map_or(0, |(h, _)| (h ^ (h >> 32)) as u32)
}

/// The hashes of the parts of values met last, by their addresses.
pub struct Parts(Box<[Option<(Value, Hashed)>]>);

/// How many [`Parts`] are held.
const PARTS: usize = 1 << 12;

impl Default for Parts {
    fn default() -> Self {
        Self((0..PARTS).map(|_| None).collect())
    }
}

impl Parts {
    /// [`hash_value`] of `v`.
    pub fn hash_value(&mut self, v: &Value) -> u32 {
        folded(hash_whole(v, Some(self), TALLEST))
    }

    /// `None` where `v` is taller than `most`.
    fn hash(&mut self, v: &Value, most: u32) -> Option<Hashed> {
        let Some(id @ Ident::At(_)) = Ident::of(v) else {
            return hash_whole(v, Some(self), most);
        };
        let slot = (id.hash64() >> 32) as usize % PARTS;
        if let Some((held, h)) = &self.0[slot]
            && Ident::of(held) == Some(id)
        {
            return (h.1 <= most).then_some(*h);
        }
        let h = hash_whole(v, Some(self), most)?;
        self.0[slot] = Some((v.clone(), h));
        Some(h)
    }
}

/// A record and a function that are equal hash alike, a string key as its
/// name alone. `None` where `v` is taller than `most`.
fn hash_whole(v: &Value, mut parts: Option<&mut Parts>, most: u32) -> Option<Hashed> {
    use std::hash::Hash as _;
    let mut h = BuildHasher::default().build_hasher();
    if matches!(v, Value::Bool(_) | Value::Int(_) | Value::Str(_)) {
        v.hash(&mut h);
        return Some((h.finish(), 0));
    }
    let most = most.checked_sub(1)?;
    let mut tallest = 0;
    let mut part = |v: &Value, h: &mut foldhash::fast::FoldHasher<'_>| {
        if matches!(v, Value::Bool(_) | Value::Int(_) | Value::Str(_)) {
            v.hash(h);
            return Some(());
        }
        let (of, tall) = match &mut parts {
            Some(parts) => parts.hash(v, most)?,
            None => hash_whole(v, None, most)?,
        };
        h.write_u64(of);
        tallest = tallest.max(tall);
        Some(())
    };
    match v {
        Value::Bool(_) | Value::Int(_) | Value::Str(_) => {}
        Value::Set(xs) => {
            h.write_u8(3);
            h.write_usize(xs.len());
            for x in xs.iter() {
                part(x, &mut h)?;
            }
        }
        Value::Tuple(xs) => {
            h.write_u8(4);
            h.write_usize(xs.len());
            for x in xs.iter() {
                part(x, &mut h)?;
            }
        }
        Value::Record(fs) => {
            h.write_u8(5);
            h.write_usize(fs.len());
            for (k, x) in fs.iter() {
                k.hash(&mut h);
                part(x, &mut h)?;
            }
        }
        Value::Fun(m) => {
            h.write_u8(5);
            h.write_usize(m.len());
            for (k, x) in m.iter() {
                match k {
                    Value::Str(k) => k.hash(&mut h),
                    _ => part(k, &mut h)?,
                }
                part(x, &mut h)?;
            }
        }
        Value::Variant(tag, x) => {
            h.write_u8(6);
            tag.hash(&mut h);
            part(x, &mut h)?;
        }
    }
    Some((h.finish(), tallest + 1))
}

/// The table reads a hash at both its ends: the 32 bits at each.
fn spread(h: u32) -> u64 {
    u64::from(h) << 32 | u64::from(h)
}

/// Distinct values, each held once and found by what it is.
#[derive(Default)]
pub struct Values {
    values: Vec<Value>,
    index: HashTable<(u32, u32)>,
}

impl Values {
    pub(crate) fn len(&self) -> usize {
        self.values.len()
    }

    pub fn get(&self, i: u32) -> &Value {
        &self.values[i as usize]
    }

    /// `v`, whose hash is `h` ([`hash_value`]).
    pub fn find(&self, v: &Value, h: u32) -> Option<u32> {
        self.index
            .find(spread(h), |&(k, i)| k == h && self.values[i as usize] == *v)
            .map(|&(_, i)| i)
    }

    /// Hold `v`, of hash `h`, which is not held, as number `i`: the count.
    pub fn push(&mut self, v: Value, h: u32, i: u32) {
        self.values.push(v);
        self.index
            .insert_unique(spread(h), (h, i), |&(k, _)| spread(k));
    }

    /// Each value's hash and number, in no order.
    pub fn hashes(&self) -> impl Iterator<Item = (u32, u32)> + '_ {
        self.index.iter().copied()
    }

    pub fn into_values(self) -> Vec<Value> {
        self.values
    }

    /// The bytes the table's own arrays hold: the values' slot each, and
    /// the index. What the values hold on their own – the trees they are –
    /// is not the table's to count.
    pub fn memory(&self) -> usize {
        self.values.capacity() * size_of::<Value>() + table_bytes(&self.index)
    }
}

/// The values of a [`Values`] by their identities ([`Ident`]): their
/// numbers, each identity read back off the value.
#[derive(Default)]
pub struct Idents(HashTable<u32>);

impl Idents {
    pub fn find(&self, values: &Values, id: &Ident) -> Option<u32> {
        self.0
            .find(id.hash64(), |&i| {
                Ident::of(values.get(i)).as_ref() == Some(id)
            })
            .copied()
    }

    /// Number `i` of `values`, whose identity is `id`.
    pub fn insert(&mut self, values: &Values, id: &Ident, i: u32) {
        self.0.insert_unique(id.hash64(), i, |&j| {
            // A value here has an identity: it was found by it.
            Ident::of(values.get(j)).map_or(0, |id| id.hash64())
        });
    }

    /// The bytes the table holds.
    pub fn memory(&self) -> usize {
        table_bytes(&self.0)
    }
}

/// A list of numbers per state, end to end in chunks.
#[derive(Debug, Default)]
pub struct Lists {
    /// Per state: the chunk its list is in, where it starts there, and its
    /// length.
    at: Vec<(u32, u32, u32)>,
    chunks: Vec<Vec<u32>>,
}

/// Entries per chunk of [`Lists`]; a longer list has a chunk of its own.
const LIST_CHUNK: usize = 1 << 16;

impl Lists {
    /// One more state, its list empty.
    pub fn push_empty(&mut self) {
        self.at.push((0, 0, 0));
    }

    /// State `s`'s list, set once.
    pub fn set(&mut self, s: usize, list: &[u32]) {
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

    pub fn list(&self, s: usize) -> &[u32] {
        let (c, from, n) = self.at[s];
        if n == 0 {
            return &[];
        }
        &self.chunks[c as usize][from as usize..][..n as usize]
    }

    /// How many numbers the lists hold.
    pub fn total(&self) -> usize {
        self.at.iter().map(|&(_, _, n)| n as usize).sum()
    }

    /// The bytes the lists hold.
    pub fn memory(&self) -> usize {
        self.at.capacity() * 12 + self.chunks.iter().map(|c| c.capacity() * 4).sum::<usize>()
    }
}

/// Marks, a bit each.
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct Bits {
    words: Vec<u64>,
    len: usize,
}

impl Bits {
    /// `len` marks, none set.
    pub fn zeros(len: usize) -> Self {
        Self {
            words: vec![0; len.div_ceil(64)],
            len,
        }
    }

    pub(crate) fn len(&self) -> usize {
        self.len
    }

    pub fn push(&mut self, b: bool) {
        if self.len.is_multiple_of(64) {
            self.words.push(0);
        }
        self.len += 1;
        if b {
            self.set(self.len - 1);
        }
    }

    pub fn set(&mut self, i: usize) {
        debug_assert!(i < self.len, "a mark past the last");
        self.words[i / 64] |= 1 << (i % 64);
    }

    pub fn get(&self, i: usize) -> Option<bool> {
        (i < self.len).then(|| self.words[i / 64] >> (i % 64) & 1 == 1)
    }

    /// Whether any is set.
    pub fn any(&self) -> bool {
        self.words.iter().any(|&w| w != 0)
    }

    /// The bytes the marks hold.
    pub fn memory(&self) -> usize {
        self.words.capacity() * 8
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

    /// The leading chunks go to the disk whole: what is left is found by
    /// the rebuilt index, what went is not, and the numbers stay theirs.
    #[test]
    fn the_first_chunks_go_and_the_rest_keep_their_numbers() {
        let mut rows = Rows::new(2);
        let mut index = StateIndex::default();
        let n = (3usize << ROW_SHIFT) + 5;
        for i in 0..n {
            let i = i as u32;
            let row = [i, i + 7];
            rows.push(&row);
            index.insert(&rows, i);
        }
        let memory = rows.memory();
        // Keep from the middle of the third chunk: two whole ones may go.
        let keep_from = (2 << ROW_SHIFT) + 100;
        assert_eq!(rows.droppable(keep_from), 2);
        assert_eq!(rows.first(2).count(), 2 << ROW_SHIFT);
        assert_eq!(rows.first(2).next(), Some(&[0, 7][..]));
        rows.drop_first(2);
        assert_eq!(rows.base(), 2 << ROW_SHIFT);
        assert_eq!((rows.len(), rows.in_memory()), (n, n - (2 << ROW_SHIFT)));
        assert!(rows.memory() < memory);
        index.rebuild(&rows, rows.base() as u32);
        for i in 0..n {
            let found = index.find(&rows, &[i as u32, i as u32 + 7]);
            if i < 2 << ROW_SHIFT {
                assert_eq!(found, None, "row {i} is on the disk");
            } else {
                assert_eq!(found, Some(i as u32));
                assert_eq!(rows.row(i), &[i as u32, i as u32 + 7]);
            }
        }
        rows.push(&[99, 1]);
        assert_eq!(rows.row(n), &[99, 1]);
        // Nothing before the first row kept may go; every chunk may when all
        // its rows are before what is kept.
        assert_eq!(rows.droppable(rows.base()), 0);
        assert_eq!(rows.droppable(usize::MAX), 2);
        assert_eq!(rows.droppable(2 << ROW_SHIFT), 0);
        assert_eq!(rows.droppable(3 << ROW_SHIFT), 1);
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

    /// What moved to the disk is forgotten by the memo: a later row with
    /// the same projection is evaluated again, and the table holds less.
    #[test]
    fn a_forgotten_projection_is_asked_for_again() {
        let mut rows = Rows::new(2);
        let mut index = StateIndex::default();
        let mut seen = Projections::default();
        for i in 0..(1 << ROW_SHIFT) + 10u32 {
            let row = [i % 5, i];
            rows.push(&row);
            index.insert(&rows, i);
            if !seen.holds(&row, &[0], |i| rows.row(i as usize)) {
                seen.keep(i, &[0], |i| rows.row(i as usize));
            }
        }
        assert!(seen.memory() > 0);
        rows.drop_first(1);
        index.rebuild(&rows, rows.base() as u32);
        seen.forget_below(rows.base() as u32, &[0], &rows);
        assert_eq!(seen.memory(), 0);
        // The last ten rows are still kept by the rebuilt index, and a row
        // spelling a projection the table forgot is not held.
        let last = rows.len() as u32 - 1;
        assert_eq!(index.find(&rows, &[last % 5, last]), Some(last));
        assert!(index.find(&rows, &[0, 0]).is_none());
        assert!(!seen.holds(&[0, 0], &[0], |i| rows.row(i as usize)));
        seen.keep(last, &[0], |i| rows.row(i as usize));
        assert!(seen.holds(&[last % 5, 1 << 30], &[0], |i| rows.row(i as usize)));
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

    /// Put together from the hashes of its parts, remembered or not, and of a
    /// function as of the record it equals.
    #[test]
    fn a_value_has_one_hash_however_it_is_taken() {
        let name = nixie_tla::Name::from;
        let set = |n: i128| Value::set((0..n).map(Value::Int));
        let inner = |n: i128| {
            let fs = [
                ("a", set(n)),
                ("b", Value::tuple(vec![set(1), Value::Int(n)])),
            ];
            fs.map(|(k, v)| (name(k), v))
        };
        let mut parts = Parts::default();
        let mut hashes = std::collections::BTreeSet::new();
        for n in 0..50 {
            let record = Value::Record(std::sync::Arc::new(inner(n).into_iter().collect()));
            let fun = Value::fun(
                inner(n)
                    .into_iter()
                    .map(|(k, v)| (Value::Str(k), v))
                    .collect(),
            );
            assert_eq!(record, fun);
            for v in [
                &record,
                &fun,
                &Value::tuple(vec![record.clone(), fun.clone()]),
            ] {
                let h = hash_value(v);
                assert_eq!(parts.hash_value(v), h);
                assert_eq!(parts.hash_value(v), h);
                hashes.insert(h);
            }
        }
        assert_eq!(hashes.len(), 100);
    }

    /// Whichever of its parts was hashed first.
    #[test]
    fn a_tall_value_has_one_hash_too() {
        let mut tower = vec![Value::Int(1)];
        for n in 0..200 {
            tower.push(Value::tuple(vec![tower[n].clone(), Value::Int(1)]));
        }
        let (mut up, mut down) = (Parts::default(), Parts::default());
        let ups: Vec<u32> = tower.iter().map(|v| up.hash_value(v)).collect();
        for (v, h) in tower.iter().zip(&ups).rev() {
            assert_eq!((down.hash_value(v), hash_value(v)), (*h, *h));
        }
        let distinct: std::collections::BTreeSet<_> = ups.iter().collect();
        assert_eq!(distinct.len(), TALLEST as usize + 2);
        // Under another: a part that is known is as tall as before.
        for v in &tower {
            let over = Value::set([v.clone()]);
            assert_eq!(up.hash_value(&over), hash_value(&over));
        }
    }
}
