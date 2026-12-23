//! The states a search moved to the disk (`--disk=DIR`).
//!
//! # Why the earliest states go, and what goes with them
//!
//! A search given a memory limit holds the states it found latest in
//! memory and moves the earliest to the disk, whole chunks of rows at a
//! time ([`super::compact::Rows`]): the next layer's frontier reads its rows
//! and asks the seen-state index about them, and both stay in memory. What
//! goes is rebuilt rather than pruned where it was found by them – the
//! index and the invariants' memo hold the rest alone, since a pruned table
//! keeps the room its entries took – and a row moved to the disk is read
//! back only for a trace.
//!
//! # Why runs, and why whole batches
//!
//! The seen-state set is what a search cannot do without and what grows
//! with every state: one lookup per successor, at random. On the disk a
//! random read per successor is the slowest thing a search can do, so the
//! lookup is not random: each spill writes a **run**, its states sorted by
//! row, and a layer's candidates are looked up **once, at its end** – sorted
//! by row, and merged against every run in one pass of sequential reads
//! each. A successor whose state has moved to the disk is a candidate of
//! its layer like any other, its row built from the thread's own tables
//! until the merge; the merge finds it in a run and gives the edge the
//! state's number. Past [`MAX_RUNS`] the runs are merged into one, so a
//! deep search does not open a thousand of them per layer.
//!
//! # Why a thread does not check what the disk holds
//!
//! A successor whose state is on the disk is a candidate of its layer like
//! any other, for the thread cannot know it in time to be spared the
//! candidate. Checking it, though – its constraints, its invariants, their
//! allocations – is what made a layer's work grow with its edges into the
//! disk rather than with its new states: on a model of 166,000 states the
//! disk doubled the memory a run held. So a thread asks the disk's
//! **filter** of its rows first ([`Bloom`]): that a row is not held is
//! certain, and the successor is checked at once as it always was; that it
//! may be held is not, and the successor is offered **unchecked** for the
//! merge to resolve – known where the disk holds it, checked by the merge
//! itself, in the search's order, where it does not (`search::merge`). And
//! the states a merge finds again on the disk are kept in memory for the
//! layers that follow ([`super::compact::Echo`]): from the second step back
//! to a state on the disk, the thread resolves it at once, with no
//! candidate at all.
//!
//! # The files
//!
//! Under `DIR/nixie-tla-<pid>/`, removed when the search ends
//! ([`Disk`]'s `Drop`): `states.bin`, a record per state by its number –
//! its row and the state it was first reached from, for a trace; and
//! `run-<k>.bin`, a record per state of the spill that wrote it – its row
//! and its number – sorted by row. A write that fails is the disk full or
//! the disk not writable, and said so ([`Disk::full`]).
//!
//! # What is not on the disk
//!
//! The values of the variables (each held once), the frontier's rows, and a
//! layer's own work – its candidates, their offers – stay in memory: a
//! layer whose work does not fit the limit is `Unknown` ([`super::search`]).
//! The graph a temporal property is decided on needs every state at
//! random, so a run with one does not take the disk.

use crate::compact::hash_row;
use std::fs::File;
use std::io::{self, BufReader, BufWriter, Read, Seek, SeekFrom, Write};
use std::path::{Path, PathBuf};

/// The states on the disk: those a search moved there once its memory
/// limit was reached, the earliest first.
pub(crate) struct Disk {
    /// The directory the run's files are in: created for the run, removed
    /// with it.
    dir: PathBuf,
    /// The width of a row.
    width: usize,
    /// `states.bin`: the rows and parents by number, appended as they go.
    states: File,
    /// The runs, in the order they were written, each sorted by row.
    runs: Vec<Run>,
    /// The number of the next run's file.
    next: usize,
    /// What the disk holds for the run, in bytes.
    bytes: u64,
    /// The most the disk may hold for the run: `None`, unless a test set
    /// it to be the disk full.
    ceiling: Option<u64>,
    /// The rows on the disk, approximately: a thread asks it before it
    /// checks a successor ([`Bloom`]).
    bloom: Bloom,
}

/// One spill's records, sorted by row: `path` holds `records` of them, from
/// the row `least` to the row `most`.
struct Run {
    path: PathBuf,
    records: usize,
    least: Box<[u32]>,
    most: Box<[u32]>,
}

impl Run {
    fn records(&self) -> usize {
        self.records
    }
}

/// Past this many runs they are merged into one.
const MAX_RUNS: usize = 16;

/// The bytes a reader of a run holds its block of records in: a compaction
/// reads every run at once, sixteen readers, and a block sized in records
/// was, on a wide state, most of what the run held in memory.
const BLOCK_BYTES: usize = 256 * 1024;

/// The bytes a reader reads the file through.
const READ_BYTES: usize = 128 * 1024;

/// The bytes a writer writes through.
const WRITE_BYTES: usize = 128 * 1024;

/// The states on the disk as a Bloom filter of their rows: that a row is
/// **not** held is certain, and a thread checks a successor then as it
/// always did; that a row is held is not, and a thread offers the successor
/// unchecked – the merge asks the disk, and checks the state itself only
/// where the disk does not hold it. Sized at [`BITS_PER_ROW`] bits a state
/// at least, and built again from the runs for twice the states once it
/// holds what it was sized for, so that a false "held" stays under a
/// hundredth: the states checked twice over are those, and their checks
/// come out as the first would have.
#[derive(Debug, Default)]
struct Bloom {
    words: Vec<u64>,
    /// The states it is sized for.
    sized_for: usize,
    /// For a test: every row is held.
    always: bool,
}

/// Bits a state, in the filter: at eight hashes, under one held in a
/// hundred amiss at the size.
const BITS_PER_ROW: usize = 10;

/// The hashes a row sets in the filter.
const HASHES: u32 = 8;

/// The fewest states a filter is sized for.
const FIRST_SIZED: usize = 1 << 10;

impl Bloom {
    fn new(sized_for: usize, always: bool) -> Self {
        let bits = (sized_for.max(1) * BITS_PER_ROW).div_ceil(64) * 64;
        Self {
            words: vec![0; bits / 64],
            sized_for: sized_for.max(1),
            always,
        }
    }

    /// Where `h` lands in `words`: eight places, two hashes apart.
    fn places(h: u64, bits: usize) -> impl Iterator<Item = usize> {
        let (a, b) = (h as u32 as usize, ((h >> 32) as usize | 1));
        (0..HASHES as usize).map(move |i| (a + i * b) % bits)
    }

    fn insert(&mut self, h: u64) {
        for at in Self::places(h, self.words.len() * 64) {
            self.words[at / 64] |= 1 << (at % 64);
        }
    }

    fn holds(&self, h: u64) -> bool {
        self.always
            || Self::places(h, self.words.len() * 64)
                .all(|at| self.words[at / 64] >> (at % 64) & 1 == 1)
    }

    fn memory(&self) -> usize {
        self.words.capacity() * 8
    }
}

/// A state's row, asked of the disk: the number of the state whose row it
/// is, where a run holds one – `None` where none does. `at` is the
/// caller's own, untouched.
pub(crate) struct Probe<'r, P = ()> {
    /// The row, in the order the caller sorts it: least first.
    pub(crate) row: &'r [u32],
    /// Set by [`Disk::probe`].
    pub(crate) found: Option<u32>,
    /// The caller's: where the candidate is.
    pub(crate) at: P,
}

/// Whether an error is the disk's being full: no space left, a quota, or a
/// write that wrote nothing.
pub(crate) fn full(e: &io::Error) -> bool {
    matches!(
        e.kind(),
        io::ErrorKind::StorageFull | io::ErrorKind::WriteZero
    )
}

impl Disk {
    /// The disk of a run under `dir`: a directory of the run's own within
    /// it, and `states.bin` in that.
    pub(crate) fn new(dir: &Path, width: usize) -> io::Result<Self> {
        std::fs::create_dir_all(dir)?;
        let own = dir.join(format!("nixie-tla-{}", std::process::id()));
        // A directory of this run's name that is there already is a dead
        // run's – the number is the process's own – and goes first.
        let _ = std::fs::remove_dir_all(&own);
        std::fs::create_dir_all(&own)?;
        let states = std::fs::OpenOptions::new()
            .read(true)
            .append(true)
            .create_new(true)
            .open(own.join("states.bin"))?;
        Ok(Self {
            dir: own,
            width,
            states,
            runs: Vec::new(),
            next: 0,
            bytes: 0,
            ceiling: None,
            bloom: Bloom::new(FIRST_SIZED, false),
        })
    }

    /// For a test: the disk is full past `bytes`.
    #[cfg(test)]
    pub(crate) fn with_ceiling(mut self, bytes: u64) -> Self {
        self.ceiling = Some(bytes);
        self
    }

    /// For a test: every row is held, so every candidate is offered
    /// unchecked and checked by the merge.
    #[cfg(test)]
    pub(crate) fn with_always_held(mut self) -> Self {
        self.bloom.always = true;
        self
    }

    /// Whether a state whose row is `row` may be on the disk: `false` is
    /// certain, `true` is not. No state on the disk yet: certain.
    pub(crate) fn may_hold(&self, row: &[u32]) -> bool {
        !self.runs.is_empty() && self.bloom.holds(hash_row(row))
    }

    /// The bytes the filter holds.
    pub(crate) fn memory(&self) -> usize {
        self.bloom.memory()
    }

    /// What the disk holds for the run, in bytes.
    pub(crate) fn bytes(&self) -> u64 {
        self.bytes
    }

    /// The directory the run's files are in.
    pub(crate) fn dir(&self) -> &Path {
        &self.dir
    }

    /// How many runs there are.
    #[cfg(test)]
    pub(crate) fn runs(&self) -> usize {
        self.runs.len()
    }

    /// The bytes of a record.
    fn record_bytes(&self) -> usize {
        (self.width + 1) * 4
    }

    /// Write the states `from` on to the disk – `records`, each its number
    /// past `from`, its row and its parent, in the order of their numbers –
    /// as the records by number, and a run by row.
    pub(crate) fn spill(
        &mut self,
        from: u32,
        mut records: Vec<(u32, &[u32], u32)>,
    ) -> io::Result<()> {
        let n = records.len();
        if n == 0 {
            return Ok(());
        }
        // By number: the rows as they are, with the parents.
        {
            let mut out = BufWriter::with_capacity(WRITE_BYTES, &self.states);
            for (_, r, parent) in &records {
                write_record(&mut out, r, *parent)?;
            }
            out.flush()?;
        }
        // By row: the numbers in the rows' order.
        records.sort_unstable_by_key(|(_, r, _)| *r);
        let path = self.dir.join(format!("run-{next}.bin", next = self.next));
        self.next += 1;
        let file = File::create(&path)?;
        let mut out = BufWriter::with_capacity(WRITE_BYTES, file);
        let mut least: Option<Box<[u32]>> = None;
        let mut most: Box<[u32]> = Box::from(&[][..]);
        for (i, r, _) in &records {
            write_record(&mut out, r, from + i)?;
            if least.is_none() {
                least = Some(Box::from(*r));
            }
            most = Box::from(*r);
        }
        out.flush()?;
        drop(out);
        self.bytes += (n * self.record_bytes()) as u64;
        if self.ceiling.is_some_and(|c| self.bytes > c) {
            return Err(io::Error::new(
                io::ErrorKind::StorageFull,
                "the disk's ceiling is reached",
            ));
        }
        self.runs.push(Run {
            path,
            records: n,
            least: least.unwrap_or_default(),
            most,
        });
        if self.runs.len() > MAX_RUNS {
            self.compact()?;
        }
        // The filter learns the rows, and outgrows its size with them: once
        // it holds the states it was sized for it is built again, from the
        // runs, for twice as many.
        for (_, row, _) in &records {
            self.bloom.insert(hash_row(row));
        }
        let held: usize = self.runs.iter().map(Run::records).sum();
        if held >= self.bloom.sized_for {
            self.rebuild_bloom(self.bloom.sized_for * 2)?;
        }
        Ok(())
    }

    /// Answer each probe: the state whose row it is, where a run holds one.
    /// The probes are sorted by row, least first, and each run is read once,
    /// in order, against them.
    pub(crate) fn probe<P>(&self, probes: &mut [Probe<'_, P>]) -> io::Result<()> {
        let Some(least) = probes.first().map(|p| p.row) else {
            return Ok(());
        };
        let most = probes[probes.len() - 1].row;
        for run in &self.runs {
            // A run whose rows are all past the probes', or all before them.
            if least > run.most.as_ref() || most < run.least.as_ref() {
                continue;
            }
            let mut reader = RunReader::open(&run.path, self.width)?;
            let mut at = 0;
            while let Some((row, id)) = reader.current()? {
                while probes.get(at).is_some_and(|p| p.row < row) {
                    at += 1;
                }
                if at == probes.len() {
                    break;
                }
                while probes.get(at).is_some_and(|p| p.row == row) {
                    probes[at].found = Some(id);
                    at += 1;
                }
                if at == probes.len() {
                    break;
                }
                reader.advance();
            }
        }
        Ok(())
    }

    /// The filter again, sized for `sized_for` states: every run is read
    /// in order and each of its rows set.
    fn rebuild_bloom(&mut self, sized_for: usize) -> io::Result<()> {
        let always = self.bloom.always;
        let mut bloom = Bloom::new(sized_for, always);
        for run in &self.runs {
            let mut reader = RunReader::open(&run.path, self.width)?;
            while let Some((row, _)) = reader.current()? {
                bloom.insert(hash_row(row));
                reader.advance();
            }
        }
        self.bloom = bloom;
        Ok(())
    }

    /// The record of state `id`: its row and the state it was first reached
    /// from.
    pub(crate) fn record(&self, id: u32) -> io::Result<(Vec<u32>, u32)> {
        let mut file = &self.states;
        file.seek(SeekFrom::Start(id as u64 * self.record_bytes() as u64))?;
        let mut bytes = vec![0; self.record_bytes()];
        file.read_exact(&mut bytes)?;
        let mut words: Vec<u32> = bytes
            .as_chunks::<4>()
            .0
            .iter()
            .map(|b| u32::from_le_bytes(*b))
            .collect();
        let parent = words.pop().unwrap_or(u32::MAX);
        Ok((words, parent))
    }

    /// Merge the runs into one: a read of each, in row order, written in
    /// row order. The states' rows are distinct, so no two readers hold the
    /// same row.
    fn compact(&mut self) -> io::Result<()> {
        let mut readers: Vec<RunReader> = self
            .runs
            .iter()
            .map(|r| RunReader::open(&r.path, self.width))
            .collect::<io::Result<_>>()?;
        let path = self.dir.join(format!("run-{next}.bin", next = self.next));
        self.next += 1;
        let mut out = BufWriter::with_capacity(WRITE_BYTES, File::create(&path)?);
        let mut records = 0;
        let mut least: Option<Box<[u32]>> = None;
        let mut most: Box<[u32]> = Box::from(&[][..]);
        loop {
            let mut best: Option<(usize, &[u32], u32)> = None;
            for (k, reader) in readers.iter_mut().enumerate() {
                let Some((row, id)) = reader.current()? else {
                    continue;
                };
                if best.is_none_or(|(_, b, _)| row < b) {
                    best = Some((k, row, id));
                }
            }
            let Some((k, row, id)) = best else {
                break;
            };
            write_record(&mut out, row, id)?;
            if least.is_none() {
                least = Some(Box::from(row));
            }
            most = Box::from(row);
            records += 1;
            readers[k].advance();
        }
        out.flush()?;
        drop(out);
        for run in &self.runs {
            std::fs::remove_file(&run.path)?;
        }
        self.runs = vec![Run {
            path,
            records,
            least: least.unwrap_or_default(),
            most,
        }];
        Ok(())
    }
}

impl Drop for Disk {
    /// The run's directory goes with the run: what was moved to the disk
    /// is the search's own, of no use past its verdict.
    fn drop(&mut self) {
        let _ = std::fs::remove_dir_all(&self.dir);
    }
}

/// A record: the row, then one more word.
fn write_record(mut out: impl Write, row: &[u32], last: u32) -> io::Result<()> {
    for &x in row {
        out.write_all(&x.to_le_bytes())?;
    }
    out.write_all(&last.to_le_bytes())
}

/// A run read in order, a block of records at a time: [`RunReader::current`]
/// is the record at hand until [`RunReader::advance`].
struct RunReader {
    file: BufReader<File>,
    /// The records at hand, each `width + 1` words.
    block: Vec<u32>,
    /// The bytes the block was read into.
    bytes: Vec<u8>,
    width: usize,
    /// Where the current record starts in `block`, and where the block ends.
    at: usize,
    end: usize,
}

impl RunReader {
    fn open(path: &Path, width: usize) -> io::Result<Self> {
        let file = BufReader::with_capacity(READ_BYTES, File::open(path)?);
        let records = (BLOCK_BYTES / ((width + 1) * 4)).clamp(64, 1 << 14);
        Ok(Self {
            file,
            block: vec![0; records * (width + 1)],
            bytes: vec![0; records * (width + 1) * 4],
            width,
            at: 0,
            end: 0,
        })
    }

    /// Read the next block; whether there was one.
    fn fill(&mut self) -> io::Result<bool> {
        let mut filled = 0;
        while filled < self.bytes.len() {
            match self.file.read(&mut self.bytes[filled..]) {
                Ok(0) => break,
                Ok(n) => filled += n,
                Err(e) if e.kind() == io::ErrorKind::Interrupted => {}
                Err(e) => return Err(e),
            }
        }
        for (x, b) in self
            .block
            .iter_mut()
            .zip(self.bytes[..filled].as_chunks::<4>().0)
        {
            *x = u32::from_le_bytes(*b);
        }
        self.at = 0;
        self.end = filled / 4;
        Ok(filled > 0)
    }

    /// The record at hand: its row and its last word.
    fn current(&mut self) -> io::Result<Option<(&[u32], u32)>> {
        if self.at == self.end && !self.fill()? {
            return Ok(None);
        }
        let record = &self.block[self.at..self.at + self.width + 1];
        Ok(Some((&record[..self.width], record[self.width])))
    }

    fn advance(&mut self) {
        self.at += self.width + 1;
    }
}

#[cfg(test)]
mod tests {
    use super::{Disk, MAX_RUNS, Probe, full};
    use std::io;

    /// Runs written in spills are answered in one pass, whatever run holds
    /// the row and whatever else was asked beside it.
    #[test]
    fn a_probe_is_answered_from_whatever_run_holds_its_row() {
        let dir = tempfile::tempdir().expect("a scratch directory");
        let mut disk = Disk::new(dir.path(), 2).expect("the disk");
        // Three spills: the states 0..4, 4..7, 7..9, rows in no order.
        let spills: [(u32, &[[u32; 2]]); 3] = [
            (0, &[[5, 0], [1, 0], [9, 0], [3, 0]]),
            (4, &[[3, 1], [7, 1], [2, 1]]),
            (7, &[[8, 2], [0, 2]]),
        ];
        for (from, rows) in spills {
            let records: Vec<(u32, &[u32], u32)> = rows
                .iter()
                .enumerate()
                .map(|(i, r)| (i as u32, r.as_slice(), i as u32 * 10))
                .collect();
            disk.spill(from, records).expect("the spill writes");
        }
        assert_eq!(disk.runs(), 3);
        assert_eq!(disk.bytes(), 9 * 12);
        // Every row is asked for, with rows nobody holds, in sorted order.
        let mut sorted: Vec<[u32; 2]> = vec![
            [5, 0],
            [1, 0],
            [9, 0],
            [3, 0],
            [3, 1],
            [7, 1],
            [2, 1],
            [8, 2],
            [0, 2],
            [4, 4],
            [9, 1],
            [6, 6],
        ];
        sorted.sort();
        let mut probes: Vec<Probe<'_>> = sorted
            .iter()
            .map(|r| Probe {
                row: r,
                found: None,
                at: (),
            })
            .collect();
        disk.probe(&mut probes).expect("the probe reads");
        let found: Vec<(&[u32; 2], Option<u32>)> = sorted
            .iter()
            .zip(&probes)
            .map(|(r, p)| (r, p.found))
            .collect();
        assert_eq!(
            found,
            vec![
                (&[0, 2], Some(8)),
                (&[1, 0], Some(1)),
                (&[2, 1], Some(6)),
                (&[3, 0], Some(3)),
                (&[3, 1], Some(4)),
                (&[4, 4], None),
                (&[5, 0], Some(0)),
                (&[6, 6], None),
                (&[7, 1], Some(5)),
                (&[8, 2], Some(7)),
                (&[9, 0], Some(2)),
                (&[9, 1], None),
            ]
        );
        // A row asked for twice is answered twice.
        let mut probes = [
            Probe {
                row: &[3, 1],
                found: None,
                at: (),
            },
            Probe {
                row: &[3, 1],
                found: None,
                at: (),
            },
        ];
        disk.probe(&mut probes).expect("the probe reads");
        assert_eq!([probes[0].found, probes[1].found], [Some(4), Some(4)]);
        // The records by number: the row and the parent of each state.
        for (from, rows) in spills {
            for (k, r) in rows.iter().enumerate() {
                let (row, parent) = disk.record(from + k as u32).expect("the record reads");
                assert_eq!((row.as_slice(), parent), (r.as_slice(), k as u32 * 10));
            }
        }
        // Nothing asked, nothing read.
        disk.probe::<()>(&mut []).expect("the empty probe");
        drop(disk);
        assert!(
            !dir.path()
                .join(format!("nixie-tla-{}", std::process::id()))
                .exists()
        );
    }

    /// Past `MAX_RUNS` the runs are one, and answer as the many did.
    #[test]
    fn the_runs_are_merged_into_one() {
        let dir = tempfile::tempdir().expect("a scratch directory");
        let mut disk = Disk::new(dir.path(), 1).expect("the disk");
        let mut from = 0;
        // `MAX_RUNS + 1` spills, each a run; the last one merges them.
        for k in 0..=MAX_RUNS {
            let rows: Vec<[u32; 1]> = (0..5)
                .map(|i| [u32::try_from(k + 17 * i).expect("small")])
                .collect();
            let records: Vec<(u32, &[u32], u32)> = rows
                .iter()
                .enumerate()
                .map(|(i, r)| (i as u32, r.as_slice(), u32::MAX))
                .collect();
            disk.spill(from, records).expect("the spill writes");
            from += rows.len() as u32;
            assert_eq!(
                disk.runs(),
                if k < MAX_RUNS { k + 1 } else { 1 },
                "after spill {k}"
            );
        }
        assert_eq!(from, 85);
        // Row `i` is run `i % 17`'s `i / 17`-th: state `5 × (i % 17) + i / 17`.
        let sorted: Vec<[u32; 1]> = (0..100).map(|i| [i as u32]).collect();
        let mut probes: Vec<Probe<'_>> = sorted
            .iter()
            .map(|r| Probe {
                row: r,
                found: None,
                at: (),
            })
            .collect();
        disk.probe(&mut probes).expect("the probe reads");
        for (i, p) in probes.iter().enumerate() {
            let expected = (i < 85).then_some(u32::try_from(i % 17 * 5 + i / 17).expect("small"));
            assert_eq!(p.found, expected, "row {i}");
        }
        // One run, and the states file; the runs it merged are gone.
        let files = std::fs::read_dir(dir.path().join(format!("nixie-tla-{}", std::process::id())))
            .map(|rd| rd.count())
            .expect("the directory lists");
        assert_eq!(files, 2);
        assert_eq!(disk.bytes(), 85 * 8);
    }

    /// The filter says "not held" only of a row that is not: every row
    /// spilled is held after one spill and after the rebuild the doubling
    /// asks for, and a row never spilled is not, bar the few it may be.
    #[test]
    fn a_spilled_row_is_held_and_a_new_one_is_not() {
        let dir = tempfile::tempdir().expect("a scratch directory");
        let mut disk = Disk::new(dir.path(), 1).expect("the disk");
        assert!(!disk.may_hold(&[7]), "nothing on the disk yet: certain");
        // Spills past the first size and its doublings: the filter is built
        // again from the runs, and holds every row.
        let mut from = 0u32;
        for _ in 0..12 {
            let rows: Vec<[u32; 1]> = (0..600).map(|i| [from + i]).collect();
            let records: Vec<(u32, &[u32], u32)> = rows
                .iter()
                .enumerate()
                .map(|(i, r)| (i as u32, r.as_slice(), u32::MAX))
                .collect();
            disk.spill(from, records).expect("the spill writes");
            from += 600;
        }
        assert!(disk.memory() > 0);
        for i in 0..from {
            assert!(disk.may_hold(&[i]), "row {i} is on the disk");
        }
        let amiss = (from..from + 100_000)
            .filter(|i| disk.may_hold(&[*i]))
            .count();
        assert!(amiss < 2_000, "{amiss} of 100,000 new rows held");
        disk = disk.with_always_held();
        assert!(disk.may_hold(&[u32::MAX]));
    }

    /// The disk full is said to be what it is, and nothing else is.
    #[test]
    fn a_full_disk_is_named() {
        assert!(full(&io::Error::new(
            io::ErrorKind::StorageFull,
            "no space"
        )));
        assert!(full(&io::Error::new(
            io::ErrorKind::WriteZero,
            "wrote nothing"
        )));
        assert!(!full(&io::Error::new(
            io::ErrorKind::PermissionDenied,
            "no"
        )));
        let dir = tempfile::tempdir().expect("a scratch directory");
        let mut disk = Disk::new(dir.path(), 1).expect("the disk").with_ceiling(8);
        disk.spill(0, vec![(0, &[7], 1)]).expect("one record fits");
        let e = disk
            .spill(1, vec![(0, &[8], 2)])
            .expect_err("past the ceiling");
        assert!(full(&e), "{e}");
        // A directory that is a file is refused before the first state.
        let file = dir.path().join("not-a-directory");
        std::fs::write(&file, b"").expect("writes");
        assert!(Disk::new(&file, 1).is_err());
    }
}
