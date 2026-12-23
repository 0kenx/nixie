//! The memory limit (`--max-memory=SIZE`): what a run reads of its memory,
//! and where it checks it.
//!
//! # Why two readings
//!
//! What the operating system kills a run for is the process's resident size,
//! so that is what the limit is on: the size is read from the OS where it
//! says so (`/proc` on Linux) and nowhere else. It says nothing of what
//! *the search* holds, though – a number that is the search's own to read
//! and the one it can act on: its tables are counted as they grow
//! ([`super::compact`]'s `memory`), and what they hold past what they held
//! when the search began, on top of the resident size it began at, is what
//! the search takes as its own share ([`Memory::used`]). The first reading
//! is the guard; the second decides how much moves to the disk.
//!
//! # Where it is checked
//!
//! Between layers, on the calling thread, once the layer's handbacks are
//! gone and the search's tables are all it added: over the limit, the
//! earliest states move to the disk (`--disk`) or the search is `Unknown`
//! with its count and the reason. Within a layer, at every chunk of states
//! a thread takes: what the threads hold for the layer is counted in a
//! shared sum and a layer that outgrows the limit is halted, since a
//! layer's own work cannot move. After the preparation, the lowering's
//! tables gone: a specification that does not fit before its first state is
//! refused there rather than after an hour of search. In the search over the
//! full graph that a temporal property takes, after the product is built.

use std::sync::OnceLock;
use std::sync::atomic::{AtomicU64, Ordering};

/// The bytes the process holds, as the operating system counts them:
/// Linux's resident size, in bytes; `None` where the OS does not say.
#[allow(clippy::needless_return)] // the Linux block is a statement, the other the tail
pub(crate) fn resident() -> Option<u64> {
    #[cfg(target_os = "linux")]
    {
        let status = std::fs::read_to_string("/proc/self/status").ok()?;
        return status
            .lines()
            .find_map(|l| l.strip_prefix("VmRSS:"))
            .and_then(|r| r.split_whitespace().next())
            .and_then(|kb| kb.parse::<u64>().ok())
            .map(|kb| kb * 1024);
    }
    #[cfg(not(target_os = "linux"))]
    None
}

/// A size in bytes, as a message writes it: the largest of KB, MB, GB it is
/// at least one of.
pub fn describe_bytes(bytes: u64) -> String {
    let (unit, size): (&str, u64) = if bytes >= 1 << 30 {
        ("GB", 1 << 30)
    } else if bytes >= 1 << 20 {
        ("MB", 1 << 20)
    } else if bytes >= 1 << 10 {
        ("KB", 1 << 10)
    } else {
        return format!("{bytes} B");
    };
    format!("{:.2} {unit}", bytes as f64 / size as f64)
}

/// The limit a run was given, and what it reads of its memory.
pub(crate) struct Memory {
    /// The most the process may hold, in bytes.
    pub(crate) limit: u64,
    /// The resident size when the search's tables were first read, and what
    /// they held then: read once, by the first to ask.
    base: OnceLock<(u64, u64)>,
    /// The most the process held at a reading.
    peak: AtomicU64,
}

impl Memory {
    pub(crate) fn new(limit: u64) -> Self {
        Self {
            limit,
            base: OnceLock::new(),
            peak: AtomicU64::new(0),
        }
    }

    /// The search's memory when its tables hold `held` bytes: what the
    /// process held when they were first read, plus what they have grown by
    /// since. Before the first reading, the process's own resident size.
    pub(crate) fn used(&self, held: usize) -> u64 {
        let held = u64::try_from(held).unwrap_or(u64::MAX);
        self.base.get().map_or_else(
            || self.resident().unwrap_or(held),
            |&(then, held_then)| then.saturating_add(held).saturating_sub(held_then),
        )
    }

    /// Read the search's tables the first time: `held` is what they hold now.
    pub(crate) fn baseline(&self, held: usize) {
        let _ = self.base.set((
            self.resident().unwrap_or(0),
            u64::try_from(held).unwrap_or(u64::MAX),
        ));
    }

    /// The resident size now, as far as the OS says it.
    pub(crate) fn resident(&self) -> Option<u64> {
        let now = resident();
        if let Some(now) = now {
            self.peak.fetch_max(now, Ordering::Relaxed);
        }
        now
    }

    /// The most the process held at a reading.
    pub(crate) fn peak(&self) -> u64 {
        self.peak.load(Ordering::Relaxed)
    }

    /// Between layers: over the limit by either reading.
    pub(crate) fn over(&self, held: usize) -> bool {
        self.used(held) > self.limit || self.resident().is_some_and(|r| r > self.limit)
    }

    /// Within a layer, where `held` is what the search holds for it: its
    /// tables past the limit, or the process past the limit and grown since
    /// the layer began (`since`, its resident size then). What the search
    /// holds is read exactly; the resident size only as it grew, so that a
    /// free the allocator has not yet returned does not end the next layer.
    pub(crate) fn within(&self, held: usize, since: Option<u64>) -> bool {
        if self.used(held) > self.limit {
            return true;
        }
        self.resident()
            .is_some_and(|r| r > self.limit && since.is_none_or(|s| r > s))
    }

    /// What the search's tables should hold once states have moved to the
    /// disk: half the limit's worth of growth, that a layer may grow into
    /// the other half before the next spill.
    pub(crate) fn goal(&self) -> u64 {
        self.base.get().map_or(0, |&(then, held_then)| {
            (self.limit / 2)
                .saturating_add(held_then)
                .saturating_sub(then)
        })
    }

    /// Why the search stopped, with what was held.
    pub(crate) fn reason(&self, held: usize, when: &str) -> String {
        let resident = self.resident().map_or_else(
            || "the process's memory is not read on this system".to_string(),
            |r| format!("the process holds {}", describe_bytes(r)),
        );
        format!(
            "the memory limit of {} is reached {when}: {resident}, the search's own share of it {}",
            describe_bytes(self.limit),
            describe_bytes(self.used(held))
        )
    }
}

#[cfg(test)]
mod tests {
    use super::{Memory, describe_bytes, resident};

    #[test]
    fn a_size_is_written_in_its_largest_unit() {
        assert_eq!(describe_bytes(0), "0 B");
        assert_eq!(describe_bytes(1023), "1023 B");
        assert_eq!(describe_bytes(1 << 10), "1.00 KB");
        assert_eq!(describe_bytes((1 << 20) * 3 / 2), "1.50 MB");
        assert_eq!(describe_bytes(1 << 30), "1.00 GB");
        assert_eq!(describe_bytes(u64::MAX), "17179869184.00 GB");
    }

    /// The search's share is its growth over its first reading; the
    /// resident size, the guard, is what the OS says or nothing.
    #[test]
    fn the_share_is_the_growth_since_the_first_reading() {
        let m = Memory::new(1 << 30);
        m.baseline(100);
        let then = m.used(100);
        assert_eq!(m.used(1_000), then + 900);
        assert_eq!(m.goal(), (1 << 29) + 100 - then);
        assert!(!m.over(1_000), "a gigabyte is not over a gigabyte");
        assert!(m.peak() > 0 || resident().is_none());
        let small = Memory::new(1);
        small.baseline(0);
        assert!(small.over(0), "a byte of limit is over");
        assert!(small.within(1 << 40, None));
        assert!(resident().is_none_or(|r| r > 1 << 20));
        let said = small.reason(0, "in a test");
        assert!(
            said.starts_with("the memory limit of 1 B is reached in a test: "),
            "{said}"
        );
        assert!(said.contains("the search's own share of it"), "{said}");
    }
}
