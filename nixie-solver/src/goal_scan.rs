//! A DAG scan over a list of roots that is kept from one call to the next.
//!
//! The goal surveys – whether any assertion applies an uninterpreted
//! function to an integer term (`Solver::collect_int_uf_args`), whether any
//! holds a quantifier (`Context::goal_is_quantified`) – are pure
//! functions of the assertion roots and of terms, and a term does not
//! change.  So the survey's work over the roots it has already seen is the
//! same at the next check, and between two `pop`s the root list only
//! grows.  The #102 study measured these surveys rebuilding their `visited`
//! sets over the whole goal at every check: a tenth of the growing script
//! in hash-set inserts and rehashes.
//!
//! [`KeptDagScan`] keeps the terms a scan visited and the root list they
//! were reached from.  A root list the kept one is a prefix of continues
//! from the new roots; any other change – a `pop`, a rewrite, a reorder –
//! rebuilds from the empty set and visits every root again, exactly as the
//! unkept scan did.  The scan's accumulator (what it found) is the
//! caller's to keep beside it.

use crate::prelude::*;
use nixie_core::ast::TermId;

/// What [`KeptDagScan::new_roots`] decided about a scan's roots.
#[derive(Debug)]
pub(crate) enum Scan<'a> {
    /// The kept state stands; only these roots are new.
    Continue(&'a [TermId]),
    /// The kept state was dropped: every root is new and the caller's
    /// accumulator starts over.
    Rebuild,
}

/// The terms a scan visited, and the roots they were reached from.
#[derive(Debug, Default)]
pub(crate) struct KeptDagScan {
    roots: Vec<TermId>,
    visited: FxHashSet<TermId>,
}

impl KeptDagScan {
    /// What a scan of `roots` must visit: [`Scan::Continue`] with the roots
    /// beyond the kept list when `roots` extends it – the kept `visited`
    /// set and the caller's accumulator stand – or [`Scan::Rebuild`] with
    /// every root after the kept state was dropped, where the accumulator
    /// starts over too.  The scan records its visits in [`Self::visited`]
    /// and ends with [`Self::done`].
    pub(crate) fn new_roots<'a>(&mut self, roots: &'a [TermId]) -> Scan<'a> {
        // An empty kept list rebuilds too: the caller's accumulator then
        // starts over with the scan, as it does after a `pop`.
        if !self.roots.is_empty() && roots.starts_with(&self.roots) {
            return Scan::Continue(&roots[self.roots.len()..]);
        }
        self.roots.clear();
        self.visited.clear();
        Scan::Rebuild
    }

    /// The visited set, shared with the scans of the roots already kept.
    pub(crate) fn visited(&mut self) -> &mut FxHashSet<TermId> {
        &mut self.visited
    }

    /// `roots` was scanned whole: keep it as the list the next scan
    /// continues from.
    pub(crate) fn done(&mut self, roots: &[TermId]) {
        self.roots.clear();
        self.roots.extend_from_slice(roots);
    }

    /// Drop the kept state: the next scan rebuilds.
    pub(crate) fn clear(&mut self) {
        self.roots.clear();
        self.visited.clear();
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn ids(xs: &[u32]) -> Vec<TermId> {
        xs.iter().map(|&x| TermId::new(x)).collect()
    }

    /// A root list that extends the kept one continues at its new roots
    /// with the visited set kept; a list that shrank, changed or reorders
    /// rebuilds from the empty set.
    #[test]
    fn an_extending_root_list_continues_and_any_other_change_rebuilds() {
        let mut scan = KeptDagScan::default();
        let first = ids(&[1, 2, 3]);
        assert!(matches!(scan.new_roots(&first), Scan::Rebuild));
        scan.visited().extend(first.iter().copied());
        scan.done(&first);

        let extended = ids(&[1, 2, 3, 4, 5]);
        match scan.new_roots(&extended) {
            Scan::Continue(new) => assert_eq!(new, &extended[3..]),
            Scan::Rebuild => panic!("an extending root list continues"),
        }
        assert_eq!(scan.visited().len(), 3, "the kept set stands");
        scan.done(&extended);

        let shrunk = ids(&[1, 2]);
        assert!(matches!(scan.new_roots(&shrunk), Scan::Rebuild));
        assert!(scan.visited().is_empty(), "a rebuild drops the kept set");
        scan.done(&shrunk);

        let reordered = ids(&[2, 1]);
        assert!(matches!(scan.new_roots(&reordered), Scan::Rebuild));
        let same_length_other = ids(&[1, 4]);
        assert!(matches!(scan.new_roots(&same_length_other), Scan::Rebuild));
    }
}
