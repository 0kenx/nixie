//! `slack_debug_tests`: tests for `watched`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;

#[test]
fn pre_layout_pushes_land_in_fallback_and_len_counts_them() {
    let w = |r: usize| Watcher::new(ClauseId::new(r as u32), ClauseRef::NULL, Lit::from_code(7));
    let mut c = CsrWatchLists::default();
    let lit = Lit::from_code(30);
    c.push_overflow(lit, w(1));
    c.push_overflow(lit, w(2));
    c.push_overflow(lit, w(3));
    assert_eq!(c.len(lit), 3, "len must count pre-layout fallbacks");
    let (p, x) = c.spans(lit);
    assert_eq!((p.len(), x.len()), (0, 3));
}
