//! `tests`: tests for `watched`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;
use crate::literal::Var;

#[test]
fn test_watch_lists() {
    let mut wl = WatchLists::new(5);

    let lit = Lit::pos(Var::new(0));
    let clause = ClauseId::new(0);
    let blocker = Lit::neg(Var::new(1));

    wl.add(lit, Watcher::new(clause, ClauseRef::null(), blocker));

    assert_eq!(wl.get(lit).len(), 1);
    #[cfg(any(
        feature = "bcp-groups",
        feature = "bcp-regions",
        feature = "clause-traffic"
    ))]
    assert_eq!(wl.get(lit)[0].clause, clause);
    assert_eq!(wl.get(lit)[0].blocker, blocker);
}
