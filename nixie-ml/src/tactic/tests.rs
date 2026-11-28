//! `tests`: tests for `tactic`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;

#[test]
fn test_tactic_selection() {
    let selection = TacticSelection::new(1, 0.8, 10.5);
    assert_eq!(selection.tactic_id, 1);
    assert_eq!(selection.confidence, 0.8);
}
