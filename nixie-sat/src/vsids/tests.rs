//! `tests`: tests for `vsids`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;

#[test]
fn test_vsids_basic() {
    let mut vsids = VSIDS::new(5);

    // All variables start with 0 activity
    assert_eq!(vsids.activity(Var::new(0)), 0.0);

    // Bump variable 2
    vsids.bump(Var::new(2));
    assert!(vsids.activity(Var::new(2)) > 0.0);

    // Variable 2 should be on top
    let max = vsids.pop_max().expect("test operation should succeed");
    assert_eq!(max, Var::new(2));
}

#[test]
fn test_vsids_ordering() {
    let mut vsids = VSIDS::new(5);

    // Bump variables with different amounts
    vsids.bump(Var::new(0));
    vsids.bump(Var::new(1));
    vsids.bump(Var::new(1));
    vsids.bump(Var::new(2));
    vsids.bump(Var::new(2));
    vsids.bump(Var::new(2));

    // Should come out in order of activity
    assert_eq!(
        vsids.pop_max().expect("test operation should succeed"),
        Var::new(2)
    );
    assert_eq!(
        vsids.pop_max().expect("test operation should succeed"),
        Var::new(1)
    );
    assert_eq!(
        vsids.pop_max().expect("test operation should succeed"),
        Var::new(0)
    );
}
