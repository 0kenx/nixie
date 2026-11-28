//! `tests`: tests for `op`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;

/// Pins the load-bearing precedence values.
///
/// See the module docs: this test exists so that correcting the table
/// against SANY is a visible diff, not a silent behaviour change.
#[test]
fn precedence_table_is_pinned() {
    let cases: &[(&str, u8, u8)] = &[
        ("=>", 1, 1),
        ("<=>", 2, 2),
        ("/\\", 3, 3),
        ("\\/", 3, 3),
        ("=", 5, 5),
        ("\\in", 5, 5),
        ("@@", 6, 6),
        (":>", 7, 7),
        ("\\cup", 8, 8),
        ("..", 9, 9),
        ("+", 10, 10),
        ("-", 11, 11),
        ("*", 13, 13),
        ("^", 14, 14),
        (".", 17, 17),
    ];
    for &(sym, lo, hi) in cases {
        let info = infix_info(sym).expect("load-bearing operator must be in the table");
        assert_eq!((info.lo, info.hi), (lo, hi), "precedence drift for {sym}");
    }
    assert_eq!(prefix_info("~").map(|i| (i.lo, i.hi)), Some((4, 4)));
    assert_eq!(prefix_info("-.").map(|i| (i.lo, i.hi)), Some((12, 12)));
    assert_eq!(postfix_info("'").map(|i| (i.lo, i.hi)), Some((15, 15)));
}

#[test]
fn equal_precedence_ranges_overlap() {
    let eq = infix_info("=").expect("= is in the table");
    let lt = infix_info("<").expect("< is in the table");
    assert!(ranges_overlap(&eq, &lt), "a = b < c must be a conflict");

    let plus = infix_info("+").expect("+ is in the table");
    let times = infix_info("*").expect("* is in the table");
    assert!(!ranges_overlap(&plus, &times), "a + b * c is well-formed");
}

#[test]
fn right_bp_does_not_wrap_at_the_top_of_the_table() {
    let dot = infix_info(".").expect(". is in the table");
    assert_eq!(dot.right_bp(), 18);
}
