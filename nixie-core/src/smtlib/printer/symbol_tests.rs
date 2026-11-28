//! `symbol_tests`: tests for `printer`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;

#[test]
fn quotes_lexical_and_reserved_tokens() {
    for name in ["", "a b", "12", "1x", "a(b)", "é", "let", "_", "!"] {
        assert_eq!(format_symbol(name), format!("|{name}|"));
    }
    for name in ["x", "x!0", "+", "a-b", "@model"] {
        assert_eq!(format_symbol(name), name);
    }
}

#[test]
fn datatype_testers_quote_the_constructor_inside_the_index() {
    let mut manager = crate::ast::TermManager::new();
    let sort = manager.sorts.mk_datatype_sort("D");
    let arg = manager.mk_var("v x", sort);
    let tester = manager.mk_dt_tester("C x", arg);
    assert_eq!(
        Printer::new(&manager).print_term(tester),
        "((_ is |C x|) |v x|)"
    );
}
