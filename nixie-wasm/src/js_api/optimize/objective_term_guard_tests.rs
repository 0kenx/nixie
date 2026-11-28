//! `objective_term_guard_tests`: tests for `optimize`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use nixie_core::ast::TermManager;
use nixie_core::smtlib::{Command, parse_script};

#[test]
fn a_recursive_definition_never_parses_as_an_objective_term() {
    let mut terms = TermManager::new();
    let script = "(define-fun-rec f ((n Int)) Int (ite (<= n 0) 0 (f (- n 1))))";
    let commands = parse_script(script, &mut terms).expect("define-fun-rec parses");
    assert!(
        matches!(commands.last(), Some(Command::DefineFunsRec(_))),
        "a recursive definition must surface as its own command"
    );
    assert!(
        !matches!(commands.last(), Some(Command::Simplify(_))),
        "it must never reach parse_objective_term's accepted arm"
    );
}
