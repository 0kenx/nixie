//! `tests`: tests for `dimacs`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;

#[test]
fn test_parse_simple_cnf() {
    let cnf = "c Simple test\n\
                   p cnf 3 2\n\
                   1 -3 0\n\
                   2 3 -1 0\n";

    let mut parser = DimacsParser::new();
    let mut solver = Solver::new();

    parser
        .parse_reader(cnf.as_bytes(), &mut solver)
        .expect("test operation should succeed");

    assert_eq!(parser.num_vars(), 3);
    assert_eq!(parser.num_clauses(), 2);
}

#[test]
fn test_parse_with_comments() {
    let cnf = "c This is a comment\n\
                   c Another comment\n\
                   p cnf 2 1\n\
                   c Comment in the middle\n\
                   1 2 0\n";

    let mut parser = DimacsParser::new();
    let mut solver = Solver::new();

    parser
        .parse_reader(cnf.as_bytes(), &mut solver)
        .expect("test operation should succeed");

    assert_eq!(parser.num_vars(), 2);
    assert_eq!(parser.num_clauses(), 1);
}

#[test]
fn test_write_cnf() {
    let mut buffer = Vec::new();
    let clauses = vec![
        vec![Lit::pos(Var::new(0)), Lit::neg(Var::new(2))],
        vec![
            Lit::pos(Var::new(1)),
            Lit::pos(Var::new(2)),
            Lit::neg(Var::new(0)),
        ],
    ];

    DimacsWriter::write_cnf_to(&mut buffer, 3, &clauses).expect("test operation should succeed");

    let output = String::from_utf8(buffer).expect("test operation should succeed");
    assert!(output.contains("p cnf 3 2"));
    assert!(output.contains("1 -3 0"));
    assert!(output.contains("2 3 -1 0"));
}

#[test]
fn test_roundtrip() {
    // Create a simple formula
    let original_clauses = vec![
        vec![Lit::pos(Var::new(0)), Lit::neg(Var::new(1))],
        vec![Lit::pos(Var::new(1)), Lit::neg(Var::new(2))],
        vec![Lit::pos(Var::new(2)), Lit::neg(Var::new(0))],
    ];

    // Write to buffer
    let mut buffer = Vec::new();
    DimacsWriter::write_cnf_to(&mut buffer, 3, &original_clauses)
        .expect("test operation should succeed");

    // Parse back
    let mut parser = DimacsParser::new();
    let mut solver = Solver::new();
    parser
        .parse_reader(buffer.as_slice(), &mut solver)
        .expect("test operation should succeed");

    assert_eq!(parser.num_vars(), 3);
    assert_eq!(parser.num_clauses(), 3);
}

// Regression: an empty clause (a lone `0`, as in cadical's
// test/cnf/false.cnf = `p cnf 0 1` / `0`) is the unsatisfiable unit and must
// be handed to the solver. The parser previously guarded clause emission
// with `!current_clause.is_empty()`, silently dropping empty clauses so
// this file parsed as clause-free and solved as SAT instead of UNSAT.
#[test]
fn test_parse_empty_clause_is_unsat() {
    let cnf = "p cnf 0 1\n0\n";
    let mut parser = DimacsParser::new();
    let mut solver = Solver::new();
    parser
        .parse_reader(cnf.as_bytes(), &mut solver)
        .expect("test operation should succeed");
    assert_eq!(solver.solve(), SolverResult::Unsat);
}

// An empty clause embedded among ordinary clauses must still flip a
// satisfiable formula to UNSAT (guards against the parser only handling a
// trailing empty clause).
#[test]
fn test_parse_empty_clause_in_middle_is_unsat() {
    // (x1) ∧ (empty) – satisfiable by x1=true except for the empty clause.
    let cnf = "p cnf 1 2\n1 0\n0\n";
    let mut parser = DimacsParser::new();
    let mut solver = Solver::new();
    parser
        .parse_reader(cnf.as_bytes(), &mut solver)
        .expect("test operation should succeed");
    assert_eq!(solver.solve(), SolverResult::Unsat);
}

// Byte-scanner parity with the previous line/token parser on the awkward
// shapes that motivated its quirks.
#[test]
fn test_parse_crlf_and_tabs() {
    let cnf = "c comment\r\np cnf 2 2\r\n1\t-2 0\r\n-1 2 0\r\n";
    let mut parser = DimacsParser::new();
    let mut solver = Solver::new();
    parser
        .parse_reader(cnf.as_bytes(), &mut solver)
        .expect("CRLF input parses");
    assert_eq!(parser.num_clauses(), 2);
}

#[test]
fn test_parse_no_trailing_newline() {
    let cnf = "p cnf 2 1\n1 2 0";
    let mut parser = DimacsParser::new();
    let mut solver = Solver::new();
    parser
        .parse_reader(cnf.as_bytes(), &mut solver)
        .expect("input without final newline parses");
    assert_eq!(parser.num_clauses(), 1);
}

#[test]
fn test_parse_percent_stops() {
    // SATLIB-style trailing garbage after `%` is ignored.
    let cnf = "p cnf 2 1\n1 2 0\n%\n0\n";
    let mut parser = DimacsParser::new();
    let mut solver = Solver::new();
    parser
        .parse_reader(cnf.as_bytes(), &mut solver)
        .expect("% terminates parsing");
    assert_eq!(parser.num_clauses(), 1);
}

#[test]
fn test_parse_plus_sign_literal() {
    let cnf = "p cnf 1 1\n+1 0";
    let mut parser = DimacsParser::new();
    let mut solver = Solver::new();
    parser
        .parse_reader(cnf.as_bytes(), &mut solver)
        .expect("leading + accepted like i32::from_str");
    assert_eq!(parser.num_clauses(), 1);
}

#[test]
fn test_parse_invalid_token_is_error() {
    let cnf = "p cnf 2 1\n1 x 0";
    let mut parser = DimacsParser::new();
    let mut solver = Solver::new();
    let err = parser
        .parse_reader(cnf.as_bytes(), &mut solver)
        .expect_err("invalid token rejected");
    assert!(
        matches!(err, DimacsError::Parse(ref msg) if msg.contains('x')),
        "error names the offending token: {err:?}"
    );
}

#[test]
fn test_parse_bare_digits_are_literals() {
    // Regression: an early draft of the byte scanner stripped a sign
    // prefix via `strip_prefix('+').or_else(|| strip_prefix('-'))`, whose
    // `None` fallthrough made every plain digit token fail to parse.
    let cnf = "p cnf 3 1\n1 -2 3 0";
    let mut parser = DimacsParser::new();
    let mut solver = Solver::new();
    parser
        .parse_reader(cnf.as_bytes(), &mut solver)
        .expect("plain digit tokens parse");
    assert_eq!(parser.num_vars(), 3);
}
#[test]
fn representation_limits_are_checked_before_allocation_or_output() {
    let mut parser = DimacsParser::new();
    parser.set_max_vars(usize::MAX);
    let mut solver = Solver::new();
    assert!(matches!(
        parser.parse_reader(b"p cnf 2147483648 0".as_slice(), &mut solver),
        Err(DimacsError::InvalidProblem)
    ));
    assert_eq!(solver.num_vars(), 0);
    // Exercise the conversion separately so a header guard cannot hide it.
    parser.num_vars = usize::MAX;
    assert!(matches!(
        parser.dimacs_to_lit(i32::MIN),
        Err(DimacsError::LiteralOutOfRange(_))
    ));
    for lit in [
        Lit::from_code(u32::MAX),
        Lit::from_code(u32::MAX - 1),
        Lit::pos(Var::new(1)),
    ] {
        let mut output = Vec::new();
        assert!(DimacsWriter::write_cnf_to(&mut output, 1, &[vec![lit]]).is_err());
        assert!(output.is_empty());
    }
}
