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
    assert!(matches!(
        check_literal(i32::MIN, usize::MAX),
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

// ---- the plain `DimacsCnf` representation and QDIMACS (moved from the CLI,
// ---- whose DIMACS command now reads through here; issues #62, #63)

#[test]
fn cnf_parse_simple_dimacs() {
    let cnf =
        DimacsCnf::parse(&b"c Simple SAT problem\np cnf 3 2\n1 -2 0\n2 3 -1 0\n"[..]).unwrap();
    assert_eq!(cnf.num_vars, 3);
    assert_eq!(cnf.num_clauses, 2);
    assert_eq!(cnf.clauses, vec![vec![1, -2], vec![2, 3, -1]]);
}

#[test]
fn cnf_write_dimacs() {
    let mut cnf = DimacsCnf {
        num_vars: 2,
        num_clauses: 0,
        clauses: vec![vec![1, -2], vec![2]],
    };
    cnf.num_clauses = cnf.clauses.len();
    let mut output = Vec::new();
    cnf.write(&mut output).unwrap();
    let text = String::from_utf8(output).unwrap();
    assert!(text.contains("p cnf 2 2"));
    assert!(text.contains("1 -2 0"));
    assert!(text.contains("2 0"));
}

#[test]
fn cnf_parse_refuses_malformed_files() {
    // Missing problem line: every literal is out of range without a header
    let err = DimacsCnf::parse(&b"1 -2 0\n"[..]).unwrap_err();
    assert!(matches!(err, DimacsError::LiteralOutOfRange(1)));
    // Header alone, no clause at all, is still refused its missing body
    let err = DimacsCnf::parse(&b"p cnf 1 1\n"[..]).unwrap_err();
    assert!(matches!(err, DimacsError::Parse(_)));
    // Invalid variable number
    assert!(DimacsCnf::parse(&b"p cnf 2 1\n1 -3 0\n"[..]).is_err());
    // Wrong number of clauses
    let err = DimacsCnf::parse(&b"p cnf 2 2\n1 -2 0\n"[..]).unwrap_err();
    assert!(matches!(err, DimacsError::Parse(_)));
}

#[test]
fn cnf_clause_spanning_multiple_lines_is_one_clause() {
    let cnf = DimacsCnf::parse(&b"p cnf 3 1\n1 -2\n3 0\n"[..]).unwrap();
    assert_eq!(cnf.clauses, vec![vec![1, -2, 3]]);
}

#[test]
fn cnf_multiple_clauses_spanning_lines() {
    let cnf = DimacsCnf::parse(&b"p cnf 4 2\n1 -2\n3 0\n-4 1\n2 0\n"[..]).unwrap();
    assert_eq!(cnf.clauses, vec![vec![1, -2, 3], vec![-4, 1, 2]]);
}

#[test]
fn cnf_empty_clause_is_falsum_not_dropped() {
    let cnf = DimacsCnf::parse(&b"p cnf 1 1\n0\n"[..]).unwrap();
    assert_eq!(cnf.clauses, vec![Vec::<i32>::new()]);
}

#[test]
fn cnf_empty_clause_among_others() {
    let cnf = DimacsCnf::parse(&b"p cnf 2 2\n1 2 0\n0\n"[..]).unwrap();
    assert_eq!(cnf.clauses, vec![vec![1, 2], vec![]]);
}

#[test]
fn cnf_mid_line_zero_terminates_clause_not_treated_as_variable() {
    let cnf = DimacsCnf::parse(&b"p cnf 3 2\n1 2 0 3 0\n"[..]).unwrap();
    assert_eq!(cnf.clauses, vec![vec![1, 2], vec![3]]);
}

#[test]
fn cnf_unterminated_clause_is_an_error() {
    let err = DimacsCnf::parse(&b"p cnf 2 1\n1 2\n"[..]).unwrap_err();
    assert!(matches!(err, DimacsError::Parse(msg) if msg.contains("Unterminated clause")));
}

#[test]
fn qdimacs_clause_spanning_multiple_lines() {
    let qcnf = QDimacsCnf::parse(&b"p cnf 3 1\ne 1 2 0\na 3 0\n1 -2\n3 0\n"[..]).unwrap();
    assert_eq!(qcnf.clauses, vec![vec![1, -2, 3]]);
}

#[test]
fn qdimacs_empty_clause_preserved() {
    let qcnf = QDimacsCnf::parse(&b"p cnf 1 1\ne 1 0\n0\n"[..]).unwrap();
    assert_eq!(qcnf.clauses, vec![Vec::<i32>::new()]);
}

#[test]
fn qdimacs_parse() {
    let qcnf = QDimacsCnf::parse(
        &b"c QBF example\np cnf 4 2\na 1 2 0\ne 3 4 0\n1 -2 3 0\n-1 2 -4 0\n"[..],
    )
    .unwrap();
    assert_eq!(qcnf.num_vars, 4);
    assert_eq!(qcnf.quantifiers.len(), 2);
    assert_eq!(qcnf.quantifiers[0].quantifier, Quantifier::Universal);
    assert_eq!(qcnf.quantifiers[0].variables, vec![1, 2]);
    assert_eq!(qcnf.quantifiers[1].quantifier, Quantifier::Existential);
    assert_eq!(qcnf.quantifiers[1].variables, vec![3, 4]);
    assert_eq!(qcnf.clauses, vec![vec![1, -2, 3], vec![-1, 2, -4]]);
}

#[test]
fn qdimacs_write() {
    let mut qcnf = QDimacsCnf::new(3);
    qcnf.quantifiers.push(QuantifierBlock {
        quantifier: Quantifier::Existential,
        variables: vec![1, 2],
    });
    qcnf.quantifiers.push(QuantifierBlock {
        quantifier: Quantifier::Universal,
        variables: vec![3],
    });
    qcnf.clauses.push(vec![1, -2]);
    qcnf.clauses.push(vec![2, 3]);
    let mut output = Vec::new();
    qcnf.write(&mut output).unwrap();
    let text = String::from_utf8(output).unwrap();
    assert!(text.contains("p cnf 3 2"));
    assert!(text.contains("e 1 2 0"));
    assert!(text.contains("a 3 0"));
    assert!(text.contains("1 -2 0"));
    assert!(text.contains("2 3 0"));
}
