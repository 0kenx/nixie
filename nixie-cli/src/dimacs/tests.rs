//! `tests`: tests for `dimacs`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;
use std::io::Cursor;

#[test]
fn test_parse_simple_dimacs() {
    let input = "c Simple SAT problem\np cnf 3 2\n1 -2 0\n2 3 -1 0\n";
    let cursor = Cursor::new(input);
    let cnf = DimacsCnf::parse(cursor).expect("test operation should succeed");

    assert_eq!(cnf.num_vars, 3);
    assert_eq!(cnf.clauses.len(), 2);
    assert_eq!(cnf.clauses[0], vec![1, -2]);
    assert_eq!(cnf.clauses[1], vec![2, 3, -1]);
    assert_eq!(cnf.comments.len(), 1);
}

#[test]
fn test_write_dimacs() {
    let mut cnf = DimacsCnf::new(2);
    cnf.clauses.push(vec![1, -2]);
    cnf.clauses.push(vec![2]);
    cnf.comments.push("Test problem".to_string());

    let mut output = Vec::new();
    cnf.write(&mut output)
        .expect("test operation should succeed");

    let output_str = String::from_utf8(output).expect("test operation should succeed");
    assert!(output_str.contains("c Test problem"));
    assert!(output_str.contains("p cnf 2 2"));
    assert!(output_str.contains("1 -2 0"));
    assert!(output_str.contains("2 0"));
}

#[test]
fn test_to_smtlib2() {
    let mut cnf = DimacsCnf::new(2);
    cnf.clauses.push(vec![1, -2]);
    cnf.clauses.push(vec![2]);

    let smtlib2 = cnf.to_smtlib2();
    assert!(smtlib2.contains("(set-logic QF_UF)"));
    assert!(smtlib2.contains("(declare-const v1 Bool)"));
    assert!(smtlib2.contains("(declare-const v2 Bool)"));
    assert!(smtlib2.contains("(assert (or v1 (not v2)))"));
    assert!(smtlib2.contains("(assert v2)"));
    assert!(smtlib2.contains("(check-sat)"));
}

#[test]
fn test_invalid_dimacs() {
    // Missing problem line
    let input = "1 -2 0\n";
    let cursor = Cursor::new(input);
    assert!(DimacsCnf::parse(cursor).is_err());

    // Invalid variable number
    let input = "p cnf 2 1\n1 -3 0\n";
    let cursor = Cursor::new(input);
    assert!(DimacsCnf::parse(cursor).is_err());

    // Wrong number of clauses
    let input = "p cnf 2 2\n1 -2 0\n";
    let cursor = Cursor::new(input);
    assert!(DimacsCnf::parse(cursor).is_err());
}

#[test]
fn test_clause_spanning_multiple_lines_is_one_clause() {
    // A single clause whose literals are split across several lines
    // must be parsed as ONE clause, not several.
    let input = "p cnf 3 1\n1 -2\n3 0\n";
    let cursor = Cursor::new(input);
    let cnf = DimacsCnf::parse(cursor).expect("multi-line clause should parse");
    assert_eq!(cnf.clauses.len(), 1);
    assert_eq!(cnf.clauses[0], vec![1, -2, 3]);
}

#[test]
fn test_multiple_clauses_spanning_lines() {
    // Two clauses, each spanning two lines.
    let input = "p cnf 4 2\n1 -2\n3 0\n-4 1\n2 0\n";
    let cursor = Cursor::new(input);
    let cnf = DimacsCnf::parse(cursor).expect("test should parse");
    assert_eq!(cnf.clauses.len(), 2);
    assert_eq!(cnf.clauses[0], vec![1, -2, 3]);
    assert_eq!(cnf.clauses[1], vec![-4, 1, 2]);
}

#[test]
fn test_empty_clause_is_falsum_not_dropped() {
    // A bare "0" clause means UNSAT (the empty clause / falsum) per the
    // DIMACS spec -- it must survive parsing rather than being silently
    // discarded.
    let input = "p cnf 1 1\n0\n";
    let cursor = Cursor::new(input);
    let cnf = DimacsCnf::parse(cursor).expect("empty clause should parse, not error");
    assert_eq!(cnf.clauses.len(), 1);
    assert!(cnf.clauses[0].is_empty());

    // And it must render as an explicit contradiction, not a vacuous
    // `(or)` or a dropped assertion.
    let smtlib2 = cnf.to_smtlib2();
    assert!(smtlib2.contains("(assert false)"));
    assert!(!smtlib2.contains("(assert (or))"));
}

#[test]
fn test_empty_clause_among_others() {
    let input = "p cnf 2 2\n1 2 0\n0\n";
    let cursor = Cursor::new(input);
    let cnf = DimacsCnf::parse(cursor).expect("test should parse");
    assert_eq!(cnf.clauses.len(), 2);
    assert_eq!(cnf.clauses[0], vec![1, 2]);
    assert!(cnf.clauses[1].is_empty());
}

#[test]
fn test_mid_line_zero_terminates_clause_not_treated_as_variable() {
    // "1 2 0 3 0" on one physical line is two clauses: [1, 2] and [3],
    // not a single clause containing a bogus "variable 0" literal.
    let input = "p cnf 3 2\n1 2 0 3 0\n";
    let cursor = Cursor::new(input);
    let cnf = DimacsCnf::parse(cursor).expect("test should parse");
    assert_eq!(cnf.clauses.len(), 2);
    assert_eq!(cnf.clauses[0], vec![1, 2]);
    assert_eq!(cnf.clauses[1], vec![3]);
}

#[test]
fn test_unterminated_clause_is_an_error() {
    // A trailing clause with no terminating 0 is malformed.
    let input = "p cnf 2 1\n1 2\n";
    let cursor = Cursor::new(input);
    let err = DimacsCnf::parse(cursor).expect_err("missing terminator should error");
    assert!(err.contains("Unterminated clause"));
}

#[test]
fn test_qdimacs_clause_spanning_multiple_lines() {
    let input = "p cnf 3 1\ne 1 2 0\na 3 0\n1 -2\n3 0\n";
    let cursor = Cursor::new(input);
    let qcnf = QDimacsCnf::parse(cursor).expect("test should parse");
    assert_eq!(qcnf.clauses.len(), 1);
    assert_eq!(qcnf.clauses[0], vec![1, -2, 3]);
}

#[test]
fn test_qdimacs_empty_clause_preserved() {
    let input = "p cnf 1 1\ne 1 0\n0\n";
    let cursor = Cursor::new(input);
    let qcnf = QDimacsCnf::parse(cursor).expect("test should parse");
    assert_eq!(qcnf.clauses.len(), 1);
    assert!(qcnf.clauses[0].is_empty());
    assert!(qcnf.to_smtlib2().contains("false"));
}

#[test]
fn test_parse_qdimacs() {
    let input = "c QBF example\np cnf 4 2\na 1 2 0\ne 3 4 0\n1 -2 3 0\n-1 2 -4 0\n";
    let cursor = Cursor::new(input);
    let qcnf = QDimacsCnf::parse(cursor).expect("test operation should succeed");

    assert_eq!(qcnf.num_vars, 4);
    assert_eq!(qcnf.quantifiers.len(), 2);
    assert_eq!(qcnf.quantifiers[0].quantifier, Quantifier::Universal);
    assert_eq!(qcnf.quantifiers[0].variables, vec![1, 2]);
    assert_eq!(qcnf.quantifiers[1].quantifier, Quantifier::Existential);
    assert_eq!(qcnf.quantifiers[1].variables, vec![3, 4]);
    assert_eq!(qcnf.clauses.len(), 2);
}

#[test]
fn test_write_qdimacs() {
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
    qcnf.write(&mut output)
        .expect("test operation should succeed");

    let output_str = String::from_utf8(output).expect("test operation should succeed");
    assert!(output_str.contains("p cnf 3 2"));
    assert!(output_str.contains("e 1 2 0"));
    assert!(output_str.contains("a 3 0"));
    assert!(output_str.contains("1 -2 0"));
    assert!(output_str.contains("2 3 0"));
}

#[test]
fn test_qdimacs_to_smtlib2() {
    let mut qcnf = QDimacsCnf::new(2);
    qcnf.quantifiers.push(QuantifierBlock {
        quantifier: Quantifier::Universal,
        variables: vec![1],
    });
    qcnf.quantifiers.push(QuantifierBlock {
        quantifier: Quantifier::Existential,
        variables: vec![2],
    });
    qcnf.clauses.push(vec![1, -2]);

    let smtlib2 = qcnf.to_smtlib2();
    assert!(smtlib2.contains("(set-logic UF)"));
    assert!(smtlib2.contains("(declare-const v1 Bool)"));
    assert!(smtlib2.contains("(declare-const v2 Bool)"));
    assert!(smtlib2.contains("forall"));
    assert!(smtlib2.contains("exists"));
    assert!(smtlib2.contains("(or v1 (not v2))"));
}
