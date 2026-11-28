//! `tests`: tests for `lrat_check`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;

/// (a ∨ b), (¬a ∨ b), (a ∨ ¬b), (¬a ∨ ¬b) is UNSAT: resolving the first
/// two pairs on `a` gives `b` and `¬b`, resolving those gives the empty
/// clause. Hand-built as a well-formed LRAT proof (clause ids 1..4 are
/// the originals; 5 and 6 are the two intermediate resolvents; 7 is the
/// empty clause).
fn tiny_unsat_instance() -> (Vec<Vec<i32>>, &'static str) {
    let clauses = vec![vec![1, 2], vec![-1, 2], vec![1, -2], vec![-1, -2]];
    let lrat = "5 2 0 1 2 0\n6 -2 0 3 4 0\n7 0 5 6 0\n";
    (clauses, lrat)
}

#[test]
fn test_pr26_proof_lrat_check_accepts_valid_proof() {
    let (clauses, lrat) = tiny_unsat_instance();
    let report = check_lrat_proof(&clauses, lrat);
    assert!(report.verified, "failure: {:?}", report.failure);
    assert_eq!(report.additions_checked, 3);
}

#[test]
fn test_pr26_proof_lrat_check_rejects_bad_hint_reference() {
    let (clauses, _) = tiny_unsat_instance();
    // Hint 99 was never added.
    let lrat = "5 2 0 1 99 0\n";
    let report = check_lrat_proof(&clauses, lrat);
    assert!(!report.verified);
    assert!(
        report
            .failure
            .unwrap()
            .contains("does not reference a currently active clause")
    );
}

#[test]
fn test_pr26_proof_lrat_check_rejects_hint_that_is_not_unit() {
    let (clauses, _) = tiny_unsat_instance();
    // Clause 1 is (a ∨ b): neither literal is discharged by assuming
    // nothing, so it is not unit – this hint chain cannot derive `b`.
    let lrat = "5 2 0 1 0\n";
    let report = check_lrat_proof(&clauses, lrat);
    assert!(!report.verified);
}

#[test]
fn test_pr26_proof_lrat_check_rejects_use_after_delete() {
    let (clauses, _) = tiny_unsat_instance();
    // Delete clause 1 before it is used as hint 1's target.
    let lrat = "0 d 1 0\n5 2 0 1 2 0\n";
    let report = check_lrat_proof(&clauses, lrat);
    assert!(!report.verified);
    assert_eq!(report.deletions_applied, 1);
}

#[test]
fn test_pr26_proof_lrat_check_rejects_missing_empty_clause() {
    let (clauses, _) = tiny_unsat_instance();
    // Only derives the two intermediate units, never the empty clause.
    let lrat = "5 2 0 1 2 0\n6 -2 0 3 4 0\n";
    let report = check_lrat_proof(&clauses, lrat);
    assert!(!report.verified);
    assert!(report.failure.unwrap().contains("without ever deriving"));
}

#[test]
fn test_pr26_proof_lrat_check_accepts_original_empty_clause() {
    let clauses = vec![vec![1, 2], vec![]];
    let report = check_lrat_proof(&clauses, "");
    assert!(report.verified);
    assert_eq!(report.additions_checked, 0);
}

#[test]
fn test_pr26_proof_lrat_check_accepts_tautology_addition_mid_proof() {
    let (clauses, _) = tiny_unsat_instance();
    // Interpose an unrelated tautology, (a ∨ ¬a), with no hints, between
    // the two genuine derivation steps. Its own addition line must
    // verify trivially (its negation is self-contradictory before any
    // hint is even consulted) without disturbing the rest of the proof,
    // which still needs to go on to derive the empty clause.
    let lrat = "5 2 0 1 2 0\n9 1 -1 0 0\n6 -2 0 3 4 0\n7 0 5 6 0\n";
    let report = check_lrat_proof(&clauses, lrat);
    assert!(report.verified, "failure: {:?}", report.failure);
    assert_eq!(report.additions_checked, 4);
}

#[test]
fn test_pr26_proof_lrat_check_rejects_garbage_text() {
    let (clauses, _) = tiny_unsat_instance();
    let report = check_lrat_proof(&clauses, "not a valid lrat line at all\n");
    assert!(!report.verified);
}

#[test]
fn test_pr26_proof_lrat_check_tolerates_redundant_already_satisfied_hint() {
    let (clauses, _) = tiny_unsat_instance();
    // Hint 1 ((a ∨ b)) is already satisfied once `b` is assumed false and
    // `a`... actually simplest: reuse hint 1 twice, the second use is a
    // harmless no-op once it is already satisfied by an earlier
    // propagation (here, clause 1 is not yet satisfied, so exercise the
    // "skip already-true hint" path with a duplicate.
    let lrat = "5 2 0 1 1 2 0\n6 -2 0 3 4 0\n7 0 5 6 0\n";
    let report = check_lrat_proof(&clauses, lrat);
    assert!(report.verified, "failure: {:?}", report.failure);
}

#[test]
fn test_pr26_proof_lrat_check_files_roundtrip() {
    let dir = std::env::temp_dir().join(format!(
        "nixie_proof_lrat_check_files_{}_{}",
        std::process::id(),
        nixie_time::SystemTime::now()
            .duration_since(nixie_time::UNIX_EPOCH)
            .map(|d| d.as_nanos())
            .unwrap_or(0)
    ));
    fs::create_dir_all(&dir).expect("create temp dir");
    let cnf_path = dir.join("tiny.cnf");
    let lrat_path = dir.join("tiny.lrat");

    fs::write(&cnf_path, "p cnf 2 4\n1 2 0\n-1 2 0\n1 -2 0\n-1 -2 0\n").expect("write cnf");
    fs::write(&lrat_path, "5 2 0 1 2 0\n6 -2 0 3 4 0\n7 0 5 6 0\n").expect("write lrat");

    let report = check_lrat_files(&cnf_path, &lrat_path).expect("check files");
    assert!(report.verified, "failure: {:?}", report.failure);

    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn test_pr26_proof_lrat_check_deleting_an_unrelated_clause_does_not_break_a_valid_proof() {
    let (mut clauses, _) = tiny_unsat_instance();
    // A 5th original clause, (c), that the derivation never touches.
    clauses.push(vec![3]);
    // Delete it up front; the rest of the derivation is unaffected.
    let lrat = "0 d 5 0\n6 2 0 1 2 0\n7 -2 0 3 4 0\n8 0 6 7 0\n";
    let report = check_lrat_proof(&clauses, lrat);
    assert!(report.verified, "failure: {:?}", report.failure);
    assert_eq!(report.deletions_applied, 1);
    assert_eq!(report.additions_checked, 3);
}

fn unique_temp_dir(tag: &str) -> std::path::PathBuf {
    std::env::temp_dir().join(format!(
        "nixie_proof_lrat_check_{tag}_{}_{}",
        std::process::id(),
        nixie_time::SystemTime::now()
            .duration_since(nixie_time::UNIX_EPOCH)
            .map(|d| d.as_nanos())
            .unwrap_or(0)
    ))
}

/// Gatekeeper SK-2: a SATLIB-style CNF trailer (`%` followed by a lone
/// `0` and, in the wild, further junk like a repeated clause count or a
/// filename) must not be read as more clause content. Before the fix,
/// the trailing `0` line parsed as an empty *original* clause, and
/// `check_lrat_proof` treats any empty original clause as a complete
/// proof on its own – so a genuinely non-trivial formula with this
/// trailer would verify against literally any LRAT text, including an
/// empty one that derives nothing. The real formula here is UNSAT but
/// requires a real derivation; an empty proof must be rejected.
#[test]
fn test_pr26_proof_lrat_check_satlib_percent_trailer_is_not_read_as_an_empty_clause() {
    let dir = unique_temp_dir("satlib_trailer");
    fs::create_dir_all(&dir).expect("create temp dir");
    let cnf_path = dir.join("satlib.cnf");
    let lrat_path = dir.join("empty.lrat");

    fs::write(
        &cnf_path,
        "p cnf 2 4\n1 2 0\n-1 2 0\n1 -2 0\n-1 -2 0\n%\n0\n",
    )
    .expect("write cnf");
    fs::write(&lrat_path, "").expect("write empty lrat");

    let report = check_lrat_files(&cnf_path, &lrat_path).expect("parses cleanly");
    assert!(
        !report.verified,
        "an empty proof must not verify a formula that was never actually refuted"
    );

    // Same CNF, but with the real hand-built derivation from
    // `tiny_unsat_instance`: must verify, confirming the trailer did not
    // also corrupt the four genuine original clauses.
    let real_lrat_path = dir.join("real.lrat");
    fs::write(&real_lrat_path, "5 2 0 1 2 0\n6 -2 0 3 4 0\n7 0 5 6 0\n").expect("write real lrat");
    let report = check_lrat_files(&cnf_path, &real_lrat_path).expect("parses cleanly");
    assert!(report.verified, "failure: {:?}", report.failure);

    let _ = fs::remove_dir_all(&dir);
}

/// Gatekeeper SK-2: a clause token that is not a valid DIMACS literal
/// must be a hard parse error, not a silently-dropped token. Dropping it
/// would shorten the clause (strictly easier to satisfy than the input
/// actually says), letting the checker accept a proof that does not
/// actually refute the real formula.
#[test]
fn test_pr26_proof_lrat_check_unparseable_cnf_token_is_an_error() {
    let dir = unique_temp_dir("bad_token");
    fs::create_dir_all(&dir).expect("create temp dir");
    let cnf_path = dir.join("bad.cnf");
    let lrat_path = dir.join("whatever.lrat");
    fs::write(&cnf_path, "p cnf 2 1\n1 elephant 0\n").expect("write cnf");
    fs::write(&lrat_path, "").expect("write lrat");

    let result = check_lrat_files(&cnf_path, &lrat_path);
    match result {
        Err(LratCheckIoError::MalformedCnf(reason)) => {
            assert!(reason.contains("elephant"), "reason: {reason}");
        }
        other => panic!("expected LratCheckIoError::MalformedCnf, got {other:?}"),
    }

    let _ = fs::remove_dir_all(&dir);
}
