//! `tests`: tests for `ml_tactic`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;

#[test]
fn begin_produces_recommendation_comment() {
    // Persist the model to a temp file so the test never touches the real
    // user config dir. The path is handed to the session directly rather
    // than through NIXIE_ML_MODEL: under `cargo test` the crate's unit
    // tests share one process, so changing its environment would race
    // with tests on other threads.
    let model = std::env::temp_dir().join(format!("nixie_ml_test_{}.json", std::process::id()));

    let mut ctx = Context::new();
    let session = begin_with_model_path(
        &mut ctx,
        "(declare-const x Int)\n(assert (> x 0))\n(check-sat)\n",
        Some(model.clone()),
    );
    assert!(
        session
            .comment()
            .contains("ml-tactic-selection: recommended"),
        "got: {}",
        session.comment()
    );
    // Recording an outcome must not panic.
    session.finish(true, Duration::from_millis(1));

    let _ = std::fs::remove_file(&model);
}
