//! The stack budget's end is this crate's own error (`nixie_base::stack`,
//! issue #270).
//!
//! A PlusCal algorithm's statements nest as deeply as its author wrote
//! them, and the translator's passes – parse, label, flatten, explode, emit
//! – walk that nesting recursively.  Past the budget a walk returns
//! stand-ins; a module translated over stand-ins is a truncated algorithm,
//! which is not an answer, so `translate_file` reports the budget instead.
//! The same module with the budget lifted translates, so what this pins is
//! the budget and not the input.

use nixie_base::stack::{RESERVE, StackBudget};
use nixie_tla_syntax::pcal::translate_file;

/// The budget is one per thread where the build has `std`; built alone this
/// crate resolves `nixie-base` without it, and the cells are shared – so the
/// two tests hold the budget one at a time in either build.
static ONE_AT_A_TIME: std::sync::Mutex<()> = std::sync::Mutex::new(());

/// An algorithm whose one step is `depth` nested conditionals.
fn module(depth: usize) -> String {
    let mut body = String::new();
    for i in 0..depth {
        body.push_str(&format!("if x < {i} then\n"));
    }
    body.push_str("skip;\n");
    for _ in 0..depth {
        body.push_str("else skip; end if;\n");
    }
    format!(
        "---- MODULE Deep ----\n(* --algorithm Deep\nvariables x = 0\nbegin\n  Step: {body}\nend algorithm; *)\n====\n"
    )
}

/// The thread the translations run on: 16 MiB, so that a refusal is the
/// budget's and never the stack's, whatever the build's frames weigh.
fn on_thread<R: Send + 'static>(body: impl FnOnce() -> R + Send + 'static) -> R {
    std::thread::Builder::new()
        .stack_size(16 << 20)
        .name("stack-budget".to_string())
        .spawn(body)
        .expect("a 16 MiB test thread should spawn")
        .join()
        .expect("a translation under the stack budget must not panic")
}

#[test]
fn a_deeply_nested_algorithm_translates_with_the_budget_lifted() {
    let _held = ONE_AT_A_TIME.lock().unwrap_or_else(|e| e.into_inner());
    on_thread(|| {
        StackBudget::set_limit(usize::MAX / 4);
        let out = translate_file(&module(1_000));
        assert!(
            out.is_ok(),
            "an algorithm within the budget lifted translates: {:?}",
            out.err()
        );
    });
}

#[test]
fn a_deeply_nested_algorithm_is_the_budget_s_error_once_it_is_spent() {
    let _held = ONE_AT_A_TIME.lock().unwrap_or_else(|e| e.into_inner());
    on_thread(|| {
        // 96 KiB of walk below the frame that set the budget.
        StackBudget::set_limit(96 * 1024 + RESERVE);
        StackBudget::reset_high_water();
        let out = translate_file(&module(1_000));
        let err = out.err().unwrap_or_else(|| {
            panic!(
                "no module is returned over stand-ins: the deepest walk spent {} KiB, {} levels refused",
                StackBudget::high_water() / 1024,
                StackBudget::refusals()
            )
        });
        assert!(
            err.to_string().contains("stack budget"),
            "the error names the budget: {err}"
        );
        assert!(
            StackBudget::high_water() >= 96 * 1024,
            "the walk was stopped by the budget"
        );
        assert!(
            !StackBudget::exhausted(),
            "the entry point took the refusal"
        );
    });
}
