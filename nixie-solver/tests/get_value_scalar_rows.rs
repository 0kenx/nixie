//! `(get-value)` of bare declared scalars reads the publication once.
//!
//! A request whose every term is a declared constant of a scalar sort is
//! answered from the published model and from the rows `(get-model)` renders
//! once per publication (`context::model_fmt::get_value::ScalarRows`), where
//! the general path built the completion, the class values and two model
//! clones per request and rendered the whole model per unassigned constant.
//! These pins hold the fast path to the general path's answers: the same
//! readings as the batched request, the same spelling as `(get-model)`, and
//! the same behaviour at every command that starts a new publication.

use nixie_solver::Context;

fn run(script: &str) -> Vec<String> {
    let mut context = Context::new();
    context.execute_script(script).expect("script must execute")
}

/// Split one `(get-value)` response into its `(name value)` rows with the
/// pretty-printing collapsed: `"((a 1)\n (b 2))"` → `["(a 1)", "(b 2)"]`.
fn rows(response: &str) -> Vec<String> {
    let collapsed: String = response.split_whitespace().collect::<Vec<_>>().join(" ");
    let inner = collapsed
        .strip_prefix('(')
        .and_then(|rest| rest.strip_suffix(')'))
        .unwrap_or(&collapsed);
    let mut out = Vec::new();
    let mut depth = 0isize;
    let mut current = String::new();
    for ch in inner.chars() {
        match ch {
            '(' => {
                depth += 1;
                current.push(ch);
            }
            ')' => {
                depth -= 1;
                current.push(ch);
                if depth == 0 {
                    out.push(core::mem::take(&mut current));
                }
            }
            ' ' if depth == 0 => {}
            _ => current.push(ch),
        }
    }
    out
}

/// n unconstrained constants of the four scalar sorts, queried one
/// `(get-value)` each and in one batch: the same readings, name for name –
/// the sort default `(get-model)` prints for each.
#[test]
fn singleton_requests_match_the_batched_one() {
    for n in [1usize, 64, 300] {
        let mut script = String::from("(set-logic ALL)\n");
        for i in 0..n {
            let sort = match i % 4 {
                0 => "Int",
                1 => "Real",
                2 => "Bool",
                _ => "(_ BitVec 8)",
            };
            script.push_str(&format!("(declare-const x{i} {sort})\n"));
        }
        script.push_str("(check-sat)\n");
        script.push_str(&format!(
            "(get-value ({}))\n",
            (0..n)
                .map(|i| format!("x{i}"))
                .collect::<Vec<_>>()
                .join(" ")
        ));
        for i in 0..n {
            script.push_str(&format!("(get-value (x{i}))\n"));
        }
        let out = run(&script);
        assert!(out.len() >= 2 + n, "n = {n}: {out:?}");
        assert_eq!(out[0], "sat");
        // The batched response is pretty-printed one row per line; the
        // singleton responses follow it, one line each.
        let batch_end = (1..out.len())
            .find(|&k| out[k].trim_end().ends_with("))"))
            .unwrap_or_else(|| panic!("the batched response closes: {out:?}"));
        let batch = rows(&out[1..=batch_end].join(" "));
        assert_eq!(batch.len(), n, "n = {n}");
        let singles = &out[batch_end + 1..];
        assert_eq!(singles.len(), n, "n = {n}");
        for (i, row) in batch.iter().enumerate() {
            assert_eq!(
                rows(&singles[i]),
                vec![row.clone()],
                "n = {n}, constant {i}: the singleton reading is the batch's"
            );
        }
        if n >= 4 {
            assert_eq!(batch[0], "(x0 0)", "the Int default");
            assert_eq!(
                batch[1], "(x1 0.0)",
                "the Real default keeps its decimal point"
            );
            assert_eq!(batch[2], "(x2 false)");
            assert_eq!(batch[3], "(x3 #b00000000)");
        }
    }
}

/// An assigned scalar reads its model value, spelled as `(get-model)` spells
/// it, and a compound term in the same script takes the general path.
#[test]
fn assigned_scalars_read_their_values_as_get_model_prints_them() {
    let out = run("(set-logic ALL)\n\
         (declare-const b Bool)\n(declare-const r Real)\n(declare-const v (_ BitVec 8))\n\
         (declare-const y Int)\n\
         (assert b)\n(assert (= r (/ 3 2)))\n(assert (= v #x0f))\n(assert (= y 3))\n\
         (check-sat)\n(get-value (b))\n(get-value (r))\n(get-value (v))\n(get-value (y))\n\
         (get-value ((+ y 1)))\n(get-value (b r v y))\n(get-model)\n");
    assert_eq!(out[0], "sat");
    assert_eq!(rows(&out[1]), vec!["(b true)"]);
    assert_eq!(rows(&out[2]), vec!["(r (/ 3 2))"]);
    assert_eq!(rows(&out[3]), vec!["(v #x0f)"]);
    assert_eq!(rows(&out[4]), vec!["(y 3)"]);
    assert_eq!(
        rows(&out[5]),
        vec!["((+ y 1) 4)"],
        "a compound takes the general path"
    );
    assert_eq!(
        rows(&out[6]),
        vec!["(b true)", "(r (/ 3 2))", "(v #x0f)", "(y 3)"]
    );
    let model = out[7..].join(" ");
    for fragment in [
        "() Bool true)",
        "() Real (/ 3 2))",
        "() (_ BitVec 8) #b00001111)",
        "() Int 3)",
    ] {
        assert!(model.contains(fragment), "{model}");
    }
}

/// Every command that starts a new publication is read afresh: a new check,
/// a declaration after a check, a `set-option`, and a constant declared
/// inside a scope that is popped.  The readings are the general path's,
/// answer for answer (checked against it before the fast path existed).
#[test]
fn readings_follow_the_publication() {
    let out = run("(set-logic ALL)\n\
         (declare-const b Bool)\n(declare-const y Int)\n(assert (= y 3))\n\
         (push 1)\n(assert b)\n\
         (check-sat)\n(get-value (b))\n(get-value (y))\n\
         (push 1)\n(declare-const w Int)\n(get-value (w))\n(pop 2)\n(get-value (b))\n\
         (check-sat)\n(declare-const w Real)\n(get-value (w y))\n\
         (assert (= w 1))\n(check-sat)\n(get-value (w y))\n\
         (set-option :produce-models false)\n(get-value (w))\n\
         (declare-const z Int)\n(get-value (z w y))\n(check-sat)\n(get-value (z))\n\
         (assert (not b))\n(check-sat)\n(get-value (b))\n(get-value (w))\n");
    let expected = [
        "sat",
        "((b true))",
        "((y 3))",
        "(error \"No model available\")",
        "(error \"No model available\")",
        // The pop ended `sat` mode; a new check opens it again.
        "sat",
        // The scoped Int is gone. The new Real declaration has a Real default.
        "((w 0.0)\n (y 3))",
        "sat",
        "((w 1.0)\n (y 3))",
        "((w 1.0))",
        "((z 0)\n (w 1.0)\n (y 3))",
        "sat",
        "((z 0))",
        // `b` was reassigned by the new check; `w` keeps its value.
        "sat",
        "((b false))",
        "((w 1.0))",
    ];
    assert_eq!(out, expected);
}
