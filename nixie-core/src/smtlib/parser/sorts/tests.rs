//! `tests`: tests for `sorts`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::super::Parser;
use crate::ast::TermManager;
use crate::sort::SortKind;

/// `sort_id_to_string` renders `(Array ...)` with an explicit worklist.
/// It returns a plain `String`, so a depth cap could only ever have
/// produced a *different, wrong* sort name; recursing instead aborted the
/// process, and `SortManager::array` is `pub` and interns in constant
/// stack, so nothing bounds the depth an embedder can reach.
///
/// Runs on a 1 MiB stack: the assertion is that the call returns at all.
#[test]
fn sort_id_to_string_survives_a_hundred_thousand_array_levels() {
    let handle = std::thread::Builder::new()
        .stack_size(1 << 20)
        .spawn(|| {
            let mut manager = TermManager::new();
            let int_sort = manager.sorts.int_sort;
            let mut sort = int_sort;
            for _ in 0..100_000 {
                sort = manager.sorts.array(int_sort, sort);
            }
            let parser = Parser::new("", &mut manager);
            parser.sort_id_to_string(sort).len()
        })
        .expect("spawn");
    let len = handle.join().expect("worker thread must not overflow");
    assert_eq!(len, 100_000 * 11 + 3 + 100_000);
}

/// Semantic pin for the shapes the recursive version already handled.
#[test]
fn sort_id_to_string_output_is_unchanged_for_shallow_sorts() {
    let mut manager = TermManager::new();
    let int_sort = manager.sorts.int_sort;
    let bool_sort = manager.sorts.bool_sort;
    let bv = manager.sorts.bitvec(8);
    let inner = manager.sorts.array(bv, bool_sort);
    let nested = manager.sorts.array(int_sort, inner);
    let parser = Parser::new("", &mut manager);
    assert_eq!(parser.sort_id_to_string(int_sort), "Int");
    assert_eq!(parser.sort_id_to_string(bool_sort), "Bool");
    assert_eq!(parser.sort_id_to_string(bv), "(_ BitVec 8)");
    assert_eq!(
        parser.sort_id_to_string(nested),
        "(Array Int (Array (_ BitVec 8) Bool))"
    );
}

/// A sort *parameter* and a parametric sort application used to both
/// render as the literal string `"Unknown"` – two different sorts
/// collapsing onto one name, which `define-sort`/`define-fun` then stored
/// as the parameter's declared sort text. They now render honestly.
#[test]
fn parameter_and_parametric_sorts_render_their_real_names() {
    let mut manager = TermManager::new();
    let int_sort = manager.sorts.int_sort;
    // A sort parameter's name spur is minted by the *sort* manager in
    // every real producer (`mk_sort_parameter`,
    // `instantiate_parametric_sort`, `define_parametric_sort`) – build it
    // the same way here so the pin reflects reality.
    let param = manager.sorts.mk_sort_parameter("T");
    // A parametric sort's head name lives in the *sort* manager's own
    // interner, which is what `sort_id_to_string` must resolve it through.
    let list_spur = manager.sorts.intern_str("List");
    let list = manager.sorts.intern(SortKind::Parametric {
        name: list_spur,
        args: smallvec::smallvec![int_sort],
    });
    let parser = Parser::new("", &mut manager);
    assert_eq!(parser.sort_id_to_string(param), "T");
    assert_eq!(parser.sort_id_to_string(list), "(List Int)");
}

/// The SMT-LIB FloatingPoint theory declares `Float16` / `Float32` /
/// `Float64` / `Float128` as part of the theory's language – canonical
/// aliases of the indexed `(_ FloatingPoint eb sb)` sorts – and
/// essentially every QF_FP script declares its variables at one of these
/// names.  They used to fall through to the `Uninterpreted` fallback,
/// silently mistyping those variables into a fresh free sort that no FP
/// mechanism could reach: `(declare-const y Float32)` alongside
/// `(= y (fp.add RNE c c))` answered `unknown` where z3 says `sat`, because
/// `y`'s sort was `Uninterpreted("Float32")` while the `fp.add` term was
/// `(_ FloatingPoint 8 24)`.
#[test]
fn float_format_aliases_resolve_to_the_indexed_floatingpoint_sorts() {
    use super::super::{Command, parse_script};

    let mut manager = TermManager::new();
    let script = r#"
            (declare-const a Float16)
            (declare-const b Float32)
            (declare-const c Float64)
            (declare-const d Float128)
            (check-sat)
        "#;
    let commands = parse_script(script, &mut manager).expect("should parse the FP alias script");
    let expected = [
        ("a", "(_ FloatingPoint 5 11)"),
        ("b", "(_ FloatingPoint 8 24)"),
        ("c", "(_ FloatingPoint 11 53)"),
        ("d", "(_ FloatingPoint 15 113)"),
    ];
    for (command, (name, sort)) in commands.iter().zip(expected) {
        match command {
            Command::DeclareConst(n, s) => {
                assert_eq!(n, name);
                assert_eq!(
                    s, sort,
                    "the {name} alias must resolve to the indexed FP sort \
                         (a plain string like \"Float32\" here means it fell through to the \
                         Uninterpreted fallback)"
                );
            }
            other => panic!("expected DeclareConst, got {other:?}"),
        }
    }
}
