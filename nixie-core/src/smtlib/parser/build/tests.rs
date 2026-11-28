//! `tests`: tests for `build`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;
use crate::ast::TermManager;

/// Every operator name [`operand_plan`] recognises.
///
/// Kept in the same order as the plan table so the two can be diffed by
/// eye when an operator is added.
const PLANNED_OPS: &[&str] = &[
    // Fixed(1)
    "not",
    "abs",
    "to_real",
    "to_int",
    "exp",
    "log",
    "sin",
    "cos",
    "atan",
    "sqrt",
    "is_int",
    "bvnot",
    "bvneg",
    "bvnego",
    "fp.isNormal",
    "fp.isSubnormal",
    "fp.isZero",
    "fp.isInfinite",
    "fp.isNaN",
    "fp.isNegative",
    "fp.isPositive",
    "fp.abs",
    "fp.neg",
    "fp.to_real",
    "str.len",
    "str.is_digit",
    "str.to_code",
    "str.from_code",
    "str.to_int",
    "str.to.int",
    "int.to_str",
    "int.to.str",
    "str.from_int",
    "str.to_re",
    "str.to.re",
    "re.*",
    "re.+",
    "re.opt",
    "re.comp",
    // Fixed(2)
    "mod",
    "select",
    "bvult",
    "bvslt",
    "bvule",
    "bvsle",
    "bvugt",
    "bvsgt",
    "bvuge",
    "bvsge",
    "bvcomp",
    "bvuaddo",
    "bvsaddo",
    "bvusubo",
    "bvssubo",
    "bvumulo",
    "bvsmulo",
    "fp.rem",
    "fp.eq",
    "fp.lt",
    "fp.gt",
    "fp.leq",
    "fp.geq",
    "fp.min",
    "fp.max",
    "str.at",
    "str.contains",
    "str.prefixof",
    "str.suffixof",
    "str.in_re",
    "str.in.re",
    "re.diff",
    "re.range",
    // Fixed(3)
    "ite",
    "store",
    "fp",
    "str.substr",
    "str.indexof",
    "str.replace",
    "str.replace_all",
    "str.replace_re",
    "str.replace_re_all",
    // Variadic
    "and",
    "or",
    "=>",
    "xor",
    "=",
    "distinct",
    "+",
    "-",
    "*",
    "div",
    "/",
    "<",
    "<=",
    ">",
    ">=",
    "str.++",
    "str.<",
    "str.<=",
    "re.++",
    "re.union",
    "re.inter",
    // Variadic, `:left-associative` bit-vector operators
    "bvand",
    "bvor",
    "bvnand",
    "bvnor",
    "bvxor",
    "bvxnor",
    "bvadd",
    "bvsub",
    "bvmul",
    "bvudiv",
    "bvurem",
    "bvsdiv",
    "bvsrem",
    "bvsmod",
    "bvshl",
    "bvlshr",
    "bvashr",
    "concat",
];

/// The floating-point operators whose head consumes a rounding mode, with
/// the operand count each one takes after it.
const ROUNDED_OPS: &[(&str, usize)] = &[
    ("fp.add", 2),
    ("fp.sub", 2),
    ("fp.mul", 2),
    ("fp.div", 2),
    ("fp.sqrt", 1),
    ("fp.roundToIntegral", 1),
    ("fp.fma", 3),
];

/// The message `plan_mismatch` produces; reaching it means an operator has
/// an operand plan but no builder arm.
const MISMATCH: &str = "internal: no builder for planned operator";

/// A placeholder operand for `op`.
///
/// Bit-vector operators get a bit-vector because `try_mk_bv_concat`
/// returns a sort error for a width-less operand; everything else gets an
/// integer, which the builders that care about sorts reject through their
/// own error path.
fn placeholder(parser: &mut Parser<'_>, op: &str) -> TermId {
    if op.starts_with("bv") || *op == *"concat" {
        parser.manager.mk_bitvec(0, 8)
    } else {
        parser.manager.mk_int(0)
    }
}

/// An operator that [`operand_plan`] lists but whose `build_*` arm was
/// never written would reach users as an "internal:" parse error. Drive
/// every planned name into the builder that its plan selects and assert
/// none of them falls through.
///
/// The operands are deliberately loose placeholders: builders that care
/// reject them with their *own* message, which is exactly what
/// distinguishes a real operator from a missing arm.
#[test]
fn planned_operators_all_reach_a_builder() {
    for op in PLANNED_OPS {
        let mut manager = TermManager::new();
        let mut parser = Parser::new("", &mut manager);
        let x = placeholder(&mut parser, op);
        let plan = operand_plan(op).unwrap_or_else(|| panic!("{op} has no operand plan"));
        let result = match plan {
            Plan::Fixed(1) => parser.build_unary(op, x),
            Plan::Fixed(2) => parser.build_binary(op, x, x),
            Plan::Fixed(3) => parser.build_ternary(op, x, x, x),
            Plan::Fixed(n) => panic!("{op} has an unsupported fixed arity {n}"),
            Plan::Variadic => parser.build_variadic(op, &[x, x]),
        };
        if let Err(e) = result {
            assert!(
                !e.to_string().contains(MISMATCH),
                "{op} has an operand plan but no builder arm"
            );
        }
    }
}

/// The same guard for the rounding-mode family, which bypasses
/// [`operand_plan`] because its head consumes a token of its own.
///
/// Both rounding-mode spellings are driven: a literal mode must reach a
/// builder arm, and so must a *symbolic* one – the symbolic path calls the
/// very same arms once per mode through
/// [`Parser::expand_symbolic_rm`](super::Parser::expand_symbolic_rm), so an
/// operator missing an arm would surface as the same "internal:" error
/// there.
#[test]
fn rounded_operators_all_reach_a_builder() {
    for (op, arity) in ROUNDED_OPS {
        let mut manager = TermManager::new();
        let mut parser = Parser::new("", &mut manager);
        let x = parser.manager.mk_int(0);
        let args = vec![x; *arity];
        let mode = parser.manager.mk_rounding_mode(RoundingMode::RNE);
        for rm in [
            RmOperand::Concrete(RoundingMode::RNE),
            RmOperand::Symbolic(mode),
        ] {
            if let Err(e) = parser.build_fp_rounded(op, rm, &args) {
                assert!(
                    !e.to_string().contains(MISMATCH),
                    "{op} takes a rounding mode but has no builder arm ({rm:?})"
                );
            }
        }
    }
}

/// A name that is *not* a built-in must fall through to the declaration
/// tables rather than being claimed by the plan table.
#[test]
fn user_symbols_have_no_operand_plan() {
    for name in ["f", "my_fun", "bvmine", "str.mine", "cons", "head"] {
        assert!(
            operand_plan(name).is_none(),
            "{name} must not be treated as a built-in operator"
        );
    }
}

/// `(bvadd x8 y16)` and friends are sort errors in SMT-LIB, and Z3
/// rejects them at parse time. `TermManager::mk_bv_*` would silently
/// intern the term at the left operand's width, so the parser must be
/// the layer that says no.
#[test]
fn mixed_width_bv_binary_ops_are_rejected_at_parse_time() {
    for op in [
        "bvadd", "bvand", "bvult", "bvugt", "bvshl", "bvcomp", "bvudiv",
    ] {
        let script = format!(
            "(declare-const a (_ BitVec 8)) (declare-const b (_ BitVec 16)) \
                 (assert (= (_ bv0 1) (_ bv0 1))) (assert ({op} a b))"
        );
        let mut manager = TermManager::new();
        let err = crate::smtlib::parser::parse_script(&script, &mut manager)
            .expect_err("mixed widths must not parse");
        assert!(
            err.to_string().contains("same bit-vector width"),
            "{op}: unexpected error {err}"
        );
    }
}

/// A non-bit-vector operand under a bit-vector operator is a sort error,
/// not a term the theories should ever see.
#[test]
fn non_bv_operand_under_bv_op_is_rejected_at_parse_time() {
    let script = "(declare-const a (_ BitVec 8)) (assert (bvult a 3))";
    let mut manager = TermManager::new();
    let err = crate::smtlib::parser::parse_script(script, &mut manager)
        .expect_err("Int operand under bvult must not parse");
    assert!(
        err.to_string().contains("bit-vector sorts"),
        "unexpected error {err}"
    );
}

/// The rule must not over-fire: equal widths still parse, and `concat`
/// joins different widths by design.
#[test]
fn same_width_and_concat_still_parse() {
    let script = "(declare-const a (_ BitVec 8)) (declare-const b (_ BitVec 8)) \
                      (declare-const w (_ BitVec 16)) \
                      (assert (bvult (bvadd a b) a)) \
                      (assert (= (concat a b) w))";
    let mut manager = TermManager::new();
    let commands = crate::smtlib::parser::parse_script(script, &mut manager)
        .expect("well-sorted script must parse");
    assert_eq!(commands.len(), 5);
}
