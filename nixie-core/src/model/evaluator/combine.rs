//! Pure operand combiners for the model evaluator.
//!
//! Everything here is a *function of already-evaluated operand values*: no
//! access to the model, the cache, or the term manager, and no recursion into
//! sub-terms. That separation is what lets [`super::ModelEvaluator::eval`] be a
//! flat loop over an explicit frame stack – the driver decides *when* an
//! operator's operands are available, this module decides *what* the operator
//! computes from them.
//!
//! Reference: Z3's `model_evaluator.cpp` splits the same way, with the
//! `model_evaluator_cfg` reduction hooks holding the per-operator semantics.

use super::EvalResult;
use crate::ast::eval_ops::{
    self, ArithOp, BoolOp, BvCmpOp, BvOp, CmpOp, NumericPolicy, eval_arith, eval_bool_op,
    eval_bv_binary, eval_bv_compare, eval_bv_not, eval_cmp, eval_distinct,
};
use crate::ast::{TermId, str_fold};
use crate::model::Value;
use crate::prelude::*;
use num_bigint::BigInt;
use num_rational::Rational64;
use num_traits::{CheckedAdd, CheckedDiv, CheckedMul, CheckedSub, ToPrimitive};

/// Extract the low 64-bit unsigned limb of a non-negative `BigInt` bit-vector
/// residue (exact for widths ≤ 64, matching `Value::BitVec`'s 64-bit ceiling).
fn bv_low_u64(v: &BigInt) -> u64 {
    v.iter_u64_digits().next().unwrap_or(0)
}

/// The SMT-LIB bitvector modulus mask for `width` bits, capped at the
/// 64-bit magnitude `Value::BitVec` can represent.
fn bv_mask(width: u32) -> u64 {
    let w = width.min(64);
    if w >= 64 { u64::MAX } else { (1u64 << w) - 1 }
}

/// Fixed-width (`i64` / `Rational64`) arithmetic policy for [`ModelEvaluator`].
struct Fixed64Numeric;

impl NumericPolicy for Fixed64Numeric {
    type Num = Value;
    type Error = EvalResult;

    fn zero(&self, _real_domain: bool) -> Value {
        Value::Int(0)
    }

    fn one(&self, _real_domain: bool) -> Value {
        Value::Int(1)
    }

    fn neg(&self, a: &Value, _real_domain: bool) -> Result<Value, EvalResult> {
        match a {
            Value::Int(n) => (*n)
                .checked_neg()
                .map(Value::Int)
                .ok_or_else(|| arith_overflow("Neg")),
            Value::Rational(r) => (*r.numer())
                .checked_neg()
                .map(|numer| from_rational_value(Rational64::new_raw(numer, *r.denom())))
                .ok_or_else(|| arith_overflow("Neg")),
            _ => Err(EvalResult::Error("Neg: expected number".to_string())),
        }
    }

    fn add(&self, a: &Value, b: &Value, _real_domain: bool) -> Result<Value, EvalResult> {
        match (a.as_rational(), b.as_rational()) {
            (Some(r1), Some(r2)) => r1
                .checked_add(&r2)
                .map(from_rational_value)
                .ok_or_else(|| arith_overflow("Add")),
            _ => Err(EvalResult::Error("Add: expected numbers".to_string())),
        }
    }

    fn sub(&self, a: &Value, b: &Value, _real_domain: bool) -> Result<Value, EvalResult> {
        match (a, b) {
            (Value::Int(x), Value::Int(y)) => (*x)
                .checked_sub(*y)
                .map(Value::Int)
                .ok_or_else(|| arith_overflow("Sub")),
            _ => match (a.as_rational(), b.as_rational()) {
                (Some(r1), Some(r2)) => r1
                    .checked_sub(&r2)
                    .map(from_rational_value)
                    .ok_or_else(|| arith_overflow("Sub")),
                _ => Err(EvalResult::Error("Sub: expected numbers".to_string())),
            },
        }
    }

    fn mul(&self, a: &Value, b: &Value, _real_domain: bool) -> Result<Value, EvalResult> {
        match (a.as_rational(), b.as_rational()) {
            (Some(r1), Some(r2)) => r1
                .checked_mul(&r2)
                .map(from_rational_value)
                .ok_or_else(|| arith_overflow("Mul")),
            _ => Err(EvalResult::Error("Mul: expected numbers".to_string())),
        }
    }

    fn div_euclid(&self, a: &Value, b: &Value) -> Result<Value, EvalResult> {
        let (Some(r1), Some(r2)) = (a.as_rational(), b.as_rational()) else {
            return Err(EvalResult::Error("Div: expected numbers".to_string()));
        };
        if r2 == Rational64::from_integer(0) {
            return Err(EvalResult::Error("Division by zero".to_string()));
        }
        if !r1.is_integer() || !r2.is_integer() {
            return Err(EvalResult::Error(
                "Div: integer division requires integer operands".to_string(),
            ));
        }
        r1.numer()
            .checked_div_euclid(*r2.numer())
            .map(Value::Int)
            .ok_or_else(|| EvalResult::Error("Div: result overflows i64".to_string()))
    }

    fn mod_euclid(&self, a: &Value, b: &Value) -> Result<Value, EvalResult> {
        let (Some(r1), Some(r2)) = (a.as_rational(), b.as_rational()) else {
            return Err(EvalResult::Error("Mod: expected numbers".to_string()));
        };
        if !r1.is_integer() || !r2.is_integer() {
            return Err(EvalResult::Error(
                "Mod: expected integer operands".to_string(),
            ));
        }
        let divisor = *r2.numer();
        if divisor == 0 {
            return Err(EvalResult::Error("Modulo by zero".to_string()));
        }
        r1.numer()
            .checked_rem_euclid(divisor)
            .map(Value::Int)
            .ok_or_else(|| EvalResult::Error("Mod: result overflows i64".to_string()))
    }

    fn div_real(&self, a: &Value, b: &Value) -> Result<Value, EvalResult> {
        let (Some(r1), Some(r2)) = (a.as_rational(), b.as_rational()) else {
            return Err(EvalResult::Error("Div: expected numbers".to_string()));
        };
        if r2 == Rational64::from_integer(0) {
            return Err(EvalResult::Error("Division by zero".to_string()));
        }
        r1.checked_div(&r2)
            .map(from_rational_value)
            .ok_or_else(|| arith_overflow("Div"))
    }

    fn arity_error(&self, op: ArithOp, got: usize) -> EvalResult {
        EvalResult::Error(format!("internal: {got} operands for {op:?}"))
    }
}

/// The common width and the two magnitudes of a binary bit-vector operator,
/// or the error the operator reports for operands it cannot use.
fn bv_operands(a: &Value, b: &Value, op: &str) -> Result<(u32, u64, u64), EvalResult> {
    match (a, b) {
        (Value::BitVec(w1, v1), Value::BitVec(w2, v2)) => {
            if w1 == w2 {
                Ok((*w1, *v1, *v2))
            } else {
                Err(EvalResult::Error(format!("{op}: width mismatch")))
            }
        }
        _ => Err(EvalResult::Error(format!("{op}: expected bitvectors"))),
    }
}

/// Normalize a rational result: an integral rational is reported as
/// `Value::Int`, matching the arithmetic arms of the recursive evaluator.
fn from_rational_value(r: Rational64) -> Value {
    if *r.denom() == 1 {
        Value::Int(*r.numer())
    } else {
        Value::Rational(r)
    }
}

fn from_rational(r: Rational64) -> EvalResult {
    EvalResult::Ok(from_rational_value(r))
}

/// The error an arithmetic operator reports when its exact result is not
/// representable.
///
/// `Value` arithmetic is fixed width – `i64` integers and `Rational64` reals –
/// so an overflowing result has no faithful `Value`. Every arithmetic arm is
/// written with `checked_*` so that this is what the caller gets, in *both*
/// build profiles: an unchecked `+`/`-`/`*` aborts a debug build with `attempt
/// to … with overflow` and, in release, silently wraps to a wrong model value,
/// which is worse. Same contract as the `IntConst` / `BitVecConst` arms of
/// [`super::ModelEvaluator::open`].
pub(super) fn arith_overflow(op: &str) -> EvalResult {
    EvalResult::Error(format!(
        "{op}: result is not representable in the fixed-width arithmetic \
         ModelEvaluator uses (i64 integers, Rational64 reals)"
    ))
}

/// A fixed-arity operator: everything whose operands the driver evaluates
/// eagerly, left to right, before combining them.
///
/// The n-ary and short-circuiting operators (`and`, `or`, `distinct`, `+`,
/// `*`, `ite`) are *not* here – their evaluation order depends on the operand
/// values, so they live in the driver's [`super::Op`] instead.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(super) enum EagerKind {
    /// `not`
    Not,
    /// `xor`
    Xor,
    /// `=>`
    Implies,
    /// `=`
    Eq,
    /// `-` (binary)
    Sub,
    /// `div` (`int_sorted`) or `/`
    Div {
        /// Whether the numerator's *sort* is Int, which selects Euclidean
        /// integer division over exact rational division.
        int_sorted: bool,
    },
    /// `mod`
    Mod,
    /// unary `-`
    Neg,
    /// `<` – also used for `>` with the operands swapped.
    Lt,
    /// `<=` – also used for `>=` with the operands swapped.
    Le,
    /// `bvnot`
    BvNot,
    /// One of the binary bit-vector operators.
    BvBin(BvBinOp),
    /// `concat`
    BvConcat,
    /// `((_ extract high low) arg)`
    BvExtract {
        /// High bit index, inclusive.
        high: u32,
        /// Low bit index, inclusive.
        low: u32,
    },
    /// `select`
    Select,
    /// `store`
    Store,
    /// `str.len`
    StrLen,
    /// `str.++`
    StrConcat,
    /// `str.at`
    StrAt,
    /// `str.contains`
    StrContains,
    /// `str.substr`
    StrSubstr,
    /// `str.indexof`
    StrIndexOf,
    /// `str.<` (`strict`) or `str.<=`
    StrOrder {
        /// `true` for `str.<`, `false` for `str.<=`.
        strict: bool,
    },
    /// `str.to_code`
    StrToCode,
    /// `str.from_code`
    StrFromCode,
}

/// Combine the operands of a fixed-arity operator.
///
/// `operands` are the operator's argument term ids (needed by the one arm
/// that reports a sub-term as undefined) and `values` are their evaluated
/// values, in the same order. The caller only reaches this function when
/// *every* operand evaluated to a `Value`; failures are resolved by the
/// driver before it gets here.
pub(super) fn combine_eager(kind: &EagerKind, operands: &[TermId], values: &[Value]) -> EvalResult {
    let arith_result = |op: ArithOp| -> EvalResult {
        match eval_arith(&Fixed64Numeric, op, values, false) {
            Ok(v) => EvalResult::Ok(v),
            Err(e) => e,
        }
    };
    match (kind, values) {
        // ======== Boolean ========
        (EagerKind::Not, [a]) => match a {
            Value::Bool(b) => {
                EvalResult::Ok(Value::Bool(eval_bool_op(BoolOp::Not, &[*b]).unwrap_or(!b)))
            }
            _ => EvalResult::Error("Not: expected bool".to_string()),
        },
        (EagerKind::Xor, [a, b]) => match (a, b) {
            (Value::Bool(x), Value::Bool(y)) => EvalResult::Ok(Value::Bool(
                eval_bool_op(BoolOp::Xor, &[*x, *y]).unwrap_or(x ^ y),
            )),
            _ => EvalResult::Error("Xor: expected bools".to_string()),
        },
        (EagerKind::Implies, [a, b]) => match (a, b) {
            (Value::Bool(x), Value::Bool(y)) => EvalResult::Ok(Value::Bool(
                eval_bool_op(BoolOp::Implies, &[*x, *y]).unwrap_or(!x || *y),
            )),
            _ => EvalResult::Error("Implies: expected bools".to_string()),
        },
        (EagerKind::Eq, [a, b]) => EvalResult::Ok(Value::Bool(a == b)),

        // ======== Arithmetic ========
        (EagerKind::Sub, [_, _]) => arith_result(ArithOp::Sub),
        (EagerKind::Div { int_sorted }, [_, _]) => arith_result(ArithOp::Div {
            int_sorted: *int_sorted,
        }),
        (EagerKind::Mod, [_, _]) => arith_result(ArithOp::Mod),
        (EagerKind::Neg, [_]) => arith_result(ArithOp::Neg),
        (EagerKind::Lt, [a, b]) => match (a.as_rational(), b.as_rational()) {
            (Some(r1), Some(r2)) => EvalResult::Ok(Value::Bool(
                eval_cmp(CmpOp::Lt, r1.cmp(&r2), Some(false)).unwrap_or(false),
            )),
            _ => EvalResult::Error("Lt: expected numbers".to_string()),
        },
        (EagerKind::Le, [a, b]) => match (a.as_rational(), b.as_rational()) {
            (Some(r1), Some(r2)) => EvalResult::Ok(Value::Bool(
                eval_cmp(CmpOp::Le, r1.cmp(&r2), Some(false)).unwrap_or(false),
            )),
            _ => EvalResult::Error("Le: expected numbers".to_string()),
        },

        // ======== Bitvectors ========
        (EagerKind::BvNot, [a]) => match a {
            Value::BitVec(w, v) => {
                let res = eval_bv_not(&BigInt::from(*v), *w).map_or(0, |(out, _)| bv_low_u64(&out));
                EvalResult::Ok(Value::BitVec(*w, res))
            }
            _ => EvalResult::Error("BvNot: expected bitvector".to_string()),
        },
        (EagerKind::BvExtract { high, low }, [a]) => match a {
            Value::BitVec(w, v) => {
                if high < low {
                    return EvalResult::Error("BvExtract: high < low".to_string());
                }
                let Some(width) = (high - low).checked_add(1) else {
                    return EvalResult::Error("BvExtract: result width overflows u32".to_string());
                };
                let extracted = eval_ops::eval_bv_extract(*high, *low, &BigInt::from(*v), *w)
                    .map_or_else(
                        || v.wrapping_shr(*low) & bv_mask(width),
                        |(out, _)| bv_low_u64(&out),
                    );
                EvalResult::Ok(Value::BitVec(width, extracted))
            }
            _ => EvalResult::Error("BvExtract: expected bitvector".to_string()),
        },
        (EagerKind::BvBin(op), [a, b]) => combine_bv_binary(*op, a, b),
        (EagerKind::BvConcat, [a, b]) => match (a, b) {
            // The combined width must still fit in the 64-bit magnitude
            // `Value::BitVec` represents; wider results surface an explicit
            // error rather than a silently truncated value.
            (Value::BitVec(w1, v1), Value::BitVec(w2, v2)) => match (*w1).checked_add(*w2) {
                Some(result_width) if result_width <= 64 => {
                    let combined = eval_bv_binary(
                        BvOp::Concat,
                        &BigInt::from(*v1),
                        *w1,
                        &BigInt::from(*v2),
                        *w2,
                    )
                    .map_or_else(|| v1.wrapping_shl(*w2) | v2, |(out, _)| bv_low_u64(&out));
                    EvalResult::Ok(Value::BitVec(result_width, combined))
                }
                Some(result_width) => EvalResult::Error(format!(
                    "BvConcat: result width {result_width} exceeds the 64-bit \
                     magnitude ModelEvaluator can represent"
                )),
                None => EvalResult::Error("BvConcat: result width overflows u32".to_string()),
            },
            _ => EvalResult::Error("BvConcat: expected bitvectors".to_string()),
        },

        // ======== Arrays ========
        //
        // `select` looks up the index in the array's exception list (most
        // recently `store`d entry wins), falling back to the array's default
        // value.
        (EagerKind::Select, [array, index]) => match array {
            Value::Array(default, excs) => {
                for (k, v) in excs.iter().rev() {
                    if k == index {
                        return EvalResult::Ok(v.clone());
                    }
                }
                EvalResult::Ok((**default).clone())
            }
            _ => EvalResult::Error("Select: expected array".to_string()),
        },
        // `store` produces a new array value with `(index, value)` appended as
        // the newest exception on top of the evaluated base array – `select`
        // resolves ties by walking the exception list from the end, so this
        // correctly shadows any prior binding for the same index without
        // needing to search-and-replace here.
        (EagerKind::Store, [array, index, value]) => match array {
            Value::Array(default, excs) => {
                let mut excs = excs.clone();
                excs.push((index.clone(), value.clone()));
                EvalResult::Ok(Value::Array(default.clone(), excs))
            }
            _ => EvalResult::Error("Store: expected array".to_string()),
        },

        // ======== Strings ========
        (EagerKind::StrLen, [a]) => match a {
            // SMT-LIB counts Unicode codepoints, not UTF-8 bytes.
            Value::String(s) => match i64::try_from(s.chars().count()) {
                Ok(len) => EvalResult::Ok(Value::Int(len)),
                Err(_) => arith_overflow("StrLen"),
            },
            _ => EvalResult::Error("StrLen: expected string".to_string()),
        },
        (EagerKind::StrConcat, [a, b]) => match (a, b) {
            (Value::String(s1), Value::String(s2)) => {
                EvalResult::Ok(Value::String(s1.clone() + s2.as_str()))
            }
            _ => EvalResult::Error("StrConcat: expected strings".to_string()),
        },
        (EagerKind::StrAt, [s, i]) => match (s, i) {
            // The single-codepoint substring at codepoint offset `i`, or `""`
            // if `i` is out of `[0, |s|)`. An offset that does not even fit
            // `usize` is out of range by definition, so it takes the same
            // branch instead of being truncated into a valid-looking one.
            (Value::String(s), Value::Int(idx)) => match usize::try_from(*idx) {
                Ok(idx) => match s.chars().nth(idx) {
                    Some(c) => EvalResult::Ok(Value::String(c.to_string())),
                    None => EvalResult::Ok(Value::String(String::new())),
                },
                Err(_) => EvalResult::Ok(Value::String(String::new())),
            },
            _ => EvalResult::Error("StrAt: expected (string, int)".to_string()),
        },
        (EagerKind::StrContains, [s, sub]) => match (s, sub) {
            (Value::String(h), Value::String(n)) => EvalResult::Ok(Value::Bool(h.contains(n))),
            _ => EvalResult::Error("StrContains: expected strings".to_string()),
        },
        (EagerKind::StrSubstr, [s, start, len]) => combine_str_substr(s, start, len),
        (EagerKind::StrIndexOf, [h, n, start]) => combine_str_indexof(h, n, start),
        (EagerKind::StrOrder { strict }, [lhs, rhs]) => match (lhs, rhs) {
            // The order is the lexicographic extension of the numerical order
            // on code points; `crate::ast::str_fold` holds the single
            // definition of it, so the model evaluator, the term builders and
            // the string theory's ground evaluator cannot disagree.
            (Value::String(a), Value::String(b)) => {
                let holds = if *strict {
                    str_fold::str_lt(a, b)
                } else {
                    str_fold::str_le(a, b)
                };
                EvalResult::Ok(Value::Bool(holds))
            }
            _ => EvalResult::Error("str.< / str.<=: expected strings".to_string()),
        },
        (EagerKind::StrToCode, [s]) => match s {
            // Every result is either `-1` or a code point bounded by
            // `MAX_CODE_POINT`, so it always fits `i64`.
            Value::String(value) => match str_fold::str_to_code(value).to_i64() {
                Some(code) => EvalResult::Ok(Value::Int(code)),
                None => EvalResult::Error("str.to_code: code point out of range".to_string()),
            },
            _ => EvalResult::Error("str.to_code: expected a string".to_string()),
        },
        (EagerKind::StrFromCode, [n]) => match n {
            Value::Int(code) => match str_fold::str_from_code(&BigInt::from(*code)) {
                str_fold::FromCode::Char(c) => {
                    let mut text = String::new();
                    text.push(c);
                    EvalResult::Ok(Value::String(text))
                }
                str_fold::FromCode::Empty => EvalResult::Ok(Value::String(String::new())),
                // A surrogate code point is inside the alphabet but not
                // representable as a Rust `char`; rather than fabricate `""`
                // (which has the wrong length) report the *operand* term as
                // undefined, so the caller keeps an honest `unknown`.
                str_fold::FromCode::Unrepresentable => match operands.first() {
                    Some(operand) => EvalResult::Undefined(*operand),
                    None => {
                        EvalResult::Error("internal: str.from_code without an operand".to_string())
                    }
                },
            },
            _ => EvalResult::Error("str.from_code: expected an integer".to_string()),
        },

        // The driver builds each frame with the arity its operator declares
        // (see `Frame::unary` / `binary` / `ternary`), so a mismatch here is an
        // internal inconsistency rather than anything a caller can provoke.
        _ => EvalResult::Error(format!("internal: {} operands for {kind:?}", values.len())),
    }
}

/// The binary bit-vector operators, which all share the same operand shape
/// (two same-width bit-vectors) and therefore the same failure messages.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(super) enum BvBinOp {
    /// `bvand`
    And,
    /// `bvor`
    Or,
    /// `bvxor`
    Xor,
    /// `bvadd`
    Add,
    /// `bvsub`
    Sub,
    /// `bvmul`
    Mul,
    /// `bvudiv`
    Udiv,
    /// `bvsdiv`
    Sdiv,
    /// `bvurem`
    Urem,
    /// `bvsrem`
    Srem,
    /// `bvshl`
    Shl,
    /// `bvlshr`
    Lshr,
    /// `bvashr`
    Ashr,
    /// `bvult`
    Ult,
    /// `bvule`
    Ule,
    /// `bvslt`
    Slt,
    /// `bvsle`
    Sle,
}

impl BvBinOp {
    /// The operator name used in this operator's error messages.
    fn name(self) -> &'static str {
        match self {
            BvBinOp::And => "BvAnd",
            BvBinOp::Or => "BvOr",
            BvBinOp::Xor => "BvXor",
            BvBinOp::Add => "BvAdd",
            BvBinOp::Sub => "BvSub",
            BvBinOp::Mul => "BvMul",
            BvBinOp::Udiv => "BvUdiv",
            BvBinOp::Sdiv => "BvSdiv",
            BvBinOp::Urem => "BvUrem",
            BvBinOp::Srem => "BvSrem",
            BvBinOp::Shl => "BvShl",
            BvBinOp::Lshr => "BvLshr",
            BvBinOp::Ashr => "BvAshr",
            BvBinOp::Ult => "BvUlt",
            BvBinOp::Ule => "BvUle",
            BvBinOp::Slt => "BvSlt",
            BvBinOp::Sle => "BvSle",
        }
    }
}

/// Combine a binary bit-vector operator's operand values via
/// [`crate::ast::eval_ops`].
fn combine_bv_binary(op: BvBinOp, a: &Value, b: &Value) -> EvalResult {
    let (w, v1, v2) = match bv_operands(a, b, op.name()) {
        Ok(operands) => operands,
        Err(e) => return e,
    };
    let lhs = BigInt::from(v1);
    let rhs = BigInt::from(v2);
    let bv_op = match op {
        BvBinOp::And => BvOp::And,
        BvBinOp::Or => BvOp::Or,
        BvBinOp::Xor => BvOp::Xor,
        BvBinOp::Add => BvOp::Add,
        BvBinOp::Sub => BvOp::Sub,
        BvBinOp::Mul => BvOp::Mul,
        BvBinOp::Udiv => BvOp::Udiv,
        BvBinOp::Sdiv => BvOp::Sdiv,
        BvBinOp::Urem => BvOp::Urem,
        BvBinOp::Srem => BvOp::Srem,
        BvBinOp::Shl => BvOp::Shl,
        BvBinOp::Lshr => BvOp::Lshr,
        BvBinOp::Ashr => BvOp::Ashr,
        BvBinOp::Ult | BvBinOp::Ule | BvBinOp::Slt | BvBinOp::Sle => {
            let cmp = match op {
                BvBinOp::Ult => BvCmpOp::Ult,
                BvBinOp::Ule => BvCmpOp::Ule,
                BvBinOp::Slt => BvCmpOp::Slt,
                _ => BvCmpOp::Sle,
            };
            let holds = eval_bv_compare(cmp, &lhs, w, &rhs, w).unwrap_or(match cmp {
                BvCmpOp::Ult | BvCmpOp::Slt => v1 < v2,
                BvCmpOp::Ule | BvCmpOp::Sle => v1 <= v2,
            });
            return EvalResult::Ok(Value::Bool(holds));
        }
    };
    let value = eval_bv_binary(bv_op, &lhs, w, &rhs, w).map_or(0, |(out, _)| bv_low_u64(&out));
    EvalResult::Ok(Value::BitVec(w, value))
}

/// Evaluate `str.substr` (codepoint offsets; out-of-range/negative arguments
/// yield `""` per SMT-LIB's total semantics).
fn combine_str_substr(s: &Value, start: &Value, len: &Value) -> EvalResult {
    let (Value::String(s), Value::Int(st), Value::Int(ln)) = (s, start, len) else {
        return EvalResult::Error("StrSubstr: expected (string, int, int)".to_string());
    };
    let char_count = s.chars().count();
    // An offset or length that does not fit `usize` cannot name any position
    // in a string that does fit memory, so it is out of range rather than
    // something to truncate.
    let (Ok(start_idx), Ok(len)) = (usize::try_from(*st), usize::try_from(*ln)) else {
        return EvalResult::Ok(Value::String(String::new()));
    };
    if start_idx > char_count {
        return EvalResult::Ok(Value::String(String::new()));
    }
    let end_idx = start_idx.saturating_add(len).min(char_count);
    let result: String = s
        .chars()
        .skip(start_idx)
        .take(end_idx - start_idx)
        .collect();
    EvalResult::Ok(Value::String(result))
}

/// Evaluate `str.indexof` (codepoint offsets). Mirrors the SMT-LIB side
/// condition for an empty needle (`indexof(s, "", i) = i` iff `0 <= i <= |s|`,
/// else `-1`) and converts the Rust byte-offset match position back to a
/// codepoint offset for a non-empty needle.
fn combine_str_indexof(haystack: &Value, needle: &Value, start: &Value) -> EvalResult {
    let (Value::String(h), Value::String(n), Value::Int(st)) = (haystack, needle, start) else {
        return EvalResult::Error("StrIndexOf: expected (string, string, int)".to_string());
    };
    // Same reasoning as `combine_str_substr`: a negative offset, or one too
    // large for `usize`, cannot name a position in `h`.
    let Ok(start_idx) = usize::try_from(*st) else {
        return EvalResult::Ok(Value::Int(-1));
    };
    let h_char_count = h.chars().count();
    if n.is_empty() {
        return EvalResult::Ok(Value::Int(if start_idx <= h_char_count { *st } else { -1 }));
    }
    if start_idx > h_char_count {
        return EvalResult::Ok(Value::Int(-1));
    }
    let byte_start = h.char_indices().nth(start_idx).map_or(h.len(), |(b, _)| b);
    match h[byte_start..].find(n.as_str()) {
        Some(byte_pos) => {
            let char_pos = h[..byte_start + byte_pos].chars().count();
            match i64::try_from(char_pos) {
                Ok(pos) => EvalResult::Ok(Value::Int(pos)),
                Err(_) => arith_overflow("StrIndexOf"),
            }
        }
        None => EvalResult::Ok(Value::Int(-1)),
    }
}

/// Combine the operand values of `distinct`: `true` iff no two of them are
/// equal.
pub(super) fn combine_distinct(values: &[Value]) -> EvalResult {
    let Ok(holds) = eval_distinct(values, |a, b| Ok::<bool, core::convert::Infallible>(a == b));
    EvalResult::Ok(Value::Bool(holds))
}

/// Finish an n-ary `+` / `*` from its running accumulator.
pub(super) fn finish_arith(acc: Rational64) -> EvalResult {
    from_rational(acc)
}
