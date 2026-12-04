//! SMT-LIB2 term builder helpers: `mk_*` functions for constructing expressions.

use crate::WasmSolver;
use crate::{WasmError, WasmErrorKind};
use wasm_bindgen::prelude::*;

/// An `InvalidInput` error with `message`.
fn invalid(message: impl Into<String>) -> WasmError {
    WasmError::new(WasmErrorKind::InvalidInput, message)
}

/// The operands of an n-ary builder: at least `min` of them, none blank.
/// A blank operand at `idx` is reported as `blank` with the index in place
/// of `{}`.
fn operands(args: &[String], min: usize, too_few: &str, blank: &str) -> Result<(), WasmError> {
    if args.len() < min {
        return Err(invalid(too_few));
    }
    for (idx, arg) in args.iter().enumerate() {
        if arg.trim().is_empty() {
            return Err(invalid(blank.replace("{}", &idx.to_string())));
        }
    }
    Ok(())
}

/// `(op a b c)`.
fn nary(op: &str, args: &[String]) -> String {
    format!("({op} {})", args.join(" "))
}

/// `(op lhs rhs)`, both operands required, `blank` the error when either
/// is missing.
fn pair(op: &str, lhs: &str, rhs: &str, blank: &str) -> Result<String, WasmError> {
    if lhs.trim().is_empty() || rhs.trim().is_empty() {
        return Err(invalid(blank));
    }
    Ok(format!("({op} {lhs} {rhs})"))
}

/// `(op lhs rhs)`, each operand named in its own error.
fn pair_lr(op: &str, lhs: &str, rhs: &str) -> Result<String, WasmError> {
    if lhs.trim().is_empty() {
        return Err(invalid("Left operand cannot be empty"));
    }
    if rhs.trim().is_empty() {
        return Err(invalid("Right operand cannot be empty"));
    }
    Ok(format!("({op} {lhs} {rhs})"))
}

/// `(op expr)`.
fn single(op: &str, expr: &str) -> Result<String, WasmError> {
    if expr.trim().is_empty() {
        return Err(invalid("Expression cannot be empty"));
    }
    Ok(format!("({op} {expr})"))
}

#[wasm_bindgen]
impl WasmSolver {
    /// Create a function application expression
    ///
    /// Constructs a function application expression in SMT-LIB2 format.
    /// It's equivalent to manually writing `(f arg1 arg2 ...)`,
    /// but provides validation and proper formatting.
    ///
    /// # Parameters
    ///
    /// * `func_name` - The name of the function to apply
    /// * `args` - Array of SMT-LIB2 expression strings representing the arguments
    ///
    /// # Returns
    ///
    /// A string representing the function application in SMT-LIB2 format
    ///
    /// # Errors
    ///
    /// Returns an error if the function name is empty or arguments are invalid
    ///
    /// # Example (JavaScript)
    ///
    /// ```javascript
    /// const solver = new WasmSolver();
    /// solver.setLogic("QF_UF");
    /// solver.declareFun("f", ["Int"], "Int");
    /// solver.declareConst("x", "Int");
    ///
    /// // Create a function application: (f x)
    /// const app = solver.mkApp("f", ["x"]);
    /// console.log(app); // "(f x)"
    ///
    /// // Use it in an assertion
    /// solver.assertFormula(`(> ${app} 0)`);
    /// ```
    #[wasm_bindgen(js_name = mkApp)]
    pub fn mk_app(&self, func_name: &str, args: Vec<String>) -> Result<String, JsValue> {
        if func_name.trim().is_empty() {
            return Err(invalid("Function name cannot be empty").into());
        }
        operands(&args, 0, "", "Argument at index {} cannot be empty")?;
        Ok(if args.is_empty() {
            func_name.to_string()
        } else {
            nary(func_name, &args)
        })
    }

    /// Create an equality expression `(= lhs rhs)`
    ///
    /// # Example (JavaScript)
    ///
    /// ```javascript
    /// const solver = new WasmSolver();
    /// const eq = solver.mkEq("x", "5");
    /// console.log(eq); // "(= x 5)"
    /// ```
    #[wasm_bindgen(js_name = mkEq)]
    pub fn mk_eq(&self, lhs: &str, rhs: &str) -> Result<String, JsValue> {
        pair("=", lhs, rhs, "Equality operands cannot be empty").map_err(Into::into)
    }

    /// Create a conjunction (AND) expression `(and expr1 expr2 ...)`
    ///
    /// # Example (JavaScript)
    ///
    /// ```javascript
    /// const solver = new WasmSolver();
    /// const conj = solver.mkAnd(["(> x 0)", "(< x 10)", "p"]);
    /// console.log(conj); // "(and (> x 0) (< x 10) p)"
    /// ```
    #[wasm_bindgen(js_name = mkAnd)]
    pub fn mk_and(&self, exprs: Vec<String>) -> Result<String, JsValue> {
        operands(
            &exprs,
            1,
            "AND requires at least one operand",
            "Expression at index {} cannot be empty",
        )?;
        Ok(if exprs.len() == 1 {
            exprs[0].clone()
        } else {
            nary("and", &exprs)
        })
    }

    /// Create a disjunction (OR) expression `(or expr1 expr2 ...)`
    ///
    /// # Example (JavaScript)
    ///
    /// ```javascript
    /// const solver = new WasmSolver();
    /// const disj = solver.mkOr(["(= x 0)", "(= x 1)", "(= x 2)"]);
    /// console.log(disj); // "(or (= x 0) (= x 1) (= x 2))"
    /// ```
    #[wasm_bindgen(js_name = mkOr)]
    pub fn mk_or(&self, exprs: Vec<String>) -> Result<String, JsValue> {
        operands(
            &exprs,
            1,
            "OR requires at least one operand",
            "Expression at index {} cannot be empty",
        )?;
        Ok(if exprs.len() == 1 {
            exprs[0].clone()
        } else {
            nary("or", &exprs)
        })
    }

    /// Create a negation (NOT) expression `(not expr)`
    ///
    /// # Example (JavaScript)
    ///
    /// ```javascript
    /// const solver = new WasmSolver();
    /// const neg = solver.mkNot("p");
    /// console.log(neg); // "(not p)"
    /// ```
    #[wasm_bindgen(js_name = mkNot)]
    pub fn mk_not(&self, expr: &str) -> Result<String, JsValue> {
        single("not", expr).map_err(Into::into)
    }

    /// Create an implication expression `(=> lhs rhs)`
    ///
    /// # Example (JavaScript)
    ///
    /// ```javascript
    /// const solver = new WasmSolver();
    /// const impl = solver.mkImplies("p", "q");
    /// console.log(impl); // "(=> p q)"
    /// ```
    #[wasm_bindgen(js_name = mkImplies)]
    pub fn mk_implies(&self, lhs: &str, rhs: &str) -> Result<String, JsValue> {
        pair("=>", lhs, rhs, "Implication operands cannot be empty").map_err(Into::into)
    }

    /// Create an if-then-else expression `(ite cond then_expr else_expr)`
    ///
    /// # Example (JavaScript)
    ///
    /// ```javascript
    /// const solver = new WasmSolver();
    /// const ite = solver.mkIte("(> x 0)", "x", "0");
    /// console.log(ite); // "(ite (> x 0) x 0)"
    /// ```
    #[wasm_bindgen(js_name = mkIte)]
    pub fn mk_ite(&self, cond: &str, then_expr: &str, else_expr: &str) -> Result<String, JsValue> {
        if cond.trim().is_empty() || then_expr.trim().is_empty() || else_expr.trim().is_empty() {
            return Err(invalid("ITE operands cannot be empty").into());
        }
        Ok(format!("(ite {cond} {then_expr} {else_expr})"))
    }

    /// Create a less-than comparison `(< lhs rhs)`
    ///
    /// # Example (JavaScript)
    ///
    /// ```javascript
    /// const solver = new WasmSolver();
    /// const lt = solver.mkLt("x", "10");
    /// console.log(lt); // "(< x 10)"
    /// ```
    #[wasm_bindgen(js_name = mkLt)]
    pub fn mk_lt(&self, lhs: &str, rhs: &str) -> Result<String, JsValue> {
        pair("<", lhs, rhs, "Comparison operands cannot be empty").map_err(Into::into)
    }

    /// Create a less-than-or-equal comparison `(<= lhs rhs)`
    #[wasm_bindgen(js_name = mkLe)]
    pub fn mk_le(&self, lhs: &str, rhs: &str) -> Result<String, JsValue> {
        pair("<=", lhs, rhs, "Comparison operands cannot be empty").map_err(Into::into)
    }

    /// Create a greater-than comparison `(> lhs rhs)`
    #[wasm_bindgen(js_name = mkGt)]
    pub fn mk_gt(&self, lhs: &str, rhs: &str) -> Result<String, JsValue> {
        pair(">", lhs, rhs, "Comparison operands cannot be empty").map_err(Into::into)
    }

    /// Create a greater-than-or-equal comparison `(>= lhs rhs)`
    #[wasm_bindgen(js_name = mkGe)]
    pub fn mk_ge(&self, lhs: &str, rhs: &str) -> Result<String, JsValue> {
        pair(">=", lhs, rhs, "Comparison operands cannot be empty").map_err(Into::into)
    }

    /// Create an addition expression `(+ arg1 arg2 ...)`
    ///
    /// # Example (JavaScript)
    ///
    /// ```javascript
    /// const solver = new WasmSolver();
    /// const sum = solver.mkAdd(["x", "y", "1"]);
    /// console.log(sum); // "(+ x y 1)"
    /// ```
    #[wasm_bindgen(js_name = mkAdd)]
    pub fn mk_add(&self, args: Vec<String>) -> Result<String, JsValue> {
        operands(
            &args,
            1,
            "Addition requires at least one operand",
            "Argument at index {} cannot be empty",
        )?;
        Ok(if args.len() == 1 {
            args[0].clone()
        } else {
            nary("+", &args)
        })
    }

    /// Create a subtraction expression `(- arg1 arg2 ...)`
    #[wasm_bindgen(js_name = mkSub)]
    pub fn mk_sub(&self, args: Vec<String>) -> Result<String, JsValue> {
        operands(
            &args,
            1,
            "Subtraction requires at least one operand",
            "Argument at index {} cannot be empty",
        )?;
        Ok(nary("-", &args))
    }

    /// Create a multiplication expression `(* arg1 arg2 ...)`
    #[wasm_bindgen(js_name = mkMul)]
    pub fn mk_mul(&self, args: Vec<String>) -> Result<String, JsValue> {
        operands(
            &args,
            1,
            "Multiplication requires at least one operand",
            "Argument at index {} cannot be empty",
        )?;
        Ok(if args.len() == 1 {
            args[0].clone()
        } else {
            nary("*", &args)
        })
    }

    /// Create a division expression `(/ arg1 arg2 ...)`
    ///
    /// For integer division, use `div`; for real division, use `/`.
    ///
    /// # Example (JavaScript)
    ///
    /// ```javascript
    /// const solver = new WasmSolver();
    /// const div = solver.mkDiv(["x", "2"]);
    /// console.log(div); // "(/ x 2)"
    /// ```
    #[wasm_bindgen(js_name = mkDiv)]
    pub fn mk_div(&self, args: Vec<String>) -> Result<String, JsValue> {
        operands(
            &args,
            2,
            "Division requires at least two operands",
            "Argument at index {} cannot be empty",
        )?;
        Ok(nary("/", &args))
    }

    /// Create a modulo expression `(mod arg1 arg2)`
    ///
    /// # Example (JavaScript)
    ///
    /// ```javascript
    /// const solver = new WasmSolver();
    /// const mod = solver.mkMod("x", "5");
    /// console.log(mod); // "(mod x 5)"
    /// ```
    #[wasm_bindgen(js_name = mkMod)]
    pub fn mk_mod(&self, lhs: &str, rhs: &str) -> Result<String, JsValue> {
        pair_lr("mod", lhs, rhs).map_err(Into::into)
    }

    /// Create a negation expression `(- arg)`
    ///
    /// # Example (JavaScript)
    ///
    /// ```javascript
    /// const solver = new WasmSolver();
    /// const neg = solver.mkNeg("x");
    /// console.log(neg); // "(- x)"
    /// ```
    #[wasm_bindgen(js_name = mkNeg)]
    pub fn mk_neg(&self, expr: &str) -> Result<String, JsValue> {
        single("-", expr).map_err(Into::into)
    }

    /// Create an exclusive-or (XOR) expression `(xor arg1 arg2)`
    ///
    /// # Example (JavaScript)
    ///
    /// ```javascript
    /// const solver = new WasmSolver();
    /// const xor = solver.mkXor("p", "q");
    /// console.log(xor); // "(xor p q)"
    /// ```
    #[wasm_bindgen(js_name = mkXor)]
    pub fn mk_xor(&self, lhs: &str, rhs: &str) -> Result<String, JsValue> {
        pair_lr("xor", lhs, rhs).map_err(Into::into)
    }

    /// Create a distinct (all different) expression `(distinct arg1 arg2 ...)`
    ///
    /// Returns true if all arguments have different values.
    ///
    /// # Example (JavaScript)
    ///
    /// ```javascript
    /// const solver = new WasmSolver();
    /// const diff = solver.mkDistinct(["x", "y", "z"]);
    /// console.log(diff); // "(distinct x y z)"
    /// ```
    #[wasm_bindgen(js_name = mkDistinct)]
    pub fn mk_distinct(&self, args: Vec<String>) -> Result<String, JsValue> {
        operands(
            &args,
            2,
            "Distinct requires at least two operands",
            "Argument at index {} cannot be empty",
        )?;
        Ok(nary("distinct", &args))
    }

    /// Create a bitvector AND expression `(bvand arg1 arg2)`
    ///
    /// # Example (JavaScript)
    ///
    /// ```javascript
    /// const solver = new WasmSolver();
    /// const bvand = solver.mkBvAnd("x", "y");
    /// console.log(bvand); // "(bvand x y)"
    /// ```
    #[wasm_bindgen(js_name = mkBvAnd)]
    pub fn mk_bvand(&self, lhs: &str, rhs: &str) -> Result<String, JsValue> {
        pair_lr("bvand", lhs, rhs).map_err(Into::into)
    }

    /// Create a bitvector OR expression `(bvor arg1 arg2)`
    ///
    /// # Example (JavaScript)
    ///
    /// ```javascript
    /// const solver = new WasmSolver();
    /// const bvor = solver.mkBvOr("x", "y");
    /// console.log(bvor); // "(bvor x y)"
    /// ```
    #[wasm_bindgen(js_name = mkBvOr)]
    pub fn mk_bvor(&self, lhs: &str, rhs: &str) -> Result<String, JsValue> {
        pair_lr("bvor", lhs, rhs).map_err(Into::into)
    }

    /// Create a bitvector XOR expression `(bvxor arg1 arg2)`
    ///
    /// # Example (JavaScript)
    ///
    /// ```javascript
    /// const solver = new WasmSolver();
    /// const bvxor = solver.mkBvXor("x", "y");
    /// console.log(bvxor); // "(bvxor x y)"
    /// ```
    #[wasm_bindgen(js_name = mkBvXor)]
    pub fn mk_bvxor(&self, lhs: &str, rhs: &str) -> Result<String, JsValue> {
        pair_lr("bvxor", lhs, rhs).map_err(Into::into)
    }

    /// Create a bitvector NOT expression `(bvnot arg)`
    ///
    /// # Example (JavaScript)
    ///
    /// ```javascript
    /// const solver = new WasmSolver();
    /// const bvnot = solver.mkBvNot("x");
    /// console.log(bvnot); // "(bvnot x)"
    /// ```
    #[wasm_bindgen(js_name = mkBvNot)]
    pub fn mk_bvnot(&self, expr: &str) -> Result<String, JsValue> {
        single("bvnot", expr).map_err(Into::into)
    }

    /// Create a bitvector negation expression `(bvneg arg)`
    ///
    /// # Example (JavaScript)
    ///
    /// ```javascript
    /// const solver = new WasmSolver();
    /// const bvneg = solver.mkBvNeg("x");
    /// console.log(bvneg); // "(bvneg x)"
    /// ```
    #[wasm_bindgen(js_name = mkBvNeg)]
    pub fn mk_bvneg(&self, expr: &str) -> Result<String, JsValue> {
        single("bvneg", expr).map_err(Into::into)
    }

    /// Create a bitvector addition expression `(bvadd arg1 arg2)`
    ///
    /// # Example (JavaScript)
    ///
    /// ```javascript
    /// const solver = new WasmSolver();
    /// const bvadd = solver.mkBvAdd("x", "y");
    /// console.log(bvadd); // "(bvadd x y)"
    /// ```
    #[wasm_bindgen(js_name = mkBvAdd)]
    pub fn mk_bvadd(&self, lhs: &str, rhs: &str) -> Result<String, JsValue> {
        pair_lr("bvadd", lhs, rhs).map_err(Into::into)
    }

    /// Create a bitvector subtraction expression `(bvsub arg1 arg2)`
    ///
    /// # Example (JavaScript)
    ///
    /// ```javascript
    /// const solver = new WasmSolver();
    /// const bvsub = solver.mkBvSub("x", "y");
    /// console.log(bvsub); // "(bvsub x y)"
    /// ```
    #[wasm_bindgen(js_name = mkBvSub)]
    pub fn mk_bvsub(&self, lhs: &str, rhs: &str) -> Result<String, JsValue> {
        pair_lr("bvsub", lhs, rhs).map_err(Into::into)
    }

    /// Create a bitvector multiplication expression `(bvmul arg1 arg2)`
    ///
    /// # Example (JavaScript)
    ///
    /// ```javascript
    /// const solver = new WasmSolver();
    /// const bvmul = solver.mkBvMul("x", "y");
    /// console.log(bvmul); // "(bvmul x y)"
    /// ```
    #[wasm_bindgen(js_name = mkBvMul)]
    pub fn mk_bvmul(&self, lhs: &str, rhs: &str) -> Result<String, JsValue> {
        pair_lr("bvmul", lhs, rhs).map_err(Into::into)
    }
}
