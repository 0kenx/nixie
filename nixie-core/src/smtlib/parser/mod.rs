//! SMT-LIB2 Parser
#![allow(clippy::while_let_loop, reason = "Parser uses explicit loop control")]

use super::lexer::Lexer;
use crate::ast::{TermId, TermManager};
use crate::error::{NixieError, Result};
use crate::prelude::*;
use crate::sort::SortId;
use num_rational::Rational64;

mod build;
mod commands;
mod indexed;
mod recfun;
mod sorts;
mod terms;

/// SMT-LIB2 attribute value
#[derive(Debug, Clone, PartialEq)]
pub(crate) enum AttributeValue {
    /// Symbol value
    Symbol(String),
    /// Numeral value
    Numeral(String),
    /// String value
    String(String),
    /// Term value (for :pattern, etc.)
    Term(TermId),
    /// S-expression (list of values)
    SExpr(Vec<AttributeValue>),
}

/// SMT-LIB2 attribute (key-value pair)
#[derive(Debug, Clone, PartialEq)]
pub struct Attribute {
    /// Attribute keyword (without leading :)
    pub key: String,
    /// Optional attribute value
    pub value: Option<AttributeValue>,
}

/// One parsed `define-fun-rec` / `define-funs-rec` definition.
///
/// The bodies leave the parser unexpanded; the definitional axiom
/// `forall x. f(x) = body` is discharged by the solver (fuel-bounded
/// unfolding in `nixie_solver::context::recfun`).
#[derive(Debug, Clone)]
pub struct RecFunDecl {
    /// The defined function's name.
    pub name: String,
    /// `(name, sort-string)` per formal parameter, in declaration order.
    pub params: Vec<(String, String)>,
    /// Each formal parameter's interned `Var`, in declaration order.
    ///
    /// These are the only sound substitution keys for `body`: a `Var` minted
    /// later with the same name and sort is a *different* `TermId` only if
    /// the manager interns by name+sort (it does) – but any other route to a
    /// "same" variable (a shadowed `let` binding, say) could substitute the
    /// wrong node. Holding the exact interned nodes keeps the substitution
    /// faithful.
    pub formal_vars: Vec<TermId>,
    /// The declared return sort, stringified.
    pub ret_sort: String,
    /// The definition's right-hand side, with parameters bound as their
    /// interned `Var`s.
    pub body: TermId,
}

/// SMT-LIB2 command
#[derive(Debug, Clone)]
pub enum Command {
    /// An unrecognized top-level command.  SMT-LIB consumers print
    /// `unsupported` for these (z3's observable behavior); nixie used to
    /// skip them silently – a script whose `(check-sat)` nested inside a
    /// stray `(let …)` form (a command in term position, an easy authoring
    /// mistake) then executed NOTHING and exited 0 with no output at all,
    /// which is indistinguishable from success-with-no-queries.  The
    /// variant carries the command's name for diagnostics.
    Unsupported(String),
    /// Set logic
    SetLogic(String),
    /// Set option
    SetOption(String, String),
    /// Get option
    GetOption(String),
    /// Declare sort
    DeclareSort(String, u32),
    /// Define sort
    DefineSort(String, Vec<String>, String),
    /// Declare datatype
    DeclareDatatype {
        /// Datatype name
        name: String,
        /// Constructors
        constructors: Vec<(String, Vec<(String, String)>)>,
    },
    /// Declare const
    DeclareConst(String, String),
    /// Declare fun
    DeclareFun(String, Vec<String>, String),
    /// Define fun
    DefineFun(String, Vec<(String, String)>, String, TermId),
    /// `define-fun-rec` / `define-funs-rec`: one variant for both commands
    /// (a singleton group for the former).
    ///
    /// A recursive definition is the *only* thing that constrains the symbol
    /// it defines: the parser registers the name as an ordinary declared
    /// function so call sites build a real `Apply`, and never expands the
    /// body (expansion would not terminate). A consumer whose `match` lets
    /// this command fall into a catch-all keeps every `(f x)` application and
    /// drops every constraint on `f`, silently solving a strictly weaker
    /// problem and turning `unsat` into `sat` with a meaningless model. A
    /// consumer that cannot solve recursive definitions must error or answer
    /// `unknown`.
    DefineFunsRec(Vec<RecFunDecl>),
    /// Assert
    Assert(TermId),
    /// Assert a term carrying a `:named` annotation (the assertion name).
    ///
    /// Produced when the top-level asserted expression is `(! phi :named foo)`,
    /// so the solver can track the assertion by name for `(get-unsat-core)`.
    AssertNamed(TermId, String),
    /// Check sat
    CheckSat,
    /// Check sat with assumptions
    CheckSatAssuming(Vec<TermId>),
    /// Get consequences: `(get-consequences (assumptions...) (variables...))`.
    ///
    /// Returns the literals over `variables` that are entailed by the current
    /// assertions together with `assumptions`.
    GetConsequences(Vec<TermId>, Vec<TermId>),
    /// Get model
    GetModel,
    /// Get value
    GetValue {
        /// Parsed query terms, including definition expansion.
        terms: Vec<TermId>,
        /// Original query spellings, in the same order as `terms`.
        keys: Vec<String>,
    },
    /// Get unsat core
    GetUnsatCore,
    /// Get unsat assumptions (the failed subset of the assumptions passed to
    /// the most recent `check-sat-assuming` that returned `unsat`).
    GetUnsatAssumptions,
    /// Get assertions
    GetAssertions,
    /// Get assignment
    GetAssignment,
    /// Get proof
    GetProof,
    /// Push
    Push(u32),
    /// Pop
    Pop(u32),
    /// Reset
    Reset,
    /// Reset assertions (keeps declarations)
    ResetAssertions,
    /// Exit
    Exit,
    /// Echo
    Echo(String),
    /// Get info
    GetInfo(String),
    /// Set info
    SetInfo(String, String),
    /// Simplify (Z3 extension)
    Simplify(TermId),
    /// Declare a guarded finite automaton (Nixie extension, following
    /// Z3's `declare-rel`/`rule` extension-command precedent for non-
    /// standard theories): `(declare-fsm <name> <num-states>
    /// <alphabet-size>)`. States are `0..num-states`, symbols
    /// `0..alphabet-size`; see `agent/memory/guides/fsm-constraints.md`.
    DeclareFsm {
        /// Automaton name.
        name: String,
        /// Number of states.
        states: u64,
        /// Alphabet size.
        alphabet: u64,
    },
    /// `(fsm.initial <fsm> <state>)`: set the automaton's unique initial
    /// state.
    FsmInitial {
        /// Automaton name.
        name: String,
        /// State index.
        state: u64,
    },
    /// `(fsm.accepting <fsm> <state>)`: mark a state accepting
    /// (repeatable).
    FsmAccepting {
        /// Automaton name.
        name: String,
        /// State index.
        state: u64,
    },
    /// `(fsm.transition <fsm> <from> <to> <label|eps> <guard>)`: add a
    /// transition existing exactly when the Boolean `guard` term is true;
    /// the label is a symbol index or `eps` for a non-consuming epsilon
    /// transition.
    FsmTransition {
        /// Automaton name.
        name: String,
        /// Source state.
        from: u64,
        /// Target state.
        to: u64,
        /// Symbol index, or `None` for epsilon.
        label: Option<u64>,
        /// Boolean guard term.
        guard: TermId,
    },
    /// `(fsm.accepts <fsm> (<labels>) <result>)`: declare the Boolean
    /// constant `result`, defined as acceptance of the constant word
    /// (sequence of symbol indices) by the automaton under the guard
    /// assignment. The atom is usable in arbitrary formulas, positively
    /// and negatively.
    FsmAccepts {
        /// Automaton name.
        name: String,
        /// The constant word's symbols.
        word: Vec<u64>,
        /// Name of the Boolean constant to declare and define.
        result: String,
    },
}

/// A `define-fun` macro registered for call-site expansion.
#[derive(Debug, Clone)]
pub(super) struct DefinedFun {
    /// Parameter variables exactly as bound while parsing the body.
    pub(super) param_vars: Vec<TermId>,
    /// Function body term (may mention `param_vars`).
    pub(super) body: TermId,
}

/// Parser state
pub struct Parser<'a> {
    pub(super) lexer: Lexer<'a>,
    pub(super) manager: &'a mut TermManager,
    /// Variable bindings (for let expressions)
    pub(super) bindings: FxHashMap<String, TermId>,
    /// Declared constants
    pub(super) constants: FxHashMap<String, SortId>,
    /// Declared functions
    pub(super) functions: FxHashMap<String, (Vec<SortId>, SortId)>,
    /// Sort aliases from define-sort
    pub(super) sort_aliases: FxHashMap<String, (Vec<String>, String)>,
    /// Function definitions from define-fun.
    ///
    /// Stores the **exact** parameter `TermId`s used while parsing the body so
    /// call-site expansion can substitute by id (name+sort recreation is not
    /// enough: a wrong sort yields a different interned var and the body keeps
    /// free parameters).
    pub(super) function_defs: FxHashMap<String, DefinedFun>,
    /// Expansions of `define-fun` applications, by name and then by the
    /// argument list: a body is substituted once per distinct argument list
    /// (a definition applied to its own parameters is its body, recorded at
    /// the definition).  A chain `f_i(a) = (+ (f_{i-1} a) 1)` otherwise
    /// substituted the already-expanded body of `f_{i-1}` at every level,
    /// Θ(n²) in the chain length (issue #79).  Cleared when a name is
    /// redefined: an expansion made under the old body is not an expansion
    /// of the new.
    pub(super) define_fun_expansions: FxHashMap<String, FxHashMap<Vec<TermId>, TermId>>,
    /// Recursive definitions by name, for introspection (`get-model`).
    /// Deliberately NOT consulted at call sites: expanding a recursive body
    /// would not terminate (see `parser/recfun.rs`).
    pub(super) rec_function_defs: FxHashMap<String, RecFunDecl>,
    /// Term annotations (term -> attributes)
    pub(super) annotations: FxHashMap<TermId, Vec<Attribute>>,
    /// Collected errors during parsing
    pub(super) errors: Vec<NixieError>,
    /// Datatype constructor names -> (datatype_sort, arity/selector_info)
    /// For nullary constructors (enums), the Vec is empty
    pub(super) dt_constructors: FxHashMap<String, SortId>,
    /// Datatype selector (accessor) names -> the selector's result sort.
    ///
    /// Populated by `declare-datatype(s)`. Without it a selector application
    /// like `(head l)` has no declaration to resolve against, so it used to
    /// degrade to a `Bool`-sorted uninterpreted apply (losing its real `Int`
    /// sort) and would now be rejected outright by the strict undeclared-symbol
    /// rule.
    ///
    /// A name maps to every `(datatype sort, field sort)` pair declaring it:
    /// two datatypes may each have a field of the same name (z3 and cvc5
    /// accept it, and nixie-tla's own encoding emits it for every sequence
    /// sort), and an application resolves by its argument's sort.
    pub(super) dt_selectors: FxHashMap<String, Vec<(SortId, SortId)>>,
    /// Datatype *sort* names -> the `SortKind::Datatype` sort they denote.
    ///
    /// Registered the moment a `declare-datatype(s)` names a datatype, i.e.
    /// *before* its constructor group is parsed, so that a recursive field such
    /// as `(tail Lst)` resolves to the datatype under construction rather than
    /// to a fresh uninterpreted sort. See `Parser::parse_sort_name`.
    pub(super) dt_sorts: FxHashMap<String, SortId>,
    /// Whether we are parsing a full SMT-LIB *script* (`parse_script`) rather
    /// than an ad-hoc bare term (`parse_term`).
    ///
    /// In script mode every symbol must be declared before use, so an unknown
    /// symbol is a hard error instead of being silently minted as a fresh
    /// Bool variable. The bare-term convenience path stays lenient so that
    /// free variables can still be constructed without a declaration prologue.
    /// This replaces the earlier "any declaration table is non-empty" heuristic,
    /// which wrongly stayed lenient for a script whose symbols were all
    /// undeclared.
    pub(super) script_mode: bool,
    /// Exact depths of previously measured terms, shared by every
    /// [`Parser::charge_binding_depth`] call in this parse.
    ///
    /// Interior-mutable because the charge sites hold `&self` (the let-binding
    /// charge runs inside `accept_operand`, whose enclosing driver loop borrows
    /// `&mut self` only for leaf/compound reads; `define-fun` charges from
    /// command parsing where a `&mut` is free but keeping one signature for
    /// both is simpler).  Terms are hash-consed and immutable, so an entry
    /// never goes stale; without a parse-lifetime memo, a staged-`let` file
    /// (hundreds of bindings, each referencing earlier ones) would re-measure
    /// the whole referenced DAG per binding – quadratic in the file, and parse
    /// time would dwarf the solve.
    pub(super) depth_memo: core::cell::RefCell<FxHashMap<TermId, u32>>,
}

impl<'a> Parser<'a> {
    /// Create a new parser
    pub fn new(input: &'a str, manager: &'a mut TermManager) -> Self {
        Self {
            lexer: Lexer::new(input),
            manager,
            bindings: FxHashMap::default(),
            constants: FxHashMap::default(),
            functions: FxHashMap::default(),
            sort_aliases: FxHashMap::default(),
            function_defs: FxHashMap::default(),
            define_fun_expansions: FxHashMap::default(),
            rec_function_defs: FxHashMap::default(),
            annotations: FxHashMap::default(),
            errors: Vec::new(),
            dt_constructors: FxHashMap::default(),
            dt_selectors: FxHashMap::default(),
            dt_sorts: FxHashMap::default(),
            script_mode: false,
            depth_memo: core::cell::RefCell::new(FxHashMap::default()),
        }
    }

    /// Create a new parser whose environment is pre-seeded with declarations
    /// supplied by an embedding context.
    ///
    /// The plain [`Parser::new`] path always starts with an empty
    /// constants/functions map, which means a symbol declared *outside* the
    /// current text fragment (for example a constant registered by the
    /// `nixie-wasm` JS API or an `nixie-solver` `Context`) is rejected in script
    /// mode or mis-sorted as a fresh `Bool` variable in bare-term mode. This
    /// constructor lets an embedder register those declarations up front so the
    /// symbols resolve with their true sorts.
    ///
    /// Because the seeded declarations describe a real environment, strict
    /// undeclared-symbol resolution is enabled: a *seeded* symbol resolves to a
    /// variable of its declared sort, while a genuinely-unknown symbol still
    /// produces an honest parse error instead of a silently mis-sorted term.
    /// Seed further functions with [`Parser::seed_function`].
    ///
    pub fn with_context<I>(input: &'a str, manager: &'a mut TermManager, declarations: I) -> Self
    where
        I: IntoIterator<Item = (String, SortId)>,
    {
        let mut parser = Self::new(input, manager);
        for (name, sort) in declarations {
            parser.constants.insert(name, sort);
        }
        // A seeded context describes real declarations, so unknown symbols must
        // be rejected rather than silently minted as fresh Bool variables.
        parser.script_mode = true;
        parser
    }

    /// Pre-register a declared constant (or nullary function) symbol so that it
    /// resolves to a variable of `sort` during parsing.
    ///
    /// This is the builder-style counterpart to [`Parser::with_context`]: an
    /// embedder can chain `seed_declaration` calls on a parser built with
    /// [`Parser::new`] or [`Parser::with_context`] before invoking
    /// [`Parser::parse_term`]. Seeded symbols resolve
    /// with their true sort; unseeded symbols keep whatever undeclared-symbol
    /// behavior the parser's mode dictates.
    #[cfg(test)]
    pub(crate) fn seed_declaration(&mut self, name: impl Into<String>, sort: SortId) -> &mut Self {
        self.constants.insert(name.into(), sort);
        self
    }

    /// Restore a live function signature for a later script fragment.
    pub fn seed_function(&mut self, name: String, args: Vec<SortId>, result: SortId) {
        self.functions.insert(name, (args, result));
    }

    /// Restore a nullary definition by its declared variable.
    pub fn seed_constant_definition(&mut self, term: TermId, body: TermId) {
        if let Some(crate::ast::TermKind::Var(name)) = self.manager.get(term).map(|t| &t.kind) {
            self.seed_definition(
                self.manager.resolve_str(*name).to_string(),
                Vec::new(),
                body,
            );
        }
    }

    /// Restore a macro with the exact parameter terms bound in its body.
    pub fn seed_definition(&mut self, name: String, param_vars: Vec<TermId>, body: TermId) {
        if param_vars.is_empty() {
            self.bindings.insert(name.clone(), body);
        }
        self.function_defs
            .insert(name, DefinedFun { param_vars, body });
    }

    /// A selector can be overloaded by the datatype of its argument.
    pub fn seed_datatype_selector(&mut self, name: String, datatype: SortId, field: SortId) {
        self.dt_selectors
            .entry(name)
            .or_default()
            .push((datatype, field));
    }

    /// Pre-register a datatype constructor from an existing term manager.
    /// This preserves its datatype sort when parsing model-value fragments.
    pub fn seed_datatype_constructor(
        &mut self,
        name: impl Into<String>,
        sort: SortId,
    ) -> &mut Self {
        self.dt_constructors.insert(name.into(), sort);
        self
    }

    /// Check if any errors were collected
    #[must_use]
    pub fn has_errors(&self) -> bool {
        !self.errors.is_empty()
    }
}

/// Parse a decimal string to a Rational64
/// Handles decimal literals like "5.5", "3.14159", "0.0", etc.
pub(super) fn parse_decimal_to_rational(s: &str) -> Result<Rational64> {
    // Split by decimal point
    let parts: Vec<&str> = s.split('.').collect();

    if parts.len() != 2 {
        return Err(NixieError::ParseError {
            position: 0,
            message: format!("invalid decimal format: {s}"),
        });
    }

    let integer_part = parts[0];
    let fractional_part = parts[1];

    if !integer_part.chars().all(|c| c.is_ascii_digit())
        || !fractional_part.chars().all(|c| c.is_ascii_digit())
    {
        return Err(NixieError::ParseError {
            position: 0,
            message: format!("invalid decimal format: {s}"),
        });
    }

    // Exact arbitrary-precision reduction: the decimal denotes
    // (integer_digits ++ fractional_digits) / 10^k, and only the *reduced*
    // rational has to fit the term language's `Rational64` real literals
    // (e.g. `2_000_000_000_000_000_000.0` reduces to 2·10^18/10^1 → an
    // i64-representable pair even though the raw numerator is not).  The
    // previous i64-first parse rejected every literal whose raw digits
    // overflowed, regardless of the reduced value.
    use num_bigint::BigInt;
    let digits = format!("{integer_part}{fractional_part}");
    let numerator_big: BigInt = if digits.is_empty() {
        BigInt::from(0)
    } else {
        digits.parse().map_err(|_| NixieError::ParseError {
            position: 0,
            message: format!("invalid decimal format: {s}"),
        })?
    };
    let denominator_big = BigInt::from(10).pow(fractional_part.len() as u32);
    let (num_reduced, den_reduced) = {
        use num_integer::Integer;
        let g = numerator_big.gcd(&denominator_big);
        (numerator_big / &g, denominator_big / &g)
    };
    use num_traits::ToPrimitive;
    let (n, d) = match (num_reduced.to_i64(), den_reduced.to_i64()) {
        (Some(n), Some(d)) if d > 0 => (n, d),
        _ => {
            return Err(NixieError::ParseError {
                position: 0,
                message: format!(
                    "decimal {s} reduces to a rational outside the real-literal \
                     range (i64/i64); spell it as a division of integer \
                     literals, e.g. (/ m n)"
                ),
            });
        }
    };
    Ok(Rational64::new(n, d))
}

/// Parse a term from a string
pub fn parse_term(input: &str, manager: &mut TermManager) -> Result<TermId> {
    let mut parser = Parser::new(input, manager);
    parser.parse_term()
}

/// Parse an SMT-LIB2 script
pub fn parse_script(input: &str, manager: &mut TermManager) -> Result<Vec<Command>> {
    Parser::with_context(input, manager, []).parse_commands()
}

impl Parser<'_> {
    /// Parse a complete script in this environment, including lexical checks.
    pub fn parse_commands(&mut self) -> Result<Vec<Command>> {
        let mut commands = Vec::new();
        while let Some(cmd) = self.parse_command()? {
            commands.push(cmd);
        }
        self.check_lexer()?;
        Ok(commands)
    }

    /// Read exactly one term in the current environment.
    pub fn parse_complete_term(&mut self) -> Result<TermId> {
        let term = self.parse_term()?;
        if let Some(extra) = self.lexer.next_token()
            && !matches!(extra.kind, super::lexer::TokenKind::Eof)
        {
            return Err(NixieError::ParseError {
                position: extra.start,
                message: "expected a single term".to_string(),
            });
        }
        self.check_lexer()?;
        Ok(term)
    }

    fn check_lexer(&self) -> Result<()> {
        // Surface any lexical errors accumulated while tokenizing. The lexer keeps
        // producing a best-effort token stream after a malformed token (so the
        // command loop above can still make progress), recording each problem in
        // `errors()` instead of aborting. A genuine SMT-LIB script must be
        // lexically well-formed, so once the whole input has been consumed we
        // reject it if any lexical error was seen rather than silently solving a
        // corrupted problem (leftover of todo-1174).
        if let Some(err) = self.lexer.errors().first() {
            return Err(NixieError::ParseError {
                position: err.pos,
                message: format!("lexical error: {}", err.message),
            });
        }
        Ok(())
    }
}

#[cfg(test)]
mod tests;
