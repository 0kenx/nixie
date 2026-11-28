//! Sort-expression string resolution for [`Context`].
//!
//! [`Context::parse_sort_name`] turns the sort strings carried by parsed
//! SMT-LIB commands (`declare-const`, `declare-fun`, `define-fun`,
//! `define-sort`, `declare-sort`) back into `SortId`s.  It lives in a child
//! module so the (already large) `context` module stays under the 2000-line
//! policy limit; being a child of `context`, it retains full access to
//! `Context`'s private fields.

use crate::prelude::*;
use nixie_core::error::{NixieError, Result};
use nixie_core::sort::{SortId, SortKind};

use super::Context;

/// One suspended compound-sort node during the iterative resolution in
/// [`Context::parse_sort_name`].
///
/// `parse_sort_name` used to recurse natively on the child expressions of
/// an `(Array dom rng)` or `(Set elem)` string. The nesting depth of that
/// string is input-controlled (and, through chained `define-sort`, not
/// usefully bounded by any single parse), so the walk now carries its own
/// heap stack of these frames instead of native stack frames.
#[allow(
    clippy::enum_variant_names,
    reason = "DomainOf/RangeOf/ElemOf name the walk's steps"
)]
enum SortPending {
    /// The domain expression is being resolved; the range expression is
    /// still waiting its turn.
    DomainOf {
        /// The not-yet-resolved range expression.
        range_expr: String,
    },
    /// The range expression is being resolved; the domain has already been
    /// resolved.
    RangeOf {
        /// The resolved domain sort.
        domain: SortId,
    },
    /// The element expression of a `(Set elem)` is being resolved.
    ElemOf,
    /// The element expression of a `(Bag elem)` is being resolved.
    BagElemOf,
    /// Native sequence element.
    SeqElemOf,
}

/// The classification of a single sort-expression string: either a sort
/// that resolves without looking at any sub-expression, or a compound
/// node (`(Array dom rng)`, `(Set elem)`) whose children still need
/// resolving.
enum SortExprStep {
    /// The expression is fully resolved.
    Resolved(SortId),
    /// An `(Array dom rng)` compound; both children remain to be resolved.
    Array {
        /// The domain sub-expression.
        domain_expr: String,
        /// The range sub-expression.
        range_expr: String,
    },
    /// A `(Set elem)` compound; its one child remains to be resolved.
    Set {
        /// The element sub-expression.
        elem_expr: String,
    },
    /// A native sequence sort whose element remains to be resolved.
    Seq { elem_expr: String },
    /// A `(Bag elem)` compound; its one child remains to be resolved.
    Bag {
        /// The element sub-expression.
        elem_expr: String,
    },
}

impl Context {
    /// Split a sort-expression string into its top-level whitespace
    /// separated tokens, treating a parenthesized group as a single
    /// token (so nested compound sorts like `(Array Int (_ BitVec 8))`
    /// split into `["Array", "Int", "(_ BitVec 8)"]` rather than being
    /// torn apart at the inner spaces).
    fn split_sort_tokens(s: &str) -> Vec<String> {
        let mut tokens = Vec::new();
        let mut depth = 0i32;
        let mut quoted = false;
        let mut current = String::new();
        for c in s.chars() {
            match c {
                '|' => {
                    quoted = !quoted;
                    current.push(c);
                }
                c if quoted => current.push(c),
                '(' => {
                    depth += 1;
                    current.push(c);
                }
                ')' => {
                    depth -= 1;
                    current.push(c);
                }
                c if c.is_whitespace() && depth == 0 => {
                    if !current.is_empty() {
                        tokens.push(core::mem::take(&mut current));
                    }
                }
                c => current.push(c),
            }
        }
        if !current.is_empty() {
            tokens.push(current);
        }
        tokens
    }

    /// The honest error for a compound sort expression this resolver cannot
    /// handle.  Until 0.3.1 such an expression silently resolved to `Bool`,
    /// which mis-sorted the declared symbol and corrupted every model /
    /// value answer mentioning it; an explicit error is the only honest
    /// channel a sort resolver has.
    fn malformed_sort_error(expr: &str) -> NixieError {
        NixieError::Unsupported(format!("unsupported or malformed sort expression: {expr}"))
    }

    /// Resolve a sort-expression string into a `SortId`.
    ///
    /// The strings handled here are exactly the ones `nixie_core`'s
    /// SMT-LIB parser produces for `Command::DeclareConst`/
    /// `Command::DeclareFun`/`Command::DefineFun` (see
    /// `Parser::sort_id_to_string`): the built-in atomic sorts, `(_
    /// BitVec n)`, `(_ FloatingPoint eb sb)`, `(Array dom rng)`
    /// (recursively), a previously-declared datatype name, or a plain
    /// uninterpreted-sort name.
    ///
    /// Uninterpreted names are interned through `self.terms`'s own
    /// string interner -- the same one the parser uses internally for
    /// `SortKind::Uninterpreted` when building terms during parsing --
    /// so a name declared via `declare-sort` resolves to the identical
    /// `SortId` (and thus, since `mk_var` hash-conses on `(name, sort)`,
    /// the identical `TermId`) that in-script term parsing already
    /// produced for it. Without this, a declared constant of a
    /// user-defined/compound sort would silently be registered here
    /// under an unrelated, disconnected term instead.
    ///
    /// # Errors
    ///
    /// A compound expression that is not a well-formed `(_ BitVec n)`
    /// (with `n > 0`), `(_ FloatingPoint eb sb)`, or three-token
    /// `(Array dom rng)` yields [`NixieError::Unsupported`].  It used to
    /// resolve to `Bool` silently, which registered the declared constant
    /// or function under the *wrong* sort – a silently corrupted model –
    /// so the malformed case now propagates as a real error to the
    /// declaring command instead.
    ///
    /// # Iterative walk
    ///
    /// `(Array dom rng)` nesting is resolved with an explicit heap stack
    /// ([`ArrayPending`]) rather than native recursion, so the resolvable
    /// depth is bounded by memory, not by thread stack size.
    pub(super) fn parse_sort_name(&mut self, name: &str) -> Result<SortId> {
        let mut pending: Vec<SortPending> = Vec::new();
        let mut current: String = name.to_string();
        loop {
            // Resolve `current`, descending through compound-sort children
            // until a directly-resolvable expression is reached.
            let mut resolved: SortId = loop {
                match self.classify_sort_expr(&current)? {
                    SortExprStep::Resolved(id) => break id,
                    SortExprStep::Array {
                        domain_expr,
                        range_expr,
                    } => {
                        pending.push(SortPending::DomainOf { range_expr });
                        current = domain_expr;
                    }
                    SortExprStep::Set { elem_expr } => {
                        pending.push(SortPending::ElemOf);
                        current = elem_expr;
                    }
                    SortExprStep::Seq { elem_expr } => {
                        pending.push(SortPending::SeqElemOf);
                        current = elem_expr;
                    }
                    SortExprStep::Bag { elem_expr } => {
                        pending.push(SortPending::BagElemOf);
                        current = elem_expr;
                    }
                }
            };
            // Feed the resolved sort upward through the pending frames:
            // a finished domain schedules its partner range; a finished
            // range completes its `Array` node; a finished element completes
            // its `Set` node – each continuing upward.
            loop {
                match pending.pop() {
                    None => return Ok(resolved),
                    Some(SortPending::DomainOf { range_expr }) => {
                        pending.push(SortPending::RangeOf { domain: resolved });
                        current = range_expr;
                        break;
                    }
                    Some(SortPending::RangeOf { domain }) => {
                        resolved = self.terms.sorts.array(domain, resolved);
                    }
                    Some(SortPending::ElemOf) => {
                        resolved = self.terms.sorts.set(resolved);
                    }
                    Some(SortPending::SeqElemOf) => {
                        resolved = self.terms.sorts.seq(resolved);
                    }
                    Some(SortPending::BagElemOf) => {
                        resolved = self.terms.sorts.bag(resolved);
                    }
                }
            }
        }
    }

    /// Classify one sort-expression string: resolve it directly when it has
    /// no sort sub-expressions, or split out the two children of an
    /// `(Array dom rng)` compound for [`Context::parse_sort_name`]'s
    /// explicit stack.
    ///
    /// # Errors
    ///
    /// Any other compound form is a malformed or unsupported sort
    /// expression; see [`Context::parse_sort_name`].
    fn classify_sort_expr(&mut self, name: &str) -> Result<SortExprStep> {
        let name = name.trim();
        match name {
            "Bool" => return Ok(SortExprStep::Resolved(self.terms.sorts.bool_sort)),
            // The reserved `RoundingMode` sort (first-class since the
            // upstream port) must resolve to the SAME SortId the
            // parser hands out, or a declared constant lands on a different
            // sort than the mode terms it is compared with.
            "RoundingMode" => {
                return Ok(SortExprStep::Resolved(self.terms.sorts.rounding_mode_sort));
            }
            "Int" => return Ok(SortExprStep::Resolved(self.terms.sorts.int_sort)),
            "Real" => return Ok(SortExprStep::Resolved(self.terms.sorts.real_sort)),
            "String" => return Ok(SortExprStep::Resolved(self.terms.sorts.string_sort())),
            _ => {}
        }

        if let Some(inner) = name.strip_prefix('(').and_then(|s| s.strip_suffix(')')) {
            let mut tokens = Self::split_sort_tokens(inner.trim());
            return match tokens.as_mut_slice() {
                [u, kw, width] if u.as_str() == "_" && kw.as_str() == "BitVec" => {
                    match width.parse::<u32>() {
                        Ok(width) if width > 0 => {
                            Ok(SortExprStep::Resolved(self.terms.sorts.bitvec(width)))
                        }
                        _ => Err(Self::malformed_sort_error(name)),
                    }
                }
                [u, kw, eb, sb] if u.as_str() == "_" && kw.as_str() == "FloatingPoint" => {
                    match (eb.parse::<u32>(), sb.parse::<u32>()) {
                        (Ok(eb), Ok(sb)) => {
                            Ok(SortExprStep::Resolved(self.terms.sorts.float_sort(eb, sb)))
                        }
                        _ => Err(Self::malformed_sort_error(name)),
                    }
                }
                // `(_ FiniteField <order>)`: the order is an
                // arbitrary-precision numeral, so it parses as `BigUint`
                // (a 254-bit ZK prime does not fit `u32`). Interning
                // classifies primality once; a composite order is an
                // honest error, never a silent reinterpretation as Z_n.
                [u, kw, order] if u.as_str() == "_" && kw.as_str() == "FiniteField" => {
                    match order.parse::<num_bigint::BigUint>() {
                        Ok(p) => self
                            .terms
                            .sorts
                            .finite_field(p)
                            .map(SortExprStep::Resolved)
                            .map_err(|e| NixieError::Unsupported(e.to_string())),
                        _ => Err(Self::malformed_sort_error(name)),
                    }
                }
                [u, kw, polynomial] if u.as_str() == "_" && kw.as_str() == "BinaryField" => {
                    match polynomial.parse::<num_bigint::BigUint>() {
                        Ok(f) => self
                            .terms
                            .sorts
                            .binary_field(f)
                            .map(SortExprStep::Resolved)
                            .map_err(|e| NixieError::Unsupported(e.to_string())),
                        _ => Err(Self::malformed_sort_error(name)),
                    }
                }
                [head, domain, range] if head.as_str() == "Array" => Ok(SortExprStep::Array {
                    domain_expr: core::mem::take(domain),
                    range_expr: core::mem::take(range),
                }),
                // `(Set elem)`, the finite-sets theory's sort constructor.
                [head, elem] if head.as_str() == "Set" => Ok(SortExprStep::Set {
                    elem_expr: core::mem::take(elem),
                }),
                [head, elem] if head.as_str() == "Seq" => Ok(SortExprStep::Seq {
                    elem_expr: elem.clone(),
                }),
                [head, elem] if head.as_str() == "Bag" => Ok(SortExprStep::Bag {
                    elem_expr: core::mem::take(elem),
                }),
                // A compound form the sort printer never emits.  This used
                // to fall back to `Bool` silently – a silently wrong sort
                // on the declared symbol – and is now an honest error.
                _ => Err(Self::malformed_sort_error(name)),
            };
        }

        // Legacy compact BitVec spelling ("BitVec32"), kept for
        // backward compatibility with any direct (non-script) callers.
        if let Some(width_str) = name.strip_prefix("BitVec")
            && let Ok(width) = width_str.trim().parse::<u32>()
            && width > 0
        {
            return Ok(SortExprStep::Resolved(self.terms.sorts.bitvec(width)));
        }

        // A quoted atomic symbol denotes its unquoted name. Do this after
        // builtin/compound recognition so |(Array Int Int)| stays atomic.
        let name = name
            .strip_prefix('|')
            .and_then(|s| s.strip_suffix('|'))
            .unwrap_or(name);

        // A previously-declared datatype resolves to its own sort.
        if self.terms.sorts.is_datatype_declared(name) {
            return Ok(SortExprStep::Resolved(
                self.terms.sorts.mk_datatype_sort(name),
            ));
        }

        // A sort alias registered by a prior `define-sort` (0-arity
        // aliases only; see the `DefineSort` command handling in
        // `Context::execute_script`).
        if let Some(sort_id) = self.terms.sorts.resolve_by_name(name) {
            return Ok(SortExprStep::Resolved(sort_id));
        }

        // Otherwise: an uninterpreted sort, e.g. one introduced by
        // `declare-sort`.
        let spur = self.terms.intern_str(name);
        Ok(SortExprStep::Resolved(
            self.terms.sorts.intern(SortKind::Uninterpreted(spur)),
        ))
    }
}

#[cfg(test)]
mod tests;
