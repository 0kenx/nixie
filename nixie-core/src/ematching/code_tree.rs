//! Code tree for efficient pattern compilation and matching
//!
//! This module implements an optimized code tree representation for E-matching
//! patterns. The code tree compiles patterns into a sequence of instructions that
//! can be efficiently executed for matching.
//!
//! # Design
//!
//! Patterns are compiled into a tree of instructions that guide the matching process:
//! - **Compare**: Check if a term matches a specific pattern node
//! - **Bind**: Bind a variable to a matched term
//! - **Check**: Verify constraints (sort, arity, etc.)
//! - **Yield**: Produce a match result
//!
//! # Algorithm Reference
//!
//! Based on Z3's code tree implementation in src/sat/smt/q_mam.cpp

use crate::ast::{TermId, TermKind, TermManager};
use crate::error::{NixieError, Result};
use crate::interner::Spur;
use crate::prelude::*;
use crate::sort::SortId;
use core::fmt;

/// Maximum pattern-nesting depth accepted by [`CodeTreeBuilder::compile`].
///
/// Compilation descends through mutually recursive operator compilers; the
/// limit is reported as an honest error rather than silently truncating the
/// compiled instruction stream.
pub const MAX_PATTERN_COMPILE_DEPTH: usize = 512;

/// A compiled code tree for pattern matching
#[derive(Debug, Clone)]
pub struct CodeTree {
    /// Root instruction
    pub root: usize,
    /// All instructions
    pub instructions: Vec<Instruction>,
    /// Variable count
    pub num_vars: usize,
}

/// A single instruction in the code tree
#[derive(Debug, Clone)]
pub struct Instruction {
    /// The kind of instruction
    pub kind: InstructionKind,
    /// Next instruction on success (index into instructions array)
    pub next: Option<usize>,
    /// Alternative instruction on failure (for backtracking)
    pub alt: Option<usize>,
}

/// Kinds of instructions
#[derive(Debug, Clone, PartialEq)]
pub enum InstructionKind {
    /// Compare current term with pattern term
    Compare {
        /// Expected term kind discriminant
        expected: TermKindDiscriminant,
    },
    /// Bind variable to current term
    Bind {
        /// Variable index
        var_idx: usize,
        /// Variable sort (for verification)
        sort: SortId,
    },
    /// Check term property
    Check {
        /// Property to check
        property: TermProperty,
    },
    /// Descend into child term
    DescendChild {
        /// Child index
        child_idx: usize,
    },
    /// Ascend to parent
    Ascend,
    /// Function application check
    CheckFunction {
        /// Function name
        func_name: Spur,
        /// Expected arity
        arity: usize,
    },
    /// Yield a successful match
    Yield {
        /// Pattern ID
        pattern_id: usize,
    },
    /// Choice point for backtracking
    Choice {
        /// First alternative
        first: usize,
        /// Second alternative
        second: usize,
    },
    /// Match any term (wildcard)
    MatchAny,
    /// End of instruction sequence
    Halt,
}

/// Discriminant for term kinds (for efficient comparison)
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum TermKindDiscriminant {
    /// Variable term
    Var,
    /// Boolean true constant
    True,
    /// Boolean false constant
    False,
    /// Integer constant
    IntConst,
    /// Real number constant
    RealConst,
    /// Bit-vector constant
    BitVecConst,
    /// String literal constant
    StringLit,
    /// Function application
    Apply,
    /// Equality comparison
    Eq,
    /// Less-than comparison
    Lt,
    /// Less-than-or-equal comparison
    Le,
    /// Greater-than comparison
    Gt,
    /// Greater-than-or-equal comparison
    Ge,
    /// Addition operation
    Add,
    /// Multiplication operation
    Mul,
    /// Subtraction operation
    Sub,
    /// Division operation
    Div,
    /// Logical AND operation
    And,
    /// Logical OR operation
    Or,
    /// Logical NOT operation
    Not,
    /// Logical implication
    Implies,
    /// Array select operation
    Select,
    /// Array store operation
    Store,
    /// Other term kinds
    Other,
}

impl TermKindDiscriminant {
    /// Get discriminant from a term
    pub fn from_term(term: &crate::ast::Term) -> Self {
        match &term.kind {
            TermKind::Var(_) => Self::Var,
            TermKind::True => Self::True,
            TermKind::False => Self::False,
            TermKind::IntConst(_) => Self::IntConst,
            TermKind::RealConst(_) => Self::RealConst,
            TermKind::BitVecConst { .. } => Self::BitVecConst,
            TermKind::StringLit(_) => Self::StringLit,
            TermKind::Apply { .. } => Self::Apply,
            TermKind::Eq(_, _) => Self::Eq,
            TermKind::Lt(_, _) => Self::Lt,
            TermKind::Le(_, _) => Self::Le,
            TermKind::Gt(_, _) => Self::Gt,
            TermKind::Ge(_, _) => Self::Ge,
            TermKind::Add(_) => Self::Add,
            TermKind::Mul(_) => Self::Mul,
            TermKind::Sub(_, _) => Self::Sub,
            TermKind::Div(_, _) => Self::Div,
            TermKind::And(_) => Self::And,
            TermKind::Or(_) => Self::Or,
            TermKind::Not(_) => Self::Not,
            TermKind::Implies(_, _) => Self::Implies,
            TermKind::Select(_, _) => Self::Select,
            TermKind::Store(_, _, _) => Self::Store,
            _ => Self::Other,
        }
    }
}

/// Properties that can be checked
#[derive(Debug, Clone, PartialEq)]
pub enum TermProperty {
    /// Has specific sort
    HasSort(SortId),
    /// Is ground (no variables)
    IsGround,
    /// Has specific arity
    HasArity(usize),
    /// Is constant value
    IsConstant,
}

/// Builder for constructing code trees
#[derive(Debug)]
pub struct CodeTreeBuilder {
    /// Instructions being built
    instructions: Vec<Instruction>,
    /// Next available instruction index
    next_idx: usize,
    /// Variable mapping
    var_map: FxHashMap<Spur, usize>,
    /// Number of variables
    num_vars: usize,
}

impl CodeTreeBuilder {
    /// Create a new code tree builder
    pub fn new() -> Self {
        Self {
            instructions: Vec::new(),
            next_idx: 0,
            var_map: FxHashMap::default(),
            num_vars: 0,
        }
    }

    /// Compile a pattern into a code tree
    pub fn compile(
        &mut self,
        pattern: &crate::ematching::pattern::Pattern,
        manager: &TermManager,
    ) -> Result<CodeTree> {
        // Reset state
        self.instructions.clear();
        self.next_idx = 0;
        self.var_map.clear();
        self.num_vars = 0;

        // Build variable map
        for var in &pattern.variables {
            if !self.var_map.contains_key(&var.name) {
                self.var_map.insert(var.name, self.num_vars);
                self.num_vars += 1;
            }
        }

        // Compile pattern root
        let root = self.compile_term(pattern.root, manager, 0)?;

        // Add yield instruction
        let yield_idx = self.add_instruction(Instruction {
            kind: InstructionKind::Yield { pattern_id: 0 },
            next: None,
            alt: None,
        });

        // Link the *end* of the compiled instruction chain to the yield.
        // Overwriting the root's `next` (as this used to do) discarded the
        // whole body of the pattern: execution jumped straight from the root
        // check to `Yield` with no variable bound, so every compiled pattern
        // reported "no match".
        let mut tail = root;
        for _ in 0..self.instructions.len() {
            match self.instructions.get(tail).and_then(|instr| instr.next) {
                Some(next) => tail = next,
                None => break,
            }
        }
        if let Some(instr) = self.instructions.get_mut(tail) {
            instr.next = Some(yield_idx);
        }

        Ok(CodeTree {
            root,
            instructions: self.instructions.clone(),
            num_vars: self.num_vars,
        })
    }

    /// Compile a single term
    /// Compile a single term.
    ///
    /// `depth` is the current pattern-nesting depth. Compilation descends
    /// through the (mutually recursive) operator compilers, so a
    /// pathologically deep pattern would otherwise exhaust the native
    /// stack. Because this function has a real error channel, the bound is
    /// reported as an honest error – the pattern is *not* silently compiled
    /// into an instruction stream that matches something else.
    fn compile_term(
        &mut self,
        term_id: TermId,
        manager: &TermManager,
        depth: usize,
    ) -> Result<usize> {
        if depth > MAX_PATTERN_COMPILE_DEPTH {
            return Err(NixieError::EmatchError(format!(
                "pattern nesting exceeds {} levels",
                MAX_PATTERN_COMPILE_DEPTH
            )));
        }
        let Some(term) = manager.get(term_id) else {
            return Err(NixieError::EmatchError(format!(
                "Term {:?} not found",
                term_id
            )));
        };

        match &term.kind {
            TermKind::Var(name) => {
                // Variable: add bind instruction
                if let Some(&var_idx) = self.var_map.get(name) {
                    Ok(self.add_instruction(Instruction {
                        kind: InstructionKind::Bind {
                            var_idx,
                            sort: term.sort,
                        },
                        next: None,
                        alt: None,
                    }))
                } else {
                    // Free variable - match any
                    Ok(self.add_instruction(Instruction {
                        kind: InstructionKind::MatchAny,
                        next: None,
                        alt: None,
                    }))
                }
            }

            TermKind::Apply { func, args } => {
                // Function application
                let func_name = *func;
                let arity = args.len();

                // Add check function instruction
                let check_idx = self.add_instruction(Instruction {
                    kind: InstructionKind::CheckFunction { func_name, arity },
                    next: None,
                    alt: None,
                });

                // Compile arguments
                let mut prev_idx = check_idx;
                for (child_idx, &arg) in args.iter().enumerate() {
                    // Descend to child
                    let descend_idx = self.add_instruction(Instruction {
                        kind: InstructionKind::DescendChild { child_idx },
                        next: None,
                        alt: None,
                    });

                    // Compile child pattern
                    let child_instr = self.compile_term(arg, manager, depth + 1)?;

                    // Ascend back
                    let ascend_idx = self.add_instruction(Instruction {
                        kind: InstructionKind::Ascend,
                        next: None,
                        alt: None,
                    });

                    // Link: prev -> descend -> child -> ascend
                    if let Some(instr) = self.instructions.get_mut(prev_idx) {
                        instr.next = Some(descend_idx);
                    }
                    if let Some(instr) = self.instructions.get_mut(descend_idx) {
                        instr.next = Some(child_instr);
                    }
                    if let Some(instr) = self.instructions.get_mut(child_instr) {
                        instr.next = Some(ascend_idx);
                    }

                    prev_idx = ascend_idx;
                }

                Ok(check_idx)
            }

            TermKind::Eq(lhs, rhs) => {
                self.compile_binary_op(TermKindDiscriminant::Eq, *lhs, *rhs, manager, depth)
            }

            TermKind::Lt(lhs, rhs) => {
                self.compile_binary_op(TermKindDiscriminant::Lt, *lhs, *rhs, manager, depth)
            }

            TermKind::Le(lhs, rhs) => {
                self.compile_binary_op(TermKindDiscriminant::Le, *lhs, *rhs, manager, depth)
            }

            TermKind::Gt(lhs, rhs) => {
                self.compile_binary_op(TermKindDiscriminant::Gt, *lhs, *rhs, manager, depth)
            }

            TermKind::Ge(lhs, rhs) => {
                self.compile_binary_op(TermKindDiscriminant::Ge, *lhs, *rhs, manager, depth)
            }

            TermKind::Add(args) => {
                self.compile_nary_op(TermKindDiscriminant::Add, args, manager, depth)
            }

            TermKind::Mul(args) => {
                self.compile_nary_op(TermKindDiscriminant::Mul, args, manager, depth)
            }

            TermKind::And(args) => {
                self.compile_nary_op(TermKindDiscriminant::And, args, manager, depth)
            }

            TermKind::Or(args) => {
                self.compile_nary_op(TermKindDiscriminant::Or, args, manager, depth)
            }

            _ => {
                // For other terms, just add a compare instruction
                let discriminant = TermKindDiscriminant::from_term(term);
                Ok(self.add_instruction(Instruction {
                    kind: InstructionKind::Compare {
                        expected: discriminant,
                    },
                    next: None,
                    alt: None,
                }))
            }
        }
    }

    /// Compile a binary operator
    fn compile_binary_op(
        &mut self,
        op: TermKindDiscriminant,
        lhs: TermId,
        rhs: TermId,
        manager: &TermManager,
        depth: usize,
    ) -> Result<usize> {
        // Add compare instruction for the operator
        let compare_idx = self.add_instruction(Instruction {
            kind: InstructionKind::Compare { expected: op },
            next: None,
            alt: None,
        });

        // Compile left operand
        let descend_left = self.add_instruction(Instruction {
            kind: InstructionKind::DescendChild { child_idx: 0 },
            next: None,
            alt: None,
        });
        let left_instr = self.compile_term(lhs, manager, depth + 1)?;
        let ascend_left = self.add_instruction(Instruction {
            kind: InstructionKind::Ascend,
            next: None,
            alt: None,
        });

        // Compile right operand
        let descend_right = self.add_instruction(Instruction {
            kind: InstructionKind::DescendChild { child_idx: 1 },
            next: None,
            alt: None,
        });
        let right_instr = self.compile_term(rhs, manager, depth + 1)?;
        let ascend_right = self.add_instruction(Instruction {
            kind: InstructionKind::Ascend,
            next: None,
            alt: None,
        });

        // Link instructions
        if let Some(instr) = self.instructions.get_mut(compare_idx) {
            instr.next = Some(descend_left);
        }
        if let Some(instr) = self.instructions.get_mut(descend_left) {
            instr.next = Some(left_instr);
        }
        if let Some(instr) = self.instructions.get_mut(left_instr) {
            instr.next = Some(ascend_left);
        }
        if let Some(instr) = self.instructions.get_mut(ascend_left) {
            instr.next = Some(descend_right);
        }
        if let Some(instr) = self.instructions.get_mut(descend_right) {
            instr.next = Some(right_instr);
        }
        if let Some(instr) = self.instructions.get_mut(right_instr) {
            instr.next = Some(ascend_right);
        }

        Ok(compare_idx)
    }

    /// Compile an n-ary operator
    fn compile_nary_op(
        &mut self,
        op: TermKindDiscriminant,
        args: &[TermId],
        manager: &TermManager,
        depth: usize,
    ) -> Result<usize> {
        // Add compare and arity check
        let compare_idx = self.add_instruction(Instruction {
            kind: InstructionKind::Compare { expected: op },
            next: None,
            alt: None,
        });

        let check_arity = self.add_instruction(Instruction {
            kind: InstructionKind::Check {
                property: TermProperty::HasArity(args.len()),
            },
            next: None,
            alt: None,
        });

        if let Some(instr) = self.instructions.get_mut(compare_idx) {
            instr.next = Some(check_arity);
        }

        // Compile each argument
        let mut prev_idx = check_arity;
        for (idx, &arg) in args.iter().enumerate() {
            let descend = self.add_instruction(Instruction {
                kind: InstructionKind::DescendChild { child_idx: idx },
                next: None,
                alt: None,
            });
            let child_instr = self.compile_term(arg, manager, depth + 1)?;
            let ascend = self.add_instruction(Instruction {
                kind: InstructionKind::Ascend,
                next: None,
                alt: None,
            });

            if let Some(instr) = self.instructions.get_mut(prev_idx) {
                instr.next = Some(descend);
            }
            if let Some(instr) = self.instructions.get_mut(descend) {
                instr.next = Some(child_instr);
            }
            if let Some(instr) = self.instructions.get_mut(child_instr) {
                instr.next = Some(ascend);
            }

            prev_idx = ascend;
        }

        Ok(compare_idx)
    }

    /// Add an instruction and return its index
    fn add_instruction(&mut self, instr: Instruction) -> usize {
        let idx = self.next_idx;
        self.instructions.push(instr);
        self.next_idx += 1;
        idx
    }

    /// Optimize the code tree
    pub fn optimize(&mut self, tree: &mut CodeTree) {
        // Remove unreachable instructions
        self.remove_unreachable(tree);

        // Merge sequential instructions where possible
        self.merge_sequences(tree);

        // Eliminate redundant checks
        self.eliminate_redundant_checks(tree);
    }

    /// Remove unreachable instructions
    fn remove_unreachable(&self, tree: &mut CodeTree) {
        let mut reachable = FxHashSet::default();
        let mut to_visit = vec![tree.root];

        while let Some(idx) = to_visit.pop() {
            if reachable.contains(&idx) {
                continue;
            }
            reachable.insert(idx);

            if let Some(instr) = tree.instructions.get(idx) {
                if let Some(next) = instr.next {
                    to_visit.push(next);
                }
                if let Some(alt) = instr.alt {
                    to_visit.push(alt);
                }
                if let InstructionKind::Choice { first, second } = &instr.kind {
                    to_visit.push(*first);
                    to_visit.push(*second);
                }
            }
        }

        // Keep only reachable instructions
        // (This is simplified - in practice, we'd need to renumber indices)
    }

    /// Merge sequential instructions.
    ///
    /// Finds consecutive Compare instructions that check the same discriminant
    /// and removes the duplicate – the first check already establishes the kind.
    fn merge_sequences(&self, tree: &mut CodeTree) {
        if tree.instructions.len() < 2 {
            return;
        }

        // Build a set of instruction indices to drop (duplicates).
        let mut drop: FxHashSet<usize> = FxHashSet::default();

        // Walk the instruction chain starting from root via `next` links.
        let mut idx = tree.root;
        while let Some(instr) = tree.instructions.get(idx) {
            let next_opt = instr.next;
            if let Some(next_idx) = next_opt {
                if let (Some(cur), Some(nxt)) =
                    (tree.instructions.get(idx), tree.instructions.get(next_idx))
                {
                    // Two consecutive Compare instructions with the same expected
                    // discriminant: the second is redundant.
                    if let (
                        InstructionKind::Compare { expected: exp_cur },
                        InstructionKind::Compare { expected: exp_nxt },
                    ) = (&cur.kind, &nxt.kind)
                        && exp_cur == exp_nxt
                    {
                        drop.insert(next_idx);
                    }
                }
                idx = next_idx;
            } else {
                break;
            }
        }

        Self::patch_links(&drop, &mut tree.instructions);
    }

    /// Eliminate redundant checks.
    ///
    /// Walks the instruction chain via `next` links and removes any `Check`
    /// instruction whose property was already verified by an earlier `Check`
    /// on the same chain.
    fn eliminate_redundant_checks(&self, tree: &mut CodeTree) {
        let mut seen: FxHashSet<String> = FxHashSet::default();
        let mut drop: FxHashSet<usize> = FxHashSet::default();

        let mut idx = tree.root;
        while let Some(instr) = tree.instructions.get(idx) {
            let next_opt = instr.next;

            if let InstructionKind::Check { property } = &instr.kind {
                // Use a stable string key for deduplication (avoids requiring Hash on TermProperty).
                let key = format!("{:?}", property);
                if !seen.insert(key) {
                    drop.insert(idx);
                }
            }

            if let Some(next_idx) = next_opt {
                idx = next_idx;
            } else {
                break;
            }
        }

        Self::patch_links(&drop, &mut tree.instructions);
    }

    /// Rewrite `next`/`alt` pointers that refer to dropped instructions,
    /// forwarding them to the dropped instruction's own successor.
    ///
    /// Pre-computes all replacements before mutating to satisfy the borrow checker.
    fn patch_links(drop: &FxHashSet<usize>, instructions: &mut [Instruction]) {
        // (new_next, new_alt): Some(v) means "replace with v", None means "keep as-is".
        type Patch = (Option<Option<usize>>, Option<Option<usize>>);
        let forwards: Vec<Patch> = instructions
            .iter()
            .map(|instr| {
                let new_next = instr.next.and_then(|ni| {
                    if drop.contains(&ni) {
                        Some(instructions.get(ni).and_then(|i| i.next))
                    } else {
                        None
                    }
                });
                let new_alt = instr.alt.and_then(|ai| {
                    if drop.contains(&ai) {
                        Some(instructions.get(ai).and_then(|i| i.next))
                    } else {
                        None
                    }
                });
                (new_next, new_alt)
            })
            .collect();

        for (instr, (new_next, new_alt)) in instructions.iter_mut().zip(forwards.iter()) {
            if let Some(replacement) = new_next {
                instr.next = *replacement;
            }
            if let Some(replacement) = new_alt {
                instr.alt = *replacement;
            }
        }
    }
}

impl Default for CodeTreeBuilder {
    fn default() -> Self {
        Self::new()
    }
}

/// Node in the code tree (alternative representation)
#[derive(Debug, Clone)]
pub struct CodeTreeNode {
    /// The instruction at this node
    pub instruction: Instruction,
    /// Children (for visualization/debugging)
    pub children: Vec<CodeTreeNode>,
}

impl CodeTree {
    /// Execute the code tree against a term.
    ///
    /// Returns `Some(bindings)` for the first successful match (each entry is
    /// the term bound to the corresponding pattern variable), or `None` if no
    /// match exists.
    pub fn execute(&self, term: TermId, manager: &TermManager) -> Result<Option<Vec<TermId>>> {
        let bindings = vec![None; self.num_vars];
        let term_stack = Vec::new();
        self.run(self.root, term, bindings, term_stack, manager)
    }

    /// Interpret the instruction stream starting at `ip` with the supplied
    /// resumption state (`current_term`, `bindings`, `term_stack`).
    ///
    /// `Choice` points are handled by real backtracking with an explicit
    /// trail: on reaching a choice the second alternative is pushed onto the
    /// trail together with a *clone* of the current register state
    /// (bindings + term stack), and the first alternative continues with the
    /// current state. A failing branch pops the most recent trail entry and
    /// resumes it, which explores the alternatives in exactly the order the
    /// previous recursive implementation did – but with the backtrack stack
    /// on the heap, so a pattern with many choice points cannot exhaust the
    /// native stack (each recursive frame cloned two `Vec`s).
    fn run(
        &self,
        ip: usize,
        current_term: TermId,
        bindings: Vec<Option<TermId>>,
        term_stack: Vec<TermId>,
        manager: &TermManager,
    ) -> Result<Option<Vec<TermId>>> {
        /// Register state to resume when a branch fails.
        struct Resume {
            /// Instruction to resume at.
            ip: usize,
            /// Term under the cursor.
            current_term: TermId,
            /// Variable bindings.
            bindings: Vec<Option<TermId>>,
            /// Navigation stack.
            term_stack: Vec<TermId>,
        }

        /// Result of executing one instruction.
        enum Step {
            /// Continue at this instruction.
            Goto(usize),
            /// This branch cannot match; backtrack.
            Fail,
            /// Matching finished with this result.
            Done(Option<Vec<TermId>>),
        }

        let mut trail: Vec<Resume> = Vec::new();
        let mut ip = ip;
        let mut current_term = current_term;
        let mut bindings = bindings;
        let mut term_stack = term_stack;

        loop {
            let Some(instr) = self.instructions.get(ip) else {
                return Err(NixieError::EmatchError(format!(
                    "Invalid instruction pointer: {}",
                    ip
                )));
            };

            let step = match &instr.kind {
                InstructionKind::Compare { expected } => match manager.get(current_term) {
                    None => Step::Fail,
                    Some(t) => {
                        if TermKindDiscriminant::from_term(t) == *expected {
                            Step::Goto(instr.next.ok_or_else(|| {
                                NixieError::EmatchError(
                                    "Compare has no next instruction".to_string(),
                                )
                            })?)
                        } else {
                            Step::Fail
                        }
                    }
                },

                InstructionKind::Bind { var_idx, sort } => match manager.get(current_term) {
                    None => Step::Fail,
                    Some(t) if t.sort != *sort => Step::Fail,
                    Some(_) => {
                        let slot = bindings.get(*var_idx).copied().ok_or_else(|| {
                            NixieError::EmatchError(format!(
                                "Bind refers to unknown variable index {}",
                                var_idx
                            ))
                        })?;
                        // Check if already bound
                        match slot {
                            Some(existing) if existing != current_term => Step::Fail,
                            Some(_) => Step::Goto(instr.next.ok_or_else(|| {
                                NixieError::EmatchError("Bind has no next instruction".to_string())
                            })?),
                            None => {
                                let next = instr.next.ok_or_else(|| {
                                    NixieError::EmatchError(
                                        "Bind has no next instruction".to_string(),
                                    )
                                })?;
                                if let Some(entry) = bindings.get_mut(*var_idx) {
                                    *entry = Some(current_term);
                                }
                                Step::Goto(next)
                            }
                        }
                    }
                },

                InstructionKind::Check { property } => match manager.get(current_term) {
                    None => Step::Fail,
                    Some(t) => {
                        let passes = match property {
                            TermProperty::HasSort(s) => t.sort == *s,
                            TermProperty::IsGround => {
                                // Check if term is ground (simplified)
                                !matches!(t.kind, TermKind::Var(_))
                            }
                            TermProperty::HasArity(arity) => match &t.kind {
                                TermKind::Apply { args, .. } => args.len() == *arity,
                                TermKind::Add(args) | TermKind::Mul(args) => args.len() == *arity,
                                _ => false,
                            },
                            TermProperty::IsConstant => matches!(
                                t.kind,
                                TermKind::True
                                    | TermKind::False
                                    | TermKind::IntConst(_)
                                    | TermKind::RealConst(_)
                            ),
                        };
                        if passes {
                            Step::Goto(instr.next.ok_or_else(|| {
                                NixieError::EmatchError("Check has no next instruction".to_string())
                            })?)
                        } else {
                            Step::Fail
                        }
                    }
                },

                InstructionKind::DescendChild { child_idx } => match manager.get(current_term) {
                    None => Step::Fail,
                    Some(t) => {
                        let child = match &t.kind {
                            TermKind::Apply { args, .. } => args.get(*child_idx).copied(),
                            TermKind::Eq(lhs, rhs)
                            | TermKind::Lt(lhs, rhs)
                            | TermKind::Le(lhs, rhs) => match child_idx {
                                0 => Some(*lhs),
                                1 => Some(*rhs),
                                _ => None,
                            },
                            TermKind::Add(args) | TermKind::Mul(args) => {
                                args.get(*child_idx).copied()
                            }
                            _ => None,
                        };

                        match child {
                            None => Step::Fail,
                            Some(child_term) => {
                                let next = instr.next.ok_or_else(|| {
                                    NixieError::EmatchError(
                                        "DescendChild has no next instruction".to_string(),
                                    )
                                })?;
                                term_stack.push(current_term);
                                current_term = child_term;
                                Step::Goto(next)
                            }
                        }
                    }
                },

                InstructionKind::Ascend => {
                    let next = instr.next.ok_or_else(|| {
                        NixieError::EmatchError("Ascend has no next instruction".to_string())
                    })?;
                    let Some(parent) = term_stack.pop() else {
                        return Err(NixieError::EmatchError(
                            "Cannot ascend: stack empty".to_string(),
                        ));
                    };
                    current_term = parent;
                    Step::Goto(next)
                }

                InstructionKind::CheckFunction { func_name, arity } => {
                    match manager.get(current_term) {
                        None => Step::Fail,
                        Some(t) => {
                            let matches = match &t.kind {
                                TermKind::Apply { func, args } => {
                                    func == func_name && args.len() == *arity
                                }
                                _ => false,
                            };
                            if matches {
                                Step::Goto(instr.next.ok_or_else(|| {
                                    NixieError::EmatchError(
                                        "CheckFunction has no next instruction".to_string(),
                                    )
                                })?)
                            } else {
                                Step::Fail
                            }
                        }
                    }
                }

                InstructionKind::Yield { .. } => {
                    // Success only if every pattern variable got bound; an
                    // incomplete binding set is a failed branch and must let
                    // an outstanding alternative run, exactly as the
                    // recursive form's `Ok(None)` did.
                    match bindings.iter().copied().collect::<Option<Vec<TermId>>>() {
                        Some(result) => Step::Done(Some(result)),
                        None => Step::Fail,
                    }
                }

                InstructionKind::Choice { first, second } => {
                    // Record the second alternative with a *clone* of the
                    // current register state, so any bindings/navigation the
                    // first alternative performs are discarded if it fails.
                    trail.push(Resume {
                        ip: *second,
                        current_term,
                        bindings: bindings.clone(),
                        term_stack: term_stack.clone(),
                    });
                    Step::Goto(*first)
                }

                InstructionKind::MatchAny => {
                    // Match any term (wildcard)
                    Step::Goto(instr.next.ok_or_else(|| {
                        NixieError::EmatchError("MatchAny has no next instruction".to_string())
                    })?)
                }

                InstructionKind::Halt => Step::Fail,
            };

            match step {
                Step::Goto(next) => ip = next,
                Step::Done(result) => return Ok(result),
                Step::Fail => {
                    let Some(resume) = trail.pop() else {
                        return Ok(None); // Match failed
                    };
                    ip = resume.ip;
                    current_term = resume.current_term;
                    bindings = resume.bindings;
                    term_stack = resume.term_stack;
                }
            }
        }
    }
}

impl fmt::Display for CodeTree {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(
            f,
            "CodeTree(root={}, {} instructions, {} vars)",
            self.root,
            self.instructions.len(),
            self.num_vars
        )
    }
}

#[cfg(test)]
mod tests;

#[cfg(test)]
mod deep_walk_tests;
