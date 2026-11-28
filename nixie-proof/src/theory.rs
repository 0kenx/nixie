//! Theory proof generation for SMT solvers.
//!
//! This module provides infrastructure for generating machine-checkable proofs
//! from theory solver inferences. It bridges the gap between theory-specific
//! reasoning and proof formats like Alethe and LFSC.
//!
//! ## Supported Theories
//!
//! - **EUF**: Equality with Uninterpreted Functions (congruence, transitivity)
//! - **LRA/LIA**: Linear Real/Integer Arithmetic (Farkas lemmas)
//! - **BV**: BitVectors (bit-level reasoning)
//! - **Arrays**: Read-over-write axioms
//!
//! ## Proof Structure
//!
//! Theory proofs consist of:
//! - **Axiom applications**: Theory axioms (e.g., reflexivity, array extensionality)
//! - **Inference rules**: Theory-specific deduction rules
//! - **Lemma steps**: Derived facts used in the proof

use std::fmt;
use std::io::{self, Write};

/// Unique identifier for a theory proof step
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub struct TheoryStepId(pub u32);

impl fmt::Display for TheoryStepId {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "t{}", self.0)
    }
}

/// A term reference (opaque identifier for formula/term)
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ProofTerm(pub String);

impl fmt::Display for ProofTerm {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}", self.0)
    }
}

impl<S: Into<String>> From<S> for ProofTerm {
    fn from(s: S) -> Self {
        ProofTerm(s.into())
    }
}

/// Theory-specific proof rules
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum TheoryRule {
    // ======== EUF Rules ========
    /// Reflexivity: ⊢ t = t
    Refl,
    /// Symmetry: t1 = t2 ⊢ t2 = t1
    Symm,
    /// Transitivity: t1 = t2, t2 = t3 ⊢ t1 = t3
    Trans,
    /// Congruence: f(a1,...,an) = f(b1,...,bn) when ai = bi
    Cong,
    /// Function application equality
    FuncEq,
    /// Distinctness axiom: distinct(t1,...,tn) ⊢ ti ≠ tj for i ≠ j
    Distinct,

    // ======== Linear Arithmetic Rules ========
    /// Linear combination of inequalities (Farkas lemma)
    LaGeneric,
    /// Multiplication of inequality by positive constant
    LaMult,
    /// Addition of two inequalities
    LaAdd,
    /// Tightening of integer bounds: x < c ⊢ x ≤ c-1
    LaTighten,
    /// Division by constant
    LaDiv,
    /// Integer totality: x ≤ c ∨ x ≥ c+1
    LaTotality,
    /// Disequality split: x ≠ c ⊢ x < c ∨ x > c
    LaDiseq,

    // ======== BitVector Rules ========
    /// Bit-blasting equality
    BvBlastEq,
    /// Bit extraction
    BvExtract,
    /// Concatenation
    BvConcat,
    /// Zero extension
    BvZeroExtend,
    /// Sign extension
    BvSignExtend,
    /// Bitwise operations (AND, OR, XOR, NOT)
    BvBitwise,
    /// Arithmetic operations
    BvArith,
    /// Comparison operations
    BvCompare,
    /// Overflow detection
    BvOverflow,

    // ======== Array Rules ========
    /// Read-over-write (same index): (select (store a i v) i) = v
    ArrReadWrite1,
    /// Read-over-write (different index): i ≠ j → (select (store a i v) j) = (select a j)
    ArrReadWrite2,
    /// Extensionality: (∀i. (select a i) = (select b i)) → a = b
    ArrExt,
    /// Const array: (select (const v) i) = v
    ArrConst,

    // ======== Quantifier Rules ========
    /// Forall elimination: ∀x. φ(x) ⊢ φ(t) for any term t
    ForallElim,
    /// Exists introduction: φ(t) ⊢ ∃x. φ(x) for any term t
    ExistsIntro,
    /// Skolemization: ∃x. φ(x) ⊢ φ(sk) where sk is fresh
    Skolemize,
    /// Quantifier instantiation with pattern matching
    QuantInst,
    /// α-equivalence (renaming bound variables)
    AlphaEquiv,

    // ======== General SMT Rules ========
    /// Theory conflict (unsat core from theory)
    TheoryConflict,
    /// Theory propagation
    TheoryProp,
    /// ITE elimination
    IteElim,
    /// Boolean simplification
    BoolSimp,
    /// Custom rule with name
    Custom(String),
}

impl fmt::Display for TheoryRule {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Refl => write!(f, "refl"),
            Self::Symm => write!(f, "symm"),
            Self::Trans => write!(f, "trans"),
            Self::Cong => write!(f, "cong"),
            Self::FuncEq => write!(f, "func_eq"),
            Self::Distinct => write!(f, "distinct"),
            Self::LaGeneric => write!(f, "la_generic"),
            Self::LaMult => write!(f, "la_mult"),
            Self::LaAdd => write!(f, "la_add"),
            Self::LaTighten => write!(f, "la_tighten"),
            Self::LaDiv => write!(f, "la_div"),
            Self::LaTotality => write!(f, "la_totality"),
            Self::LaDiseq => write!(f, "la_diseq"),
            Self::BvBlastEq => write!(f, "bv_blast_eq"),
            Self::BvExtract => write!(f, "bv_extract"),
            Self::BvConcat => write!(f, "bv_concat"),
            Self::BvZeroExtend => write!(f, "bv_zero_extend"),
            Self::BvSignExtend => write!(f, "bv_sign_extend"),
            Self::BvBitwise => write!(f, "bv_bitwise"),
            Self::BvArith => write!(f, "bv_arith"),
            Self::BvCompare => write!(f, "bv_compare"),
            Self::BvOverflow => write!(f, "bv_overflow"),
            Self::ArrReadWrite1 => write!(f, "arr_read_write_1"),
            Self::ArrReadWrite2 => write!(f, "arr_read_write_2"),
            Self::ArrExt => write!(f, "arr_ext"),
            Self::ArrConst => write!(f, "arr_const"),
            Self::ForallElim => write!(f, "forall_elim"),
            Self::ExistsIntro => write!(f, "exists_intro"),
            Self::Skolemize => write!(f, "skolemize"),
            Self::QuantInst => write!(f, "quant_inst"),
            Self::AlphaEquiv => write!(f, "alpha_equiv"),
            Self::TheoryConflict => write!(f, "theory_conflict"),
            Self::TheoryProp => write!(f, "theory_prop"),
            Self::IteElim => write!(f, "ite_elim"),
            Self::BoolSimp => write!(f, "bool_simp"),
            Self::Custom(name) => write!(f, "{}", name),
        }
    }
}

/// A single step in a theory proof
#[derive(Debug, Clone)]
pub struct TheoryStep {
    /// Unique identifier for this step
    pub id: TheoryStepId,
    /// The rule applied
    pub rule: TheoryRule,
    /// Premises (indices of previous steps)
    pub premises: Vec<TheoryStepId>,
    /// Arguments to the rule (theory-specific)
    pub args: Vec<ProofTerm>,
    /// The conclusion (what this step proves)
    pub conclusion: ProofTerm,
}

impl fmt::Display for TheoryStep {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}: {} [", self.id, self.conclusion)?;
        if !self.premises.is_empty() {
            for (i, premise) in self.premises.iter().enumerate() {
                if i > 0 {
                    write!(f, ", ")?;
                }
                write!(f, "{}", premise)?;
            }
            write!(f, " | ")?;
        }
        write!(f, "{}", self.rule)?;
        for arg in &self.args {
            write!(f, " {}", arg)?;
        }
        write!(f, "]")
    }
}

/// Theory proof builder
#[derive(Debug, Default)]
pub struct TheoryProof {
    /// Steps in the proof
    steps: Vec<TheoryStep>,
    /// Next step ID
    next_id: u32,
}

impl TheoryProof {
    /// Create a new empty theory proof
    #[must_use]
    pub fn new() -> Self {
        Self {
            steps: Vec::new(),
            next_id: 0,
        }
    }

    /// Allocate a new step ID
    fn alloc_id(&mut self) -> TheoryStepId {
        let id = TheoryStepId(self.next_id);
        self.next_id += 1;
        id
    }

    /// Add an axiom step (no premises)
    pub fn add_axiom(
        &mut self,
        rule: TheoryRule,
        conclusion: impl Into<ProofTerm>,
    ) -> TheoryStepId {
        let id = self.alloc_id();
        self.steps.push(TheoryStep {
            id,
            rule,
            premises: Vec::new(),
            args: Vec::new(),
            conclusion: conclusion.into(),
        });
        id
    }

    /// Add an inference step with premises
    pub fn add_step(
        &mut self,
        rule: TheoryRule,
        premises: Vec<TheoryStepId>,
        conclusion: impl Into<ProofTerm>,
    ) -> TheoryStepId {
        let id = self.alloc_id();
        self.steps.push(TheoryStep {
            id,
            rule,
            premises,
            args: Vec::new(),
            conclusion: conclusion.into(),
        });
        id
    }

    /// Add an inference step with premises and arguments
    pub fn add_step_with_args(
        &mut self,
        rule: TheoryRule,
        premises: Vec<TheoryStepId>,
        args: Vec<ProofTerm>,
        conclusion: impl Into<ProofTerm>,
    ) -> TheoryStepId {
        let id = self.alloc_id();
        self.steps.push(TheoryStep {
            id,
            rule,
            premises,
            args,
            conclusion: conclusion.into(),
        });
        id
    }

    // ======== EUF Proof Helpers ========

    /// Add reflexivity step: ⊢ t = t
    pub fn refl(&mut self, term: impl Into<ProofTerm>) -> TheoryStepId {
        let t = term.into();
        let conclusion = format!("(= {} {})", t.0, t.0);
        self.add_axiom(TheoryRule::Refl, conclusion)
    }

    /// Add symmetry step: t1 = t2 ⊢ t2 = t1
    pub fn symm(
        &mut self,
        premise: TheoryStepId,
        t1: impl Into<ProofTerm>,
        t2: impl Into<ProofTerm>,
    ) -> TheoryStepId {
        let conclusion = format!("(= {} {})", t2.into().0, t1.into().0);
        self.add_step(TheoryRule::Symm, vec![premise], conclusion)
    }

    /// Add transitivity step: t1 = t2, t2 = t3 ⊢ t1 = t3
    pub fn trans(
        &mut self,
        p1: TheoryStepId,
        p2: TheoryStepId,
        t1: impl Into<ProofTerm>,
        t3: impl Into<ProofTerm>,
    ) -> TheoryStepId {
        let conclusion = format!("(= {} {})", t1.into().0, t3.into().0);
        self.add_step(TheoryRule::Trans, vec![p1, p2], conclusion)
    }

    /// Add congruence step
    pub fn cong(
        &mut self,
        premises: Vec<TheoryStepId>,
        func: impl Into<ProofTerm>,
        args1: &[ProofTerm],
        args2: &[ProofTerm],
    ) -> TheoryStepId {
        let f = func.into();
        let lhs = if args1.is_empty() {
            f.0.clone()
        } else {
            format!(
                "({} {})",
                f.0,
                args1
                    .iter()
                    .map(|a| a.0.as_str())
                    .collect::<Vec<_>>()
                    .join(" ")
            )
        };
        let rhs = if args2.is_empty() {
            f.0.clone()
        } else {
            format!(
                "({} {})",
                f.0,
                args2
                    .iter()
                    .map(|a| a.0.as_str())
                    .collect::<Vec<_>>()
                    .join(" ")
            )
        };
        let conclusion = format!("(= {} {})", lhs, rhs);
        self.add_step(TheoryRule::Cong, premises, conclusion)
    }

    // ======== Arithmetic Proof Helpers ========

    /// Add a Farkas lemma step (linear combination proving unsatisfiability)
    pub fn farkas(
        &mut self,
        premises: Vec<TheoryStepId>,
        coefficients: &[ProofTerm],
    ) -> TheoryStepId {
        let conclusion = "false".to_string();
        self.add_step_with_args(
            TheoryRule::LaGeneric,
            premises,
            coefficients.to_vec(),
            conclusion,
        )
    }

    /// Add linear arithmetic addition step
    pub fn la_add(
        &mut self,
        p1: TheoryStepId,
        p2: TheoryStepId,
        conclusion: impl Into<ProofTerm>,
    ) -> TheoryStepId {
        self.add_step(TheoryRule::LaAdd, vec![p1, p2], conclusion)
    }

    /// Add linear arithmetic multiplication step
    pub fn la_mult(
        &mut self,
        premise: TheoryStepId,
        coefficient: impl Into<ProofTerm>,
        conclusion: impl Into<ProofTerm>,
    ) -> TheoryStepId {
        self.add_step_with_args(
            TheoryRule::LaMult,
            vec![premise],
            vec![coefficient.into()],
            conclusion,
        )
    }

    // ======== Array Proof Helpers ========

    /// Add read-over-write-same step
    pub fn read_write_same(
        &mut self,
        array: impl Into<ProofTerm>,
        index: impl Into<ProofTerm>,
        value: impl Into<ProofTerm>,
    ) -> TheoryStepId {
        let a = array.into();
        let i = index.into();
        let v = value.into();
        let conclusion = format!(
            "(= (select (store {} {} {}) {}) {})",
            a.0, i.0, v.0, i.0, v.0
        );
        self.add_axiom(TheoryRule::ArrReadWrite1, conclusion)
    }

    /// Add read-over-write-different step
    pub fn read_write_diff(
        &mut self,
        premise: TheoryStepId,
        array: impl Into<ProofTerm>,
        i: impl Into<ProofTerm>,
        j: impl Into<ProofTerm>,
        v: impl Into<ProofTerm>,
    ) -> TheoryStepId {
        let a = array.into();
        let idx_i = i.into();
        let idx_j = j.into();
        let val = v.into();
        let conclusion = format!(
            "(= (select (store {} {} {}) {}) (select {} {}))",
            a.0, idx_i.0, val.0, idx_j.0, a.0, idx_j.0
        );
        self.add_step(TheoryRule::ArrReadWrite2, vec![premise], conclusion)
    }

    // ======== BitVector Proof Helpers ========

    /// Add bit-blasting equality step
    pub fn bv_blast_eq(
        &mut self,
        premises: Vec<TheoryStepId>,
        conclusion: impl Into<ProofTerm>,
    ) -> TheoryStepId {
        self.add_step(TheoryRule::BvBlastEq, premises, conclusion)
    }

    // ======== Quantifier Proof Helpers ========

    /// Add forall elimination step: ∀x. φ(x) ⊢ φ(t)
    pub fn forall_elim(
        &mut self,
        premise: TheoryStepId,
        variable: impl Into<ProofTerm>,
        instantiation: impl Into<ProofTerm>,
        conclusion: impl Into<ProofTerm>,
    ) -> TheoryStepId {
        self.add_step_with_args(
            TheoryRule::ForallElim,
            vec![premise],
            vec![variable.into(), instantiation.into()],
            conclusion,
        )
    }

    /// Add exists introduction step: φ(t) ⊢ ∃x. φ(x)
    pub fn exists_intro(
        &mut self,
        premise: TheoryStepId,
        witness: impl Into<ProofTerm>,
        conclusion: impl Into<ProofTerm>,
    ) -> TheoryStepId {
        self.add_step_with_args(
            TheoryRule::ExistsIntro,
            vec![premise],
            vec![witness.into()],
            conclusion,
        )
    }

    /// Add skolemization step: ∃x. φ(x) ⊢ φ(sk)
    pub fn skolemize(
        &mut self,
        premise: TheoryStepId,
        skolem_constant: impl Into<ProofTerm>,
        conclusion: impl Into<ProofTerm>,
    ) -> TheoryStepId {
        self.add_step_with_args(
            TheoryRule::Skolemize,
            vec![premise],
            vec![skolem_constant.into()],
            conclusion,
        )
    }

    /// Add quantifier instantiation with pattern matching
    pub fn quant_inst(
        &mut self,
        quantified_formula: TheoryStepId,
        pattern: impl Into<ProofTerm>,
        instantiations: Vec<ProofTerm>,
        conclusion: impl Into<ProofTerm>,
    ) -> TheoryStepId {
        let mut args = vec![pattern.into()];
        args.extend(instantiations);
        self.add_step_with_args(
            TheoryRule::QuantInst,
            vec![quantified_formula],
            args,
            conclusion,
        )
    }

    // ======== General Methods ========

    /// Get the number of steps
    #[must_use]
    pub fn len(&self) -> usize {
        self.steps.len()
    }

    /// Check if the proof is empty
    #[must_use]
    pub fn is_empty(&self) -> bool {
        self.steps.is_empty()
    }

    /// Get all steps
    #[must_use]
    pub fn steps(&self) -> &[TheoryStep] {
        &self.steps
    }

    /// Get a step by ID
    #[must_use]
    pub fn get_step(&self, id: TheoryStepId) -> Option<&TheoryStep> {
        self.steps.get(id.0 as usize)
    }

    /// Clear the proof
    pub fn clear(&mut self) {
        self.steps.clear();
        self.next_id = 0;
    }

    /// Write the proof in human-readable format
    pub fn write<W: Write>(&self, mut writer: W) -> io::Result<()> {
        writeln!(writer, "; Theory proof generated by Nixie")?;
        writeln!(writer)?;

        for step in &self.steps {
            writeln!(writer, "{}", step)?;
        }

        Ok(())
    }

    /// Convert to string
    ///
    /// The text is the same as [`Self::write`] produces; it is built directly
    /// into a `String`, so no I/O or UTF-8 conversion step is involved.
    #[must_use]
    pub fn to_string_repr(&self) -> String {
        let mut out = String::from("; Theory proof generated by Nixie\n\n");
        for step in &self.steps {
            out.push_str(&step.to_string());
            out.push('\n');
        }
        out
    }
}

/// EUF-specific proof recorder
#[derive(Debug, Default)]
pub struct EufProofRecorder {
    /// Underlying proof
    proof: TheoryProof,
    /// Mapping from equality pairs to step IDs
    equality_steps: rustc_hash::FxHashMap<(u32, u32), TheoryStepId>,
}

impl EufProofRecorder {
    /// Create a new EUF proof recorder
    #[must_use]
    pub fn new() -> Self {
        Self {
            proof: TheoryProof::new(),
            equality_steps: rustc_hash::FxHashMap::default(),
        }
    }

    /// Record an equality assertion
    pub fn record_equality(&mut self, a: u32, b: u32, term: impl Into<ProofTerm>) -> TheoryStepId {
        let id = self
            .proof
            .add_axiom(TheoryRule::Custom("assert".to_string()), term);
        self.equality_steps.insert((a.min(b), a.max(b)), id);
        id
    }

    /// Record a congruence step
    pub fn record_congruence(
        &mut self,
        func: impl Into<ProofTerm>,
        arg_equalities: Vec<TheoryStepId>,
        result: impl Into<ProofTerm>,
    ) -> TheoryStepId {
        self.proof
            .add_step_with_args(TheoryRule::Cong, arg_equalities, vec![func.into()], result)
    }

    /// Record a transitivity chain
    pub fn record_transitivity(
        &mut self,
        steps: Vec<TheoryStepId>,
        conclusion: impl Into<ProofTerm>,
    ) -> TheoryStepId {
        self.proof.add_step(TheoryRule::Trans, steps, conclusion)
    }

    /// Get the recorded proof
    #[must_use]
    pub fn proof(&self) -> &TheoryProof {
        &self.proof
    }

    /// Take the proof
    pub fn take_proof(&mut self) -> TheoryProof {
        std::mem::take(&mut self.proof)
    }
}

/// Arithmetic-specific proof recorder
#[derive(Debug, Default)]
pub struct ArithProofRecorder {
    /// Underlying proof
    proof: TheoryProof,
    /// Constraint step IDs
    constraint_steps: Vec<TheoryStepId>,
}

impl ArithProofRecorder {
    /// Create a new arithmetic proof recorder
    #[must_use]
    pub fn new() -> Self {
        Self {
            proof: TheoryProof::new(),
            constraint_steps: Vec::new(),
        }
    }

    /// Record a bound constraint
    pub fn record_bound(&mut self, constraint: impl Into<ProofTerm>) -> TheoryStepId {
        let id = self
            .proof
            .add_axiom(TheoryRule::Custom("bound".to_string()), constraint);
        self.constraint_steps.push(id);
        id
    }

    /// Record a Farkas conflict
    pub fn record_farkas_conflict(&mut self, reasons: &[u32]) -> TheoryStepId {
        let premises: Vec<TheoryStepId> = reasons
            .iter()
            .filter_map(|&r| self.constraint_steps.get(r as usize).copied())
            .collect();
        self.proof
            .add_step(TheoryRule::LaGeneric, premises, "false")
    }

    /// Get the recorded proof
    #[must_use]
    pub fn proof(&self) -> &TheoryProof {
        &self.proof
    }

    /// Take the proof
    pub fn take_proof(&mut self) -> TheoryProof {
        std::mem::take(&mut self.proof)
    }
}

/// Array-specific proof recorder
#[derive(Debug, Default)]
pub struct ArrayProofRecorder {
    /// Underlying proof
    proof: TheoryProof,
}

impl ArrayProofRecorder {
    /// Create a new array proof recorder
    #[must_use]
    pub fn new() -> Self {
        Self {
            proof: TheoryProof::new(),
        }
    }

    /// Record a select-store axiom (same index)
    pub fn record_select_store_same(
        &mut self,
        array: impl Into<ProofTerm>,
        index: impl Into<ProofTerm>,
        value: impl Into<ProofTerm>,
    ) -> TheoryStepId {
        self.proof.read_write_same(array, index, value)
    }

    /// Record a select-store axiom (different index)
    pub fn record_select_store_diff(
        &mut self,
        neq_proof: TheoryStepId,
        array: impl Into<ProofTerm>,
        i: impl Into<ProofTerm>,
        j: impl Into<ProofTerm>,
        v: impl Into<ProofTerm>,
    ) -> TheoryStepId {
        self.proof.read_write_diff(neq_proof, array, i, j, v)
    }

    /// Get the recorded proof
    #[must_use]
    pub fn proof(&self) -> &TheoryProof {
        &self.proof
    }

    /// Take the proof
    pub fn take_proof(&mut self) -> TheoryProof {
        std::mem::take(&mut self.proof)
    }
}

/// Trait for theory solvers that support proof generation
pub trait TheoryProofProducer {
    /// Enable proof recording
    fn enable_proof(&mut self);

    /// Disable proof recording
    fn disable_proof(&mut self);

    /// Check if proof recording is enabled
    fn proof_enabled(&self) -> bool;

    /// Get the theory proof (if available)
    fn get_theory_proof(&self) -> Option<&TheoryProof>;

    /// Take the theory proof
    fn take_theory_proof(&mut self) -> Option<TheoryProof>;
}

#[cfg(test)]
mod tests;
