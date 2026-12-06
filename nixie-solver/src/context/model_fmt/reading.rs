//! The printed reading of the goal, kept from check to check (issue #72).
//!
//! At every quantifier-free `sat` the published model is read back: every
//! declared constant is rendered exactly as `(get-model)` prints it and
//! parsed back ([`Context::printed_constants`]), and every assertion in
//! scope is evaluated under the reading ([`Context::printed_model_falsifies`]).
//! The reading was built whole at every check, so n `check-sat` calls over a
//! context of n constants and n assertions cost Θ(n²) before any model was
//! ever requested – a bounded model checker's k-th step paid again for every
//! step before it.
//!
//! What is kept, in [`Context::reading`]:
//!
//! * per declared constant, the text it last printed, what the text was
//!   read from and what it read back as ([`ConstantReading`]).  A constant
//!   of a scalar sort with no value but the published model's prints from
//!   that value alone ([`ValueSource::Model`]): when the model's entry is
//!   the same, so are the text and the parsed value, and nothing is rendered
//!   or lexed.  Every other constant is rendered again; its parse-back is
//!   reused while the text is the same.
//! * per assertion, how it last read and the values it read
//!   ([`GoalReading`]): an assertion none of whose constants changed value,
//!   under the same function tables, witnesses, declarations and depth
//!   limit, reads the same.
//! * the parse-back tables (witness sorts, constructors), rebuilt when a
//!   declaration changes them, and a generation the readings are stamped
//!   with: a value parsed under other tables is not reused.
//!
//! Nothing here decides anything: the verdict path is the one it was, fed
//! the same terms it would have parsed, and a reading is reused only when
//! every input the fresh computation would have had is provably the same.

use super::class_values::ClassValues;
use super::defined_bools::DefinedBools;
use super::printed_check::PrintedFunctions;
use super::*;

/// What a declared constant's printed value was read from, when the
/// published model alone decides it.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(in crate::context) enum ValueSource {
    /// The published model's entry for the constant; `None` when it has
    /// none, and the sort's default is printed.
    Model(Option<TermId>),
    /// Anything else – a minted value, an array, a class witness, a
    /// definition – rendered again at every reading.
    Other,
}

/// One declared constant's printed value, as last read.
#[derive(Debug)]
pub(in crate::context) struct ConstantReading {
    pub source: ValueSource,
    /// The parse-back tables' generation the value was parsed under.
    pub tables: u64,
    pub text: String,
    pub value: TermId,
    /// The witnesses its parse-back created: `placeholder → constant`.
    pub witnesses: Vec<(TermId, TermId)>,
}

/// One assertion's reading under the printed model, as last evaluated.
#[derive(Debug)]
pub(in crate::context) struct GoalReading {
    /// `Some(false)`: the assertion reads false; `Some(true)`: it holds;
    /// `None`: the reading is open.
    pub holds: Option<bool>,
    /// The declared constants the reading substituted, each with the value
    /// it substituted for it.
    pub reads: Vec<(TermId, TermId)>,
}

/// The reading of the goal, as kept between checks (the module docs).
#[derive(Debug, Default)]
pub(in crate::context) struct Reading {
    pub constants: FxHashMap<TermId, ConstantReading>,
    pub goal: FxHashMap<TermId, GoalReading>,
    /// Bumped whenever the parse-back tables are rebuilt.
    pub tables: u64,
    /// The value roots and the datatype generation the tables were built
    /// at: the tables are a function of the two.
    pub tables_built_at: Option<(Vec<SortId>, u32)>,
    pub witness_sorts: FxHashMap<String, SortId>,
    pub constructors: FxHashMap<String, SortId>,
    /// The function tables and the witnesses of the last reading of the
    /// goal, with the declarations it was read at; an assertion's reading
    /// is reused only when all three are the same.
    pub functions: Option<PrintedFunctions>,
    pub witnesses: Vec<TermId>,
    pub environment: Option<(u64, u32)>,
    /// The quantifier survey's kept state (`Context::goal_is_quantified`):
    /// the roots visited so far, and whether one of them held a quantifier.
    /// Behind a `RefCell` because the survey is read through `&self`
    /// (`format_model` and its callers), like `Context::bound_scan`.
    pub quantified: core::cell::RefCell<QuantifiedScan>,
}

/// [`Context::goal_is_quantified`]'s scan, kept from call to call: the
/// terms visited over the root list scanned, and whether a quantifier was
/// found among them.  A root list that extends the kept one is scanned at
/// its new roots only.
#[derive(Debug, Default)]
pub(in crate::context) struct QuantifiedScan {
    pub scan: crate::goal_scan::KeptDagScan,
    pub found: bool,
}

/// One declared constant's row of the printed model: reused from the last
/// reading, or rendered for this one.
#[derive(Debug)]
pub(in crate::context) enum ConstText {
    Reused {
        value: TermId,
        witnesses: Vec<(TermId, TermId)>,
    },
    Fresh {
        source: ValueSource,
        text: String,
    },
}

impl Context {
    /// The model every row is read from: the published one or – only when
    /// the assertion stack is empty or the algebraic side channel is in
    /// play, where `sat` is answered without a model – an empty one.
    /// `None` when no model exists.
    pub(super) fn model_under_publication(&self) -> Option<Cow<'_, crate::solver::Model>> {
        match self.published_model() {
            Some(model) => Some(Cow::Borrowed(model)),
            None if self.assertions.is_empty() || !self.solver.nl_algebraic_values().is_empty() => {
                Some(Cow::Owned(crate::solver::Model::new()))
            }
            None => None,
        }
    }

    /// Whether `decl`'s row is the published model's entry for it, or the
    /// sort's default, and nothing else: a scalar sort no renderer consults
    /// a class, an array chain or a definition for.
    fn reads_from_the_model_alone(&self, term: TermId, sort: SortId) -> bool {
        let scalar = matches!(
            self.terms.sorts.get(sort).map(|s| &s.kind),
            Some(
                SortKind::Bool
                    | SortKind::Int
                    | SortKind::Real
                    | SortKind::String
                    | SortKind::BitVec(_)
                    | SortKind::FloatingPoint { .. }
                    | SortKind::RoundingMode
                    | SortKind::FiniteField(_)
            )
        );
        scalar && !self.maybe_defined.contains(&term)
    }

    /// Whether nothing but the model feeds a row: no literal value, no
    /// algebraic witness, no `define-fun` body value.
    fn side_channels_are_empty(&self) -> bool {
        self.published.literal_values.is_empty()
            && self.solver.nl_algebraic_values().is_empty()
            && self.alias_model_values.is_empty()
    }

    /// Every declared constant's row, in declaration order: a row the last
    /// reading already holds is reused when its source is unchanged.
    pub(super) fn declared_const_texts(
        &self,
        solver_model: &crate::solver::Model,
    ) -> Vec<(TermId, ConstText)> {
        // Built on the first row that consults a congruence class: a model
        // of scalar constants never asks, and the map walks the term arena.
        let class_values: core::cell::OnceCell<ClassValues> = core::cell::OnceCell::new();
        let mut defined = DefinedBools::default();
        let side_channels = !self.side_channels_are_empty();
        let mut rows = Vec::with_capacity(self.declared_consts.len());
        for index in 0..self.declared_consts.len() {
            let decl = &self.declared_consts[index];
            let source = if !side_channels && self.reads_from_the_model_alone(decl.term, decl.sort)
            {
                ValueSource::Model(solver_model.get(decl.term))
            } else {
                ValueSource::Other
            };
            if let ValueSource::Model(_) = source
                && let Some(cached) = self.reading.constants.get(&decl.term)
                && cached.tables == self.reading.tables
                && cached.source == source
            {
                rows.push((
                    decl.term,
                    ConstText::Reused {
                        value: cached.value,
                        witnesses: cached.witnesses.clone(),
                    },
                ));
                continue;
            }
            let text = self.declared_const_value(decl, solver_model, &class_values, &mut defined);
            rows.push((decl.term, ConstText::Fresh { source, text }));
        }
        rows
    }

    /// One declared constant's row: the same arms, in the same order, as the
    /// constant list of `(get-model)` always took.
    pub(super) fn declared_const_value(
        &self,
        decl: &crate::context::DeclaredConst,
        solver_model: &crate::solver::Model,
        class_values: &core::cell::OnceCell<ClassValues>,
        defined: &mut DefinedBools,
    ) -> String {
        let classes = || class_values.get_or_init(|| self.build_class_values(solver_model));
        if let Some(value) = self.published.literal_values.get(&decl.term) {
            value.clone()
        } else if let Some(exact) = self.solver.nl_algebraic_value(decl.term) {
            render_nl_witness_value(exact)
        } else if self.is_uninterpreted_sort(decl.sort)
            && let Some(value) = classes().get(self.class_key(decl.term))
        {
            value.to_string()
        } else if matches!(
            self.terms.sorts.get(decl.sort).map(|s| &s.kind),
            Some(SortKind::Array { .. })
        ) {
            self.array_model_value(decl.term, decl.sort, solver_model, classes())
                .unwrap_or_else(|| self.default_value(decl.sort))
        } else if let Some(value) = self.alias_model_values.get(&decl.term) {
            self.format_value_at(*value, decl.term)
        } else if let Some(val) = solver_model.get(decl.term) {
            self.format_value_at(val, decl.term)
        } else if let Some(chain) = self.removed_array_arm(decl, solver_model, class_values) {
            chain
        } else if let Some(witness) = self
            .is_uninterpreted_sort(decl.sort)
            .then(|| classes().get(self.class_key(decl.term)))
            .flatten()
        {
            witness.to_string()
        } else if let Some(value) =
            self.datatype_class_value(decl.term, decl.sort, solver_model, class_values)
        {
            value
        } else {
            defined
                .value(self, decl.term, solver_model)
                .unwrap_or_else(|| self.default_value(decl.sort))
        }
    }
}
