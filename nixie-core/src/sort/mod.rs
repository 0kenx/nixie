//! Sort system for Nixie
//!
//! Sorts represent the types of terms in SMT-LIB2. Common sorts include:
//! - Bool: Boolean values
//! - Int: Arbitrary precision integers
//! - Real: Real numbers
//! - BitVec(n): Bit vectors of width n
//! - Array(domain, range): Arrays mapping domain to range

pub mod binary_field;
pub mod field;
pub mod inference;

use field::{FieldDesc, FieldError, FieldId, FieldTable};

use crate::prelude::*;
use portable_atomic::{AtomicU32, Ordering};

/// Unique identifier for a sort
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub struct SortId(pub u32);

impl SortId {
    /// Create a new SortId from a raw value
    #[must_use]
    pub const fn new(id: u32) -> Self {
        Self(id)
    }

    /// Get the raw ID value
    #[must_use]
    pub const fn raw(self) -> u32 {
        self.0
    }
}

/// The kind of a sort
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub enum SortKind {
    /// Boolean sort
    Bool,
    /// Integer sort (arbitrary precision)
    Int,
    /// Real number sort
    Real,
    /// String sort
    String,
    /// Bit vector sort with specified width
    BitVec(u32),
    /// Floating-point sort with exponent and significand widths
    /// FloatingPoint(exponent_bits, significand_bits)
    /// Examples: Float32 = FloatingPoint(8, 24), Float64 = FloatingPoint(11, 53)
    FloatingPoint {
        /// Exponent width in bits
        eb: u32,
        /// Significand width in bits
        sb: u32,
    },
    /// Finite-set sort, parameterised by its element sort.
    ///
    /// The theory is the SMT-LIB finite-sets theory as CVC5 implements it
    /// (`src/theory/sets`): sets are *finite*, extensional, and reasoned about
    /// by propagating membership rather than by enumerating elements. That is
    /// what distinguishes it from an `Array(elem, Bool)`, which has no union,
    /// no intersection and no cardinality.
    Set(SortId),
    /// Finite-bag (multiset) sort, parameterised by its element sort.
    ///
    /// The theory is the SMT-LIB bags draft as CVC5 implements it
    /// (`src/theory/bags`): a bag is a finite map from elements to
    /// multiplicities, decided by reducing every constraint to arithmetic
    /// over `bag.count` terms – the same eager membership reduction the
    /// finite-set theory uses, with `count` playing the role both of
    /// membership and of cardinality.
    Bag(SortId),
    /// Array sort with domain and range sorts
    Array {
        /// Domain sort
        domain: SortId,
        /// Range sort
        range: SortId,
    },
    /// The SMT-LIB `FloatingPoint` theory's `RoundingMode` sort.
    ///
    /// A reserved, built-in sort with **exactly five** elements – the IEEE 754
    /// rounding modes `roundNearestTiesToEven`, `roundNearestTiesToAway`,
    /// `roundTowardPositive`, `roundTowardNegative` and `roundTowardZero`
    /// (abbreviated `RNE`, `RNA`, `RTP`, `RTN`, `RTZ`).
    ///
    /// The five modes are represented as ordinary nullary
    /// [`TermKind::Var`](crate::ast::TermKind::Var) terms interned at this
    /// sort (see [`TermManager::mk_rounding_mode`](crate::ast::TermManager::mk_rounding_mode)),
    /// so `(= m RNE)` is plain EUF and needs no theory of its own. What this
    /// variant buys is that the sort is *distinguishable*: as
    /// `Uninterpreted("RoundingMode")` it was indistinguishable from a
    /// user-declared free sort, so nothing downstream could tell that its
    /// domain is finite, that its values print as mode names rather than
    /// abstract witnesses, or that the name is reserved.
    ///
    /// The finiteness is **not** implied by this variant alone: the solver
    /// layer must still assert the closure axiom for every declared
    /// `RoundingMode` constant and the pairwise distinctness of the five modes
    /// (`nixie-solver`'s `context::rounding_mode`).
    RoundingMode,
    /// Uninterpreted sort with a name
    Uninterpreted(crate::interner::Spur),
    /// Sort parameter (used in parametric sort definitions)
    /// The Spur is the parameter name
    Parameter(crate::interner::Spur),
    /// Parametric sort application: name applied to argument sorts
    /// Example: (List Int) where List is the name and \[Int\] are the args
    Parametric {
        /// Name of the parametric sort
        name: crate::interner::Spur,
        /// Sort arguments
        args: smallvec::SmallVec<[SortId; 2]>,
    },
    /// Datatype sort
    /// Reference to a datatype definition by name
    Datatype(crate::interner::Spur),
    /// Finite-field sort (prime or explicit binary extension), identified by its
    /// interned [`FieldId`] in the [`FieldTable`] owned by
    /// [`SortManager`].
    ///
    /// A `u32` payload rather than the modulus itself: `SortKind` is the
    /// interner key (hashed and compared on every `Sorts::intern` lookup),
    /// and the ZK moduli are 254 bits wide – the id keeps comparisons O(1)
    /// and gives the per-field derived data a home computed once. See
    /// `sort::field` for the design.
    FiniteField(FieldId),
    /// Native finite sequences over the given element sort.
    Seq(SortId),
}

/// A sort in the SMT-LIB2 sense
#[derive(Debug, Clone)]
pub struct Sort {
    /// Unique identifier
    pub id: SortId,
    /// The kind of this sort
    pub kind: SortKind,
}

impl Sort {
    /// Check if this is a boolean sort
    #[must_use]
    pub fn is_bool(&self) -> bool {
        matches!(self.kind, SortKind::Bool)
    }

    /// Check if this is an integer sort
    #[must_use]
    pub fn is_int(&self) -> bool {
        matches!(self.kind, SortKind::Int)
    }

    /// Check if this is a real sort
    #[must_use]
    pub fn is_real(&self) -> bool {
        matches!(self.kind, SortKind::Real)
    }

    /// Check if this is a string sort
    #[must_use]
    pub fn is_string(&self) -> bool {
        matches!(self.kind, SortKind::String)
    }

    /// Check if this is a finite-set sort
    #[must_use]
    pub fn is_set(&self) -> bool {
        matches!(self.kind, SortKind::Set(_))
    }

    /// The element sort of a finite-set sort.
    #[must_use]
    pub fn set_element(&self) -> Option<SortId> {
        match self.kind {
            SortKind::Set(e) => Some(e),
            _ => None,
        }
    }

    /// Check if this is a finite-bag (multiset) sort.
    #[must_use]
    pub fn is_bag(&self) -> bool {
        matches!(self.kind, SortKind::Bag(_))
    }

    /// The element sort of a finite-bag sort.
    #[must_use]
    pub fn bag_element(&self) -> Option<SortId> {
        match self.kind {
            SortKind::Bag(e) => Some(e),
            _ => None,
        }
    }

    /// Check if this is a finite-field sort
    #[must_use]
    pub fn is_finite_field(&self) -> bool {
        matches!(self.kind, SortKind::FiniteField(_))
    }

    /// The [`FieldId`] of a finite-field sort.
    #[must_use]
    pub fn finite_field(&self) -> Option<FieldId> {
        match self.kind {
            SortKind::FiniteField(id) => Some(id),
            _ => None,
        }
    }

    /// Check if this is a bit vector sort
    #[must_use]
    pub fn is_bitvec(&self) -> bool {
        matches!(self.kind, SortKind::BitVec(_))
    }

    /// Get the bit vector width if this is a bit vector sort
    #[must_use]
    pub fn bitvec_width(&self) -> Option<u32> {
        match self.kind {
            SortKind::BitVec(w) => Some(w),
            _ => None,
        }
    }

    /// Check if this is a floating-point sort
    #[must_use]
    pub fn is_float(&self) -> bool {
        matches!(self.kind, SortKind::FloatingPoint { .. })
    }

    /// Check if this is the reserved `RoundingMode` sort
    #[must_use]
    pub fn is_rounding_mode(&self) -> bool {
        matches!(self.kind, SortKind::RoundingMode)
    }

    /// Get the exponent and significand widths if this is a floating-point sort
    #[must_use]
    pub fn float_format(&self) -> Option<(u32, u32)> {
        match self.kind {
            SortKind::FloatingPoint { eb, sb } => Some((eb, sb)),
            _ => None,
        }
    }
}

/// Datatype constructor for algebraic datatypes.
///
/// Represents a constructor for an algebraic datatype like `cons` in a list type.
/// Stored declarations use names interned by their `SortManager`.
/// `TermManager::declare_datatype` accepts term-local names and converts them.
#[derive(Debug, Clone)]
pub struct DataTypeConstructor {
    /// Name of the constructor
    pub name: crate::interner::Spur,
    /// Selector names and their sorts (field name, field sort)
    pub selectors: smallvec::SmallVec<[(crate::interner::Spur, SortId); 4]>,
}

/// Parametric sort declaration
///
/// Represents a declared parametric sort like `(declare-sort List 1)`
/// where the sort takes a specified number of parameters.
#[derive(Debug, Clone)]
pub struct ParametricSortDecl {
    /// Name of the parametric sort
    pub name: crate::interner::Spur,
    /// Number of parameters this sort takes
    pub arity: usize,
}

/// Parametric sort definition
///
/// Represents a defined parametric sort like `(define-sort (List T) (Array Int T))`
/// where T is a sort parameter.
#[derive(Debug, Clone)]
pub struct ParametricSortDef {
    /// Name of the parametric sort
    pub name: crate::interner::Spur,
    /// Parameter names
    pub params: smallvec::SmallVec<[crate::interner::Spur; 2]>,
    /// The body sort expression (may reference parameters)
    pub body: SortId,
}

/// Datatype definition
///
/// Represents an algebraic datatype like List or Tree.
/// Can be recursive (e.g., `(List (cons (car T) (cdr (List T)))) (nil)`).
#[derive(Debug, Clone)]
pub struct DataTypeDef {
    /// Name of the datatype
    pub name: crate::interner::Spur,
    /// The sort ID for this datatype (self-reference for recursive types)
    pub sort_id: SortId,
    /// Constructors for this datatype
    pub constructors: Vec<DataTypeConstructor>,
}

/// Manager for sorts, handling canonicalization and interning
#[derive(Debug)]
pub struct SortManager {
    sorts: Vec<Sort>,
    has_sequences: bool,
    cache: FxHashMap<SortKind, SortId>,
    next_id: AtomicU32,
    /// Pre-allocated common sorts
    pub bool_sort: SortId,
    /// Integer sort
    pub int_sort: SortId,
    /// Real sort
    pub real_sort: SortId,
    /// The reserved `RoundingMode` sort (SMT-LIB `FloatingPoint` theory).
    ///
    /// Interned eagerly in [`SortManager::new`] beside `bool`/`int`/`real`
    /// rather than lazily like the string and float sorts: the parser needs it
    /// on the *rejection* path too (to tell a reserved-name misuse from an
    /// ordinary uninterpreted sort), where a `&mut SortManager` is not always
    /// in reach.
    pub rounding_mode_sort: SortId,
    /// String sort (cached)
    string_sort_cached: Option<SortId>,
    /// Floating-point sorts (cached for common sizes)
    float16_sort_cached: Option<SortId>,
    float32_sort_cached: Option<SortId>,
    float64_sort_cached: Option<SortId>,
    float128_sort_cached: Option<SortId>,
    /// Sort aliases: maps alias names to their underlying sorts
    aliases: FxHashMap<crate::interner::Spur, SortId>,
    /// String interner for alias names
    interner: crate::interner::Rodeo,
    /// Declared parametric sorts (name -> arity)
    parametric_decls: FxHashMap<crate::interner::Spur, ParametricSortDecl>,
    /// Defined parametric sorts (name -> definition)
    parametric_defs: FxHashMap<crate::interner::Spur, ParametricSortDef>,
    /// Datatype definitions (name -> definition)
    datatypes: FxHashMap<crate::interner::Spur, DataTypeDef>,
    /// Counted at every [`Self::declare_datatype`]: a reader that memoizes
    /// something derived from a datatype definition compares this to know
    /// whether its memo predates the definitions it was built from (a
    /// redeclaration under the same name replaces the definition in
    /// place, which nothing else about the definition reveals).
    datatype_generation: u32,
    /// Finite fields interned by `(_ FiniteField <order>)` sorts.
    fields: FieldTable,
}

impl Default for SortManager {
    fn default() -> Self {
        Self::new()
    }
}

impl SortManager {
    /// Create a new sort manager with pre-allocated common sorts
    #[must_use]
    pub fn new() -> Self {
        let mut manager = Self {
            sorts: Vec::with_capacity(64),
            has_sequences: false,
            cache: FxHashMap::default(),
            next_id: AtomicU32::new(0),
            bool_sort: SortId(0),
            int_sort: SortId(1),
            real_sort: SortId(2),
            rounding_mode_sort: SortId(3),
            string_sort_cached: None,
            float16_sort_cached: None,
            float32_sort_cached: None,
            float64_sort_cached: None,
            float128_sort_cached: None,
            aliases: FxHashMap::default(),
            #[cfg(feature = "std")]
            interner: crate::interner::Rodeo::with_hasher(
                crate::interner::FxBuildHasherDbg::default(),
            ),
            // The `no_std` interner has no hasher to take.
            #[cfg(not(feature = "std"))]
            interner: crate::interner::Rodeo::default(),
            parametric_decls: FxHashMap::default(),
            parametric_defs: FxHashMap::default(),
            datatypes: FxHashMap::default(),
            datatype_generation: 0,
            fields: FieldTable::new(),
        };

        // Pre-allocate common sorts
        manager.bool_sort = manager.intern(SortKind::Bool);
        manager.int_sort = manager.intern(SortKind::Int);
        manager.real_sort = manager.intern(SortKind::Real);
        manager.rounding_mode_sort = manager.intern(SortKind::RoundingMode);

        manager
    }

    /// Look up an already-interned sort kind, without interning.
    ///
    /// Needed where only `&SortManager` is available – sort *inference* is one
    /// such place, and it must not be able to create sorts as a side effect of
    /// being asked a question.
    #[must_use]
    pub fn find(&self, kind: &SortKind) -> Option<SortId> {
        self.cache.get(kind).copied()
    }

    /// Whether any native sequence sort has been interned.
    pub fn has_sequences(&self) -> bool {
        self.has_sequences
    }

    /// Intern a sort kind, returning its unique ID.
    pub fn intern(&mut self, kind: SortKind) -> SortId {
        self.has_sequences |= matches!(kind, SortKind::Seq(_));
        if let Some(&id) = self.cache.get(&kind) {
            return id;
        }

        let id = SortId(self.next_id.fetch_add(1, Ordering::Relaxed));
        let sort = Sort {
            id,
            kind: kind.clone(),
        };
        self.sorts.push(sort);
        self.cache.insert(kind, id);
        id
    }

    /// Get a sort by its ID
    #[must_use]
    pub fn get(&self, id: SortId) -> Option<&Sort> {
        self.sorts.get(id.0 as usize)
    }

    /// Create a bit vector sort with the given width
    pub fn bitvec(&mut self, width: u32) -> SortId {
        self.intern(SortKind::BitVec(width))
    }

    /// Create a native finite-sequence sort over `element`.
    pub fn seq(&mut self, element: SortId) -> SortId {
        self.intern(SortKind::Seq(element))
    }

    /// Intern a finite-set sort.
    pub fn set(&mut self, element: SortId) -> SortId {
        self.intern(SortKind::Set(element))
    }

    /// Create a finite-bag (multiset) sort over `element`.
    pub fn bag(&mut self, element: SortId) -> SortId {
        self.intern(SortKind::Bag(element))
    }

    /// Create an array sort with the given domain and range
    pub fn array(&mut self, domain: SortId, range: SortId) -> SortId {
        self.intern(SortKind::Array { domain, range })
    }

    /// Get or create the string sort
    pub fn string_sort(&mut self) -> SortId {
        if let Some(id) = self.string_sort_cached {
            id
        } else {
            let id = self.intern(SortKind::String);
            self.string_sort_cached = Some(id);
            id
        }
    }

    /// Create a floating-point sort with custom exponent and significand widths
    pub fn float_sort(&mut self, eb: u32, sb: u32) -> SortId {
        self.intern(SortKind::FloatingPoint { eb, sb })
    }

    /// Intern the finite-field sort of prime order `p`, whose numeral was
    /// parsed arbitrarily wide.
    ///
    /// Errors honestly when the order is not a prime this build can certify
    /// (composite, 0, 1): a non-prime order must never be silently
    /// reinterpreted as ℤ_n. See [`FieldTable::intern_prime`].
    pub fn finite_field(&mut self, p: num_bigint::BigUint) -> Result<SortId, FieldError> {
        let id = self.fields.intern_prime(p)?;
        Ok(self.intern(SortKind::FiniteField(id)))
    }

    /// Intern a binary extension field with an explicit defining polynomial.
    pub fn binary_field(&mut self, polynomial: num_bigint::BigUint) -> Result<SortId, FieldError> {
        let id = self.fields.intern_binary(polynomial)?;
        Ok(self.intern(SortKind::FiniteField(id)))
    }

    /// Look up an already-interned finite-field sort by order, without
    /// interning (or classifying) anything.
    #[must_use]
    pub fn find_finite_field(&self, p: &num_bigint::BigUint) -> Option<SortId> {
        let id = self.fields.find(p)?;
        self.find(&SortKind::FiniteField(id))
    }

    /// The finite-field table (primality evidence, moduli).
    #[must_use]
    pub fn field_table(&self) -> &FieldTable {
        &self.fields
    }

    /// A field's description, by id.
    #[must_use]
    pub fn field_desc(&self, id: FieldId) -> Option<&FieldDesc> {
        self.fields.get(id)
    }

    /// Get or create Float16 sort (IEEE 754 half precision: 5 exponent, 11 significand)
    pub fn float16_sort(&mut self) -> SortId {
        if let Some(id) = self.float16_sort_cached {
            id
        } else {
            let id = self.intern(SortKind::FloatingPoint { eb: 5, sb: 11 });
            self.float16_sort_cached = Some(id);
            id
        }
    }

    /// Get or create Float32 sort (IEEE 754 single precision: 8 exponent, 24 significand)
    pub fn float32_sort(&mut self) -> SortId {
        if let Some(id) = self.float32_sort_cached {
            id
        } else {
            let id = self.intern(SortKind::FloatingPoint { eb: 8, sb: 24 });
            self.float32_sort_cached = Some(id);
            id
        }
    }

    /// Get or create Float64 sort (IEEE 754 double precision: 11 exponent, 53 significand)
    pub fn float64_sort(&mut self) -> SortId {
        if let Some(id) = self.float64_sort_cached {
            id
        } else {
            let id = self.intern(SortKind::FloatingPoint { eb: 11, sb: 53 });
            self.float64_sort_cached = Some(id);
            id
        }
    }

    /// Get or create Float128 sort (IEEE 754 quad precision: 15 exponent, 113 significand)
    pub fn float128_sort(&mut self) -> SortId {
        if let Some(id) = self.float128_sort_cached {
            id
        } else {
            let id = self.intern(SortKind::FloatingPoint { eb: 15, sb: 113 });
            self.float128_sort_cached = Some(id);
            id
        }
    }

    /// Define a sort alias
    ///
    /// # Example
    /// ```ignore
    /// // type Word = BitVec(32)
    /// let bv32 = manager.bitvec(32);
    /// manager.define_alias("Word", bv32);
    /// ```
    pub fn define_alias(&mut self, name: &str, sort: SortId) {
        let key = self.interner.get_or_intern(name);
        self.aliases.insert(key, sort);
    }

    /// Look up a sort alias by name
    ///
    /// Returns the underlying sort if the alias exists, None otherwise
    #[must_use]
    pub fn resolve_alias(&self, name: &str) -> Option<SortId> {
        let key = self.interner.get(name)?;
        self.aliases.get(&key).copied()
    }

    /// Check if a name is defined as an alias
    #[must_use]
    pub fn is_alias(&self, name: &str) -> bool {
        self.resolve_alias(name).is_some()
    }

    /// Get all defined aliases
    #[must_use]
    pub fn aliases(&self) -> Vec<(String, SortId)> {
        self.aliases
            .iter()
            .map(|(key, &sort)| (self.interner.resolve(key).to_string(), sort))
            .collect()
    }

    /// Remove an alias definition
    pub fn undefine_alias(&mut self, name: &str) -> Option<SortId> {
        let key = self.interner.get(name)?;
        self.aliases.remove(&key)
    }

    /// Resolve a sort by name, checking aliases first
    ///
    /// This is useful for parsing where you want to support both
    /// built-in sorts and user-defined aliases
    #[must_use]
    pub fn resolve_by_name(&self, name: &str) -> Option<SortId> {
        // Check aliases first
        if let Some(sort_id) = self.resolve_alias(name) {
            return Some(sort_id);
        }

        // Check built-in sorts
        match name {
            "Bool" => Some(self.bool_sort),
            "Int" => Some(self.int_sort),
            "Real" => Some(self.real_sort),
            _ => None,
        }
    }

    // ======== Parametric Sorts ========

    /// Declare a parametric sort
    ///
    /// This corresponds to `(declare-sort Name arity)` in SMT-LIB2.
    /// A declared parametric sort is an uninterpreted sort constructor.
    ///
    /// # Example
    /// ```ignore
    /// // (declare-sort List 1)
    /// manager.declare_parametric_sort("List", 1);
    ///
    /// // (declare-sort Pair 2)
    /// manager.declare_parametric_sort("Pair", 2);
    /// ```
    pub fn declare_parametric_sort(&mut self, name: &str, arity: usize) {
        let key = self.interner.get_or_intern(name);
        self.parametric_decls
            .insert(key, ParametricSortDecl { name: key, arity });
    }

    /// Check if a parametric sort with the given name is declared
    #[must_use]
    pub fn is_parametric_sort_declared(&self, name: &str) -> bool {
        self.interner
            .get(name)
            .is_some_and(|key| self.parametric_decls.contains_key(&key))
    }

    /// Get the arity of a declared parametric sort
    #[must_use]
    pub fn parametric_sort_arity(&self, name: &str) -> Option<usize> {
        let key = self.interner.get(name)?;
        self.parametric_decls.get(&key).map(|d| d.arity)
    }

    /// Define a parametric sort
    ///
    /// This corresponds to `(define-sort (Name params...) body)` in SMT-LIB2.
    /// A defined parametric sort is a sort alias with parameters.
    ///
    /// # Example
    /// ```ignore
    /// // (define-sort (List T) (Array Int T))
    /// // First create a parameter sort for T
    /// let t_param = manager.mk_sort_parameter("T");
    /// let array_sort = manager.array(manager.int_sort, t_param);
    /// manager.define_parametric_sort("List", &["T"], array_sort);
    /// ```
    pub fn define_parametric_sort(&mut self, name: &str, params: &[&str], body: SortId) {
        let key = self.interner.get_or_intern(name);
        let param_spurs: smallvec::SmallVec<[crate::interner::Spur; 2]> = params
            .iter()
            .map(|&p| self.interner.get_or_intern(p))
            .collect();

        self.parametric_defs.insert(
            key,
            ParametricSortDef {
                name: key,
                params: param_spurs,
                body,
            },
        );
    }

    /// Check if a parametric sort with the given name is defined
    #[must_use]
    pub fn is_parametric_sort_defined(&self, name: &str) -> bool {
        self.interner
            .get(name)
            .is_some_and(|key| self.parametric_defs.contains_key(&key))
    }

    /// Create a sort parameter
    ///
    /// Used when building parametric sort definitions.
    pub fn mk_sort_parameter(&mut self, name: &str) -> SortId {
        let key = self.interner.get_or_intern(name);
        self.intern(SortKind::Parameter(key))
    }

    /// Instantiate a parametric sort with concrete sort arguments
    ///
    /// # Example
    /// ```ignore
    /// // Create (List Int)
    /// let list_int = manager.instantiate_parametric_sort("List", &[manager.int_sort]);
    /// ```
    pub fn instantiate_parametric_sort(
        &mut self,
        name: &str,
        args: &[SortId],
    ) -> Result<SortId, String> {
        let key = self.interner.get_or_intern(name);

        // Check if it's a declared parametric sort (uninterpreted)
        if let Some(decl) = self.parametric_decls.get(&key).cloned() {
            if args.len() != decl.arity {
                return Err(format!(
                    "Sort {} expects {} arguments, got {}",
                    name,
                    decl.arity,
                    args.len()
                ));
            }

            // Create a parametric sort application
            let args_vec: smallvec::SmallVec<[SortId; 2]> = args.iter().copied().collect();
            let sort_id = self.intern(SortKind::Parametric {
                name: key,
                args: args_vec,
            });
            return Ok(sort_id);
        }

        // Check if it's a defined parametric sort (with body)
        if let Some(def) = self.parametric_defs.get(&key).cloned() {
            if args.len() != def.params.len() {
                return Err(format!(
                    "Sort {} expects {} arguments, got {}",
                    name,
                    def.params.len(),
                    args.len()
                ));
            }

            // Build substitution map: param -> arg
            let subst: FxHashMap<SortId, SortId> = def
                .params
                .iter()
                .zip(args.iter())
                .map(|(&param_spur, &arg_sort)| {
                    let param_sort = self.intern(SortKind::Parameter(param_spur));
                    (param_sort, arg_sort)
                })
                .collect();

            // Apply substitution to the body
            let instantiated = self.substitute_sort(def.body, &subst);
            return Ok(instantiated);
        }

        Err(format!("Unknown parametric sort: {}", name))
    }

    /// Immediate sub-sorts of a sort, in the order they appear
    ///
    /// Arrays, sequences, sets, bags and parametric applications have
    /// structural children; the remaining kinds are leaves.
    fn sub_sorts(&self, sort_id: SortId) -> smallvec::SmallVec<[SortId; 2]> {
        match self.get(sort_id).map(|s| &s.kind) {
            Some(SortKind::Seq(e) | SortKind::Set(e) | SortKind::Bag(e)) => smallvec::smallvec![*e],
            Some(SortKind::Array { domain, range }) => smallvec::smallvec![*domain, *range],
            Some(SortKind::Parametric { args, .. }) => args.iter().copied().collect(),
            _ => smallvec::SmallVec::new(),
        }
    }

    /// Substitute sort parameters with concrete sorts
    ///
    /// Driven by an explicit stack rather than recursion: this is public API,
    /// so the nesting depth of `sort_id` is not bounded by any parser limit.
    /// The traversal is two-phase – a DFS that records a post-order over the
    /// reachable sorts, then a single linear rebuild pass – so a shared
    /// sub-sort is visited once instead of once per path through the DAG.
    pub fn substitute_sort(
        &mut self,
        sort_id: SortId,
        subst: &FxHashMap<SortId, SortId>,
    ) -> SortId {
        // Phase 1: post-order over the reachable sorts. A sort that is
        // directly substituted is a leaf – its structure is discarded.
        let mut visited: FxHashSet<SortId> = FxHashSet::default();
        let mut post_order: Vec<SortId> = Vec::new();
        let mut stack: Vec<(SortId, bool)> = vec![(sort_id, false)];

        while let Some((id, expanded)) = stack.pop() {
            if expanded {
                post_order.push(id);
                continue;
            }
            if !visited.insert(id) {
                continue;
            }
            stack.push((id, true));
            if subst.contains_key(&id) {
                continue;
            }
            for child in self.sub_sorts(id) {
                stack.push((child, false));
            }
        }

        // Phase 2: rebuild bottom-up. Every child of `id` precedes it in
        // `post_order`, so its result is already in `replacements`.
        let mut replacements: FxHashMap<SortId, SortId> = FxHashMap::default();
        for id in post_order {
            if let Some(&replacement) = subst.get(&id) {
                replacements.insert(id, replacement);
                continue;
            }

            let Some(kind) = self.get(id).map(|s| s.kind.clone()) else {
                // Unknown sort: nothing to substitute into.
                replacements.insert(id, id);
                continue;
            };

            let rebuilt = match kind {
                SortKind::Bool
                | SortKind::Int
                | SortKind::Real
                | SortKind::String
                | SortKind::BitVec(_)
                | SortKind::FloatingPoint { .. }
                | SortKind::RoundingMode
                | SortKind::Uninterpreted(_)
                | SortKind::Datatype(_)
                | SortKind::FiniteField(_)
                // A parameter not in `subst` stays free.
                | SortKind::Parameter(_) => id,
                SortKind::Seq(elem) => {
                    let new_elem = replacements.get(&elem).copied().unwrap_or(elem);
                    self.seq(new_elem)
                }
                SortKind::Set(elem) => {
                    let new_elem = replacements.get(&elem).copied().unwrap_or(elem);
                    if new_elem == elem { id } else { self.set(new_elem) }
                }
                SortKind::Bag(elem) => {
                    let new_elem = replacements.get(&elem).copied().unwrap_or(elem);
                    if new_elem == elem { id } else { self.bag(new_elem) }
                }
                SortKind::Array { domain, range } => {
                    let new_domain = replacements.get(&domain).copied().unwrap_or(domain);
                    let new_range = replacements.get(&range).copied().unwrap_or(range);
                    if new_domain == domain && new_range == range {
                        id
                    } else {
                        self.array(new_domain, new_range)
                    }
                }
                SortKind::Parametric { name, args } => {
                    let new_args: smallvec::SmallVec<[SortId; 2]> = args
                        .iter()
                        .map(|arg| replacements.get(arg).copied().unwrap_or(*arg))
                        .collect();

                    if new_args.iter().zip(args.iter()).all(|(a, b)| a == b) {
                        id
                    } else {
                        self.intern(SortKind::Parametric {
                            name,
                            args: new_args,
                        })
                    }
                }
            };
            replacements.insert(id, rebuilt);
        }

        replacements.get(&sort_id).copied().unwrap_or(sort_id)
    }

    /// Get the name of a sort if it has one
    #[must_use]
    pub fn sort_name(&self, sort_id: SortId) -> Option<String> {
        let sort = self.get(sort_id)?;
        match &sort.kind {
            SortKind::Bool => Some("Bool".to_string()),
            SortKind::Int => Some("Int".to_string()),
            SortKind::Real => Some("Real".to_string()),
            SortKind::String => Some("String".to_string()),
            SortKind::BitVec(w) => Some(format!("BitVec({})", w)),
            SortKind::FloatingPoint { eb, sb } => Some(format!("FloatingPoint({}, {})", eb, sb)),
            SortKind::RoundingMode => Some("RoundingMode".to_string()),
            SortKind::Seq(_) => Some("Seq".to_string()),
            SortKind::Set(_) => Some("Set".to_string()),
            SortKind::Bag(_) => Some("Bag".to_string()),
            SortKind::FiniteField(id) => self.fields.get(*id).map(|f| f.sort_syntax()),
            SortKind::Array { .. } => Some("Array".to_string()),
            // `try_resolve`, not `resolve`, and that is not defensiveness.
            // There are **two** interners in play – a `TermManager`'s and this
            // `SortManager`'s – and the codebase splits names between them:
            // `SortKind::Uninterpreted` names are interned by the SMT-LIB
            // parser (and read back by the printer) through the *term*
            // manager's, while a datatype's own name is interned here. A key
            // from the other interner is an out-of-range index, and
            // `resolve` panics on it: `assertion failed: key.into_usize() <
            // self.strings.len()`. Returning `None` says "this manager cannot
            // name that sort", which is the truth.
            SortKind::Uninterpreted(spur)
            | SortKind::Parameter(spur)
            | SortKind::Datatype(spur) => self.interner.try_resolve(spur).map(ToString::to_string),
            SortKind::Parametric { name, .. } => {
                self.interner.try_resolve(name).map(ToString::to_string)
            }
        }
    }

    /// Whether `sort_id` is, or structurally contains, the reserved
    /// [`SortKind::RoundingMode`] sort.
    ///
    /// `RoundingMode` is a first-class sort only in *nullary* declaration
    /// position: the finiteness axioms that give it its five-element domain
    /// are attached per declared constant, and there is no machinery to attach
    /// them to the (unboundedly many) rounding modes reachable through a
    /// function's range, an array's range, or a datatype field. Callers use
    /// this predicate to reject those positions honestly instead of accepting
    /// a `RoundingMode` that silently behaves like an infinite free sort.
    ///
    /// The walk is iterative (explicit stack + visited set) because `Array`
    /// and `Parametric` nesting is input-controlled and a shared sub-sort can
    /// otherwise be revisited once per path through the DAG.
    #[must_use]
    pub fn sort_mentions_rounding_mode(&self, sort_id: SortId) -> bool {
        let mut visited: FxHashSet<SortId> = FxHashSet::default();
        let mut stack: Vec<SortId> = vec![sort_id];
        while let Some(id) = stack.pop() {
            if !visited.insert(id) {
                continue;
            }
            match self.get(id).map(|s| &s.kind) {
                Some(SortKind::RoundingMode) => return true,
                Some(SortKind::Array { domain, range }) => {
                    stack.push(*domain);
                    stack.push(*range);
                }
                Some(SortKind::Parametric { args, .. }) => stack.extend(args.iter().copied()),
                // Every other kind is a leaf for this question. A `Datatype`
                // is deliberately *not* descended into here: its field sorts
                // are checked where the datatype is declared (the selector
                // sorts), which is the position a user can actually write a
                // `RoundingMode` in, and descending a recursive datatype
                // definition from a `SortId` alone has no fixed point.
                _ => {}
            }
        }
        false
    }

    /// Check if a sort is a parametric sort (instantiated)
    #[must_use]
    pub fn is_parametric(&self, sort_id: SortId) -> bool {
        self.get(sort_id)
            .is_some_and(|s| matches!(s.kind, SortKind::Parametric { .. }))
    }

    /// Check if a sort is a sort parameter
    #[must_use]
    pub fn is_sort_parameter(&self, sort_id: SortId) -> bool {
        self.get(sort_id)
            .is_some_and(|s| matches!(s.kind, SortKind::Parameter(_)))
    }

    /// Get the parameter name if this is a sort parameter
    #[must_use]
    pub fn parameter_name(&self, sort_id: SortId) -> Option<&str> {
        let sort = self.get(sort_id)?;
        if let SortKind::Parameter(spur) = &sort.kind {
            Some(self.interner.resolve(spur))
        } else {
            None
        }
    }

    /// Get the arguments of a parametric sort
    #[must_use]
    pub fn parametric_args(&self, sort_id: SortId) -> Option<&[SortId]> {
        let sort = self.get(sort_id)?;
        if let SortKind::Parametric { args, .. } = &sort.kind {
            Some(args.as_slice())
        } else {
            None
        }
    }

    // ======== Datatype Support ========

    /// Declare a datatype
    ///
    /// Creates a new datatype sort with the given name and constructors.
    /// Supports recursive datatypes (e.g., List, Tree).
    ///
    /// # Example
    /// ```ignore
    /// // Declare a List datatype:
    /// // (declare-datatype List
    /// //   ((cons (car Int) (cdr List))
    /// //    (nil)))
    /// let list_sort = manager.mk_datatype_sort("List");
    /// let cons = DataTypeConstructor {
    ///     name: manager.intern_str("cons"),
    ///     selectors: smallvec![
    ///         (manager.intern_str("car"), manager.int_sort),
    ///         (manager.intern_str("cdr"), list_sort),
    ///     ],
    /// };
    /// let nil = DataTypeConstructor {
    ///     name: manager.intern_str("nil"),
    ///     selectors: smallvec![],
    /// };
    /// manager.declare_datatype("List", vec![cons, nil]);
    /// ```
    pub fn declare_datatype(&mut self, name: &str, constructors: Vec<DataTypeConstructor>) {
        self.datatype_generation = self.datatype_generation.wrapping_add(1);
        let key = self.interner.get_or_intern(name);

        // Create the sort for this datatype
        let sort_id = self.intern(SortKind::Datatype(key));

        // Store the datatype definition
        self.datatypes.insert(
            key,
            DataTypeDef {
                name: key,
                sort_id,
                constructors,
            },
        );
    }

    /// Create a datatype sort reference
    ///
    /// This is used when building recursive datatypes.
    /// It creates a forward reference to a datatype that will be defined later.
    pub fn mk_datatype_sort(&mut self, name: &str) -> SortId {
        let key = self.interner.get_or_intern(name);
        self.intern(SortKind::Datatype(key))
    }

    /// Get a datatype definition by name
    #[must_use]
    pub fn get_datatype(&self, name: &str) -> Option<&DataTypeDef> {
        let key = self.interner.get(name)?;
        self.datatypes.get(&key)
    }

    /// Whether a datatype has been declared (forward sort references do not count).
    #[must_use]
    pub fn has_datatypes(&self) -> bool {
        !self.datatypes.is_empty()
    }

    /// How many datatype definitions have been declared in all: changes at
    /// every [`Self::declare_datatype`], so a memo derived from a
    /// definition can tell whether it predates the current definitions.
    #[must_use]
    pub fn datatype_generation(&self) -> u32 {
        self.datatype_generation
    }

    /// Check if a datatype with the given name is declared
    #[must_use]
    pub fn is_datatype_declared(&self, name: &str) -> bool {
        self.interner
            .get(name)
            .is_some_and(|key| self.datatypes.contains_key(&key))
    }

    /// Check if a sort is a datatype sort
    #[must_use]
    pub fn is_datatype(&self, sort_id: SortId) -> bool {
        self.get(sort_id)
            .is_some_and(|s| matches!(s.kind, SortKind::Datatype(_)))
    }

    /// Get the datatype name if this is a datatype sort
    #[must_use]
    pub fn datatype_name(&self, sort_id: SortId) -> Option<&str> {
        let sort = self.get(sort_id)?;
        if let SortKind::Datatype(spur) = &sort.kind {
            Some(self.interner.resolve(spur))
        } else {
            None
        }
    }

    /// Intern a string into the interner
    ///
    /// This is used for creating Spur values for datatype constructors and selectors.
    pub fn intern_str(&mut self, s: &str) -> crate::interner::Spur {
        self.interner.get_or_intern(s)
    }

    /// Resolve a Spur back to a string
    #[must_use]
    pub fn resolve_spur(&self, spur: crate::interner::Spur) -> &str {
        self.interner.resolve(&spur)
    }
}

#[cfg(test)]
mod tests;
