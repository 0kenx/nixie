//! Knob tables: the declared form of a crate's experiment switches and
//! diagnostics (ADR 0028).
//!
//! The typed configuration is the library's interface and the `NIXIE_*`
//! variables are the user's. A crate declares every variable it reads as
//! one row of a table, and the table is one struct: [`crate::knob_table`] writes
//! the struct, its typed default and a `from_env` that reads every row's
//! variable once. A crate's configuration carries its knobs as a field, so
//! two solvers in one process differ in any switch with no environment
//! change; a diagnostics table is read once into a process-wide memo, since
//! a diagnostic is the subscriber's and the user's, never a solver's.
//!
//! One row is one rule. The eight truthiness conventions the read sites
//! grew (`== "1"`, `!= "0"`, non-empty and not `0`, `"true"` either case, …)
//! are named functions here, and a row names the one it keeps; a composite
//! rule reads its other variables through [`crate::env::get_str`]. The
//! registry (`agent/memory/guides/environment.md`) is generated from the
//! rows.
//!
//! ```
//! use nixie_base::knob_table;
//! use nixie_base::knobs::{self, F64Knob, Value};
//!
//! knob_table! {
//!     /// The example's switches.
//!     pub struct ExampleKnobs {
//!         /// `NIXIE_EXAMPLE_SWEEP`: on unless `0`.
//!         pub sweep: bool = "NIXIE_EXAMPLE_SWEEP", true, knobs::on_unless_zero;
//!         /// `NIXIE_EXAMPLE_EFFORT`: an integer, at most 10 000.
//!         pub effort: u64 = "NIXIE_EXAMPLE_EFFORT", 400, |v: Value<'_>| knobs::parse_trim::<u64>(v).map(|n| n.min(10_000));
//!         /// `NIXIE_EXAMPLE_MARGIN`: a non-negative number.
//!         pub margin: F64Knob = "NIXIE_EXAMPLE_MARGIN", F64Knob(1.1),
//!             |v: Value<'_>| knobs::parse::<f64>(v).filter(|m| *m >= 1.0).map(F64Knob);
//!     }
//! }
//!
//! // The default is the typed one; the environment is read by `from_env` alone.
//! let k = ExampleKnobs::default();
//! assert!(k.sweep && k.effort == 400 && k.margin == F64Knob(1.1));
//! assert_eq!(ExampleKnobs::from_env(), k);
//! ```
//!
//! The doc-test's last assertion holds because no `NIXIE_EXAMPLE_*`
//! variable is set where the tests run; a variable set in the environment
//! is what `from_env` is for.

/// A knob holding an `f64`, equal by bits: a knob table is `Eq`, so a
/// configuration carrying one compares by value (the verdict cache does),
/// and a floating-point row must not be the field that stops it.
#[derive(Debug, Clone, Copy, Default)]
pub struct F64Knob(pub f64);

impl PartialEq for F64Knob {
    fn eq(&self, other: &Self) -> bool {
        self.0.to_bits() == other.0.to_bits()
    }
}

impl Eq for F64Knob {}

/// A row's value as its rule receives it: the variable's text, or `None`
/// when unset (or not Unicode: the tables read text).
pub type Value<'a> = Option<&'a str>;

/// Set: on unless the value is `0` (`""` is on).
pub fn on_unless_zero(v: Value<'_>) -> Option<bool> {
    v.map(|v| v != "0")
}

/// Set: on unless the value is `0` or `false` in any case.
pub fn on_unless_zero_or_false(v: Value<'_>) -> Option<bool> {
    v.map(|v| v != "0" && !v.eq_ignore_ascii_case("false"))
}

/// Set: on unless the value is `0` or empty.
pub fn on_unless_zero_or_empty(v: Value<'_>) -> Option<bool> {
    v.map(|v| !(v == "0" || v.is_empty()))
}

/// Set: on when non-empty and not `0`; off for `""` and `0`.
pub fn on_if_nonzero(v: Value<'_>) -> Option<bool> {
    v.map(|v| !v.is_empty() && v != "0")
}

/// Set: on when the value is `0`.
pub fn on_if_zero(v: Value<'_>) -> Option<bool> {
    v.map(|v| v == "0")
}

/// Set: on when the value is `1`.
pub fn on_if_one(v: Value<'_>) -> Option<bool> {
    v.map(|v| v == "1")
}

/// Set: on when the value is `1` or `true` in any case.
pub fn on_if_one_or_true(v: Value<'_>) -> Option<bool> {
    v.map(|v| v == "1" || v.eq_ignore_ascii_case("true"))
}

/// Set: on, whatever the value (a presence check).
pub fn on_if_set(v: Value<'_>) -> Option<bool> {
    v.map(|_| true)
}

/// The value as it stands: a row holding text (`None` when unset).
pub fn text(v: Value<'_>) -> Option<Value<'_>> {
    Some(v)
}

/// The value parsed as `T`; unparseable is unset (the row's default).
pub fn parse<T: core::str::FromStr>(v: Value<'_>) -> Option<T> {
    v.and_then(|v| v.parse().ok())
}

/// The value trimmed and parsed as `T`; unparseable is unset.
pub fn parse_trim<T: core::str::FromStr>(v: Value<'_>) -> Option<T> {
    v.and_then(|v| v.trim().parse().ok())
}

/// The value parsed as `T` for a row holding `Option<T>`: set and
/// parseable is `Some(Some(x))`, unset or unparseable `None` (the row's
/// default, itself `None` unless the row says otherwise).
pub fn opt_parse<T: core::str::FromStr>(v: Value<'_>) -> Option<Option<T>> {
    Some(v.and_then(|v| v.parse().ok()))
}

/// Declares a knob table: one struct, its typed default and its `from_env`.
///
/// A row is
/// `$vis $field: $ty = $variable, $default, $rule;` – the environment
/// variable the row reads, the value an unset variable leaves, and the rule
/// that turns a set variable into a value (`None` keeps the default). The
/// same `from_env` runs without an operating system, where every lookup
/// answers unset: a knob's default is one value in every configuration.
#[macro_export]
macro_rules! knob_table {
    (
        $(#[$meta:meta])*
        $vis:vis struct $name:ident {
            $(
                $(#[doc = $doc:expr])*
                $fvis:vis $field:ident : $ty:ty = $var:literal , $default:expr , $rule:expr ;
            )*
        }
    ) => {
        $(#[$meta])*
        #[derive(Debug, Clone, Copy, PartialEq, Eq)]
        $vis struct $name {
            $( $(#[doc = $doc])* $fvis $field: $ty, )*
        }

        impl $name {
            /// Every knob as the process environment sets it: the typed
            /// default under each unset variable. Read once, by the front
            /// end that builds the user's configuration; a construction
            /// from a typed configuration reads nothing (ADR 0028).
            #[must_use]
            pub fn from_env() -> Self {
                Self {
                    $( $field: $rule($crate::env::get_str($var)).unwrap_or($default), )*
                }
            }
        }

        impl Default for $name {
            fn default() -> Self {
                Self { $( $field: $default, )* }
            }
        }
    };
}

#[cfg(all(test, feature = "std"))]
mod tests {
    use super::*;

    knob_table! {
        /// The tests' table: every rule once.
        pub(crate) struct TestKnobs {
            /// `NIXIE_TEST_UNSET_A`: on unless `0`.
            pub a: bool = "NIXIE_TEST_UNSET_A", true, on_unless_zero;
            /// `NIXIE_TEST_UNSET_B`: on if non-zero.
            pub b: bool = "NIXIE_TEST_UNSET_B", false, on_if_nonzero;
            /// `NIXIE_TEST_UNSET_C`: an integer with a floor of 1.
            pub c: u64 = "NIXIE_TEST_UNSET_C", 20, |v: Value<'_>| parse::<u64>(v).filter(|k| *k >= 1);
            /// `NIXIE_TEST_UNSET_D`: text.
            pub d: Value<'static> = "NIXIE_TEST_UNSET_D", None, text;
            /// `NIXIE_TEST_UNSET_E`: a float by bits.
            pub e: F64Knob = "NIXIE_TEST_UNSET_E", F64Knob(1.1), |v: Value<'_>| parse::<f64>(v).map(F64Knob);
        }
    }

    #[test]
    fn an_unset_variable_leaves_the_default_in_every_rule() {
        let k = TestKnobs::from_env();
        assert_eq!(k, TestKnobs::default());
        assert!(k.a && !k.b && k.c == 20 && k.d.is_none() && k.e == F64Knob(1.1));
    }

    #[test]
    fn the_rules_name_the_conventions() {
        assert_eq!(on_unless_zero(Some("0")), Some(false));
        assert_eq!(on_unless_zero(Some("")), Some(true));
        assert_eq!(on_unless_zero(None), None);
        assert_eq!(on_unless_zero_or_false(Some("False")), Some(false));
        assert_eq!(on_unless_zero_or_false(Some("")), Some(true));
        assert_eq!(on_unless_zero_or_empty(Some("")), Some(false));
        assert_eq!(on_unless_zero_or_empty(Some("1")), Some(true));
        assert_eq!(on_if_nonzero(Some("")), Some(false));
        assert_eq!(on_if_nonzero(Some("2")), Some(true));
        assert_eq!(on_if_one_or_true(Some("TRUE")), Some(true));
        assert_eq!(on_if_one_or_true(Some("yes")), Some(false));
        assert_eq!(on_if_set(Some("0")), Some(true));
        assert_eq!(parse_trim::<u64>(Some(" 7 ")), Some(7));
        assert_eq!(parse::<u64>(Some(" 7 ")), None);
        assert_eq!(parse::<u64>(Some("x")), None);
    }

    #[test]
    fn a_float_knob_is_equal_by_bits() {
        assert_eq!(F64Knob(0.0), F64Knob(0.0));
        assert_ne!(F64Knob(0.0), F64Knob(-0.0));
        let nan = f64::NAN;
        assert_eq!(F64Knob(nan), F64Knob(nan));
    }
}
