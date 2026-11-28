//! `tests`: tests for `logic_contract`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;

/// Grammar decode of the SMT-LIB catalog completion: quantifier presence,
/// theory composition, and the mixed-Int+Real convention (`integer:
/// false` – provenance unenforced, the flag routes the linear fallback)
/// must match the cvc5 decoder semantics (`src/theory/logic_info.cpp`).
#[test]
fn smt_lib_catalog_decodes_grammar_semantics() {
    let spec = |n: &str| lookup(n).ok().flatten().unwrap_or_else(|| panic!("{n}"));
    // UFNIA: UF + nonlinear integer arith + quantifiers (the probe case).
    let ufnia = spec("UFNIA");
    assert!(ufnia.uf && ufnia.arith && ufnia.nonlinear && ufnia.integer && ufnia.quantifiers);
    // UFIDL: difference-logic shape, quantified.
    let ufidl = spec("UFIDL");
    assert!(ufidl.uf && ufidl.arith && ufidl.diff && ufidl.quantifiers);
    // Mixed shapes follow the shipped convention (AUFLIRA et al.).
    let ufnira = spec("UFNIRA");
    assert!(ufnira.uf && ufnira.arith && ufnira.nonlinear && !ufnira.integer && ufnira.quantifiers);
    let qf_lira = spec("QF_LIRA");
    assert!(qf_lira.arith && !qf_lira.integer && !qf_lira.quantifiers);
    // Strings + nonlinear integer arithmetic, quantifier-free.
    let qf_snia = spec("QF_SNIA");
    assert!(
        qf_snia.strings
            && qf_snia.arith
            && qf_snia.nonlinear
            && qf_snia.integer
            && !qf_snia.quantifiers
    );
    // Composition stack: UF + BV + DT + NIRA + quantifiers.
    let ufbvdtnira = spec("UFBVDTNIRA");
    assert!(
        ufbvdtnira.uf
            && ufbvdtnira.bv
            && ufbvdtnira.datatypes
            && ufbvdtnira.nonlinear
            && ufbvdtnira.quantifiers
    );
    // FP-with-arith and quantified arrays/BV shapes.
    assert!(spec("FPLRA").fp && spec("FPLRA").arith && spec("FPLRA").quantifiers);
    assert!(spec("ABV").arrays && spec("ABV").bv && spec("ABV").quantifiers);
}

#[test]
fn registry_decodes_not_substring_matches() {
    // The motivating failure mode: an invented name containing NIA.
    assert!(lookup("QF_LINIA").is_err());
    assert!(lookup("MYNIA_SOLVER").is_err());
    // Real entries decode from the table.
    assert!(lookup("QF_NIA").is_ok());
    assert!(lookup("QF_ANIA").is_ok());
    // ANIA has arrays; NIA does not – semantics from the table.
    let (ania, nia) = (
        lookup("QF_ANIA").ok().flatten(),
        lookup("QF_NIA").ok().flatten(),
    );
    assert!(ania.is_some_and(|s| s.arrays));
    assert!(nia.is_some_and(|s| !s.arrays));
}

#[test]
fn qf_ufff_composes_uf_and_ff() {
    let spec = lookup("QF_UFFF").ok().flatten().copied().unwrap();
    assert!(spec.uf && spec.ff);
    // A pure FF goal fits QF_UFFF (UF is permitted, not required).
    let pure_ff = Capabilities {
        ff: true,
        ..Capabilities::default()
    };
    assert!(validate(&spec, &pure_ff).is_none());
    // An FF-result application flags BOTH capabilities (it is a
    // declared function): under plain QF_FF that is a violation –
    // the FF letter does not include UF.
    let with_uf = Capabilities {
        uf: true,
        ff: true,
        ..Capabilities::default()
    };
    let qf_ff = lookup("QF_FF").ok().flatten().copied().unwrap();
    assert!(validate(&qf_ff, &with_uf).is_some());
    assert!(validate(&spec, &with_uf).is_none());
}

#[test]
fn qf_lia_forbids_nonlinear_and_quantifiers() {
    let spec = lookup("QF_LIA").ok().flatten().copied().unwrap();
    let mut caps = Capabilities {
        arith: true,
        integer_terms: true,
        ..Capabilities::default()
    };
    assert!(validate(&spec, &caps).is_none());
    caps.nonlinear = true;
    assert!(validate(&spec, &caps).is_some());
    caps.nonlinear = false;
    caps.quantifiers = true;
    assert!(validate(&spec, &caps).is_some());
}

#[test]
fn all_and_missing_are_permissive() {
    assert_eq!(lookup("ALL"), Ok(None));
    assert!(lookup("QF_UF").ok().flatten().is_some_and(|s| !s.arith));
}
