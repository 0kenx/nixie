//! `tests`: tests for `witness_names`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;

/// The per-witness scan this module replaced, kept as the oracle: every
/// name minted here must be the name it minted.
fn scanned(ctx: &Context, sort: SortId, index: usize) -> String {
    let rendered = ctx.format_sort_name(sort);
    let name = rendered
        .strip_prefix('|')
        .and_then(|name| name.strip_suffix('|'))
        .unwrap_or(&rendered);
    let prefix = format!("{WITNESS_PLACEHOLDER}{name}_");
    let mut occupied: Vec<u128> = ctx
        .declared_consts
        .iter()
        .map(|decl| decl.name.as_str())
        .chain(ctx.declared_funs.iter().map(|decl| decl.name.as_str()))
        .filter_map(|symbol| {
            let suffix = symbol.strip_prefix(&prefix)?;
            let number = suffix.parse::<u128>().ok()?;
            (number.to_string() == suffix).then_some(number)
        })
        .collect();
    occupied.sort_unstable();
    occupied.dedup();
    let mut candidate = index as u128;
    for reserved in occupied {
        if reserved > candidate {
            break;
        }
        candidate += 1;
    }
    nixie_core::smtlib::format_symbol(&format!("{prefix}{candidate}"))
}

/// Six sorts whose declared names between them spell canonical, non-canonical,
/// overflowing, quoted and underscore-bearing reservations.
fn context() -> (Context, [SortId; 6]) {
    let mut ctx = Context::new();
    ctx.execute_script(
        "(declare-sort U 0)
             (declare-sort U_ 0)
             (declare-sort A 0)
             (declare-sort A_1 0)
             (declare-sort |W X| 0)
             (declare-sort V 0)
             (declare-const plain U)
             (declare-const @uc_U_0 U)
             (declare-const @uc_U_00 U)
             (declare-const @uc_U_3 U)
             (declare-const @uc_U_5 U)
             (declare-const @uc_U__7 U)
             (declare-const @uc_U_+9 U)
             (declare-const @uc_U_340282366920938463463374607431768211456 U)
             (declare-fun @uc_U_2 () U)
             (declare-fun f (U) U)
             (declare-const under U_)
             (declare-const @uc_A_1 A)
             (declare-const @uc_A_1_2 A_1)
             (declare-const |@uc_W X_4| |W X|)
             (declare-const |@uc_W X_00| |W X|)
             (declare-const @uc_U A)
             (declare-const @uc_ A)
             (declare-const @uc_V_00 V)
             (declare-const plain_v V)",
    )
    .expect("declarations");
    let sort_of = |name: &str| {
        ctx.declared_consts
            .iter()
            .find(|decl| decl.name == name)
            .expect(name)
            .sort
    };
    let sorts = [
        sort_of("plain"),
        sort_of("under"),
        sort_of("@uc_A_1"),
        sort_of("@uc_A_1_2"),
        sort_of("@uc_W X_4"),
        sort_of("plain_v"),
    ];
    (ctx, sorts)
}

/// Every name of a declaration-order pass, of a pass that rewinds, and of
/// one that skips ahead is the scanned name – on sorts whose declared
/// names include canonical, non-canonical, overflowing, quoted and
/// underscore-bearing spellings.
#[test]
fn minted_names_are_the_scanned_names() {
    let (ctx, sorts) = context();
    let mut names = WitnessNames::default();
    for &sort in &sorts {
        let sequence = (0..12)
            .chain([3, 0, 9, 1, 12, 13, 4, 20, 19, 21, 2, 22])
            .chain(0..40);
        for index in sequence {
            assert_eq!(
                names.nth(&ctx, sort, index),
                scanned(&ctx, sort, index),
                "sort {:?}, index {index}",
                ctx.format_sort_name(sort)
            );
        }
    }
}

/// The collisions the scan was written for: a declared `@uc_U_0` moves
/// the first witness to `@uc_U_1`; `@uc_U_00`, `@uc_U_+9` and an
/// overflowing suffix are user symbols and move nothing; a function name
/// reserves like a constant's; and a name reserves for the sort its last
/// underscore leaves (`@uc_U__7` for `U_`, `@uc_A_1_2` for `A_1`).
#[test]
fn reserved_spellings_are_stepped_over_and_user_symbols_are_not() {
    let (ctx, [uninterpreted, under, a, a_1, quoted, lookalike]) = context();
    let mut names = WitnessNames::default();
    let nth = |names: &mut WitnessNames, sort, index| names.nth(&ctx, sort, index).to_string();
    // 0, 2 (the function), 3 and 5 are taken.
    assert_eq!(nth(&mut names, uninterpreted, 0), "@uc_U_1");
    assert_eq!(nth(&mut names, uninterpreted, 1), "@uc_U_4");
    assert_eq!(nth(&mut names, uninterpreted, 2), "@uc_U_6");
    assert_eq!(nth(&mut names, uninterpreted, 3), "@uc_U_7");
    assert_eq!(nth(&mut names, under, 0), "@uc_U__0");
    assert_eq!(nth(&mut names, under, 7), "@uc_U__8");
    assert_eq!(nth(&mut names, a, 0), "@uc_A_0");
    assert_eq!(nth(&mut names, a, 1), "@uc_A_2");
    assert_eq!(nth(&mut names, a_1, 0), "@uc_A_1_0");
    assert_eq!(nth(&mut names, a_1, 2), "@uc_A_1_3");
    assert_eq!(nth(&mut names, quoted, 0), "|@uc_W X_0|");
    assert_eq!(nth(&mut names, quoted, 4), "|@uc_W X_5|");
    // `@uc_V_00` alone reserves nothing: `00` is not the spelling of zero.
    assert_eq!(nth(&mut names, lookalike, 0), "@uc_V_0");
    assert_eq!(nth(&mut names, lookalike, 1), "@uc_V_1");
    // A name the cursor has already passed is answered the same way on the way back.
    assert_eq!(nth(&mut names, uninterpreted, 0), "@uc_U_1");
    assert_eq!(nth(&mut names, uninterpreted, 2), "@uc_U_6");
}

/// The declarations are walked once per rendering, however many witnesses
/// and sorts follow.
#[test]
fn the_declarations_are_walked_once() {
    let (ctx, sorts) = context();
    let mut names = WitnessNames::default();
    for _ in 0..4 {
        for &sort in &sorts {
            for index in 0..16 {
                let _ = names.nth(&ctx, sort, index);
            }
        }
    }
    assert_eq!(names.scans, 1);
    // …and not at all for a rendering that names no witness.
    assert_eq!(WitnessNames::default().scans, 0);
}
