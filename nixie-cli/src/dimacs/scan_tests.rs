//! `scan_tests`: tests for `dimacs`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;

/// Test-side twin of `simd_scan_enabled`'s detection half: the
/// differential harness compares the SIMD path against the scalar
/// reference whenever the hardware can actually run it.
fn have_avx2() -> bool {
    #[cfg(target_arch = "x86_64")]
    {
        std::arch::is_x86_feature_detected!("avx2")
    }
    #[cfg(not(target_arch = "x86_64"))]
    {
        false
    }
}

/// Differential oracle: scalar reference vs SIMD kernels must agree
/// on the full result – including the exact error message.  On
/// hardware without AVX2 the SIMD leg degenerates to the scalar path
/// (the safety contract forbids executing the kernels undetected).
fn assert_paths_agree(raw: &[u8]) {
    let scalar = FlatCnf::scan_body(raw, false);
    let simd = FlatCnf::scan_body(raw, have_avx2());
    assert_eq!(
        scalar, simd,
        "scalar and SIMD scan disagree on input {raw:?}"
    );
}

#[test]
fn parse_lit_matches_str_parse() {
    // Deterministic boundary magnitudes (around i32::MAX, i32::MIN,
    // and the accumulator freeze point) plus arbitrary leading zeros.
    let magnitudes = [
        0u64,
        1,
        9,
        10,
        99,
        214748364,
        2147483646,
        2147483647,
        2147483648,
        2147483649,
        2147483650,
        3_000_000_000,
        4_294_967_295,
    ];
    let mut tokens: Vec<String> = Vec::new();
    for &m in &magnitudes {
        tokens.push(m.to_string());
        tokens.push(format!("+{m}"));
        tokens.push(format!("-{m}"));
        // Leading zeros must not change acceptance (str::parse skips
        // them; the accumulator must stay exact through them).
        tokens.push(format!("0{m}"));
        tokens.push(format!("-000{m}"));
        tokens.push(format!("00000000000000000000{m}"));
    }
    tokens.push("00000000000000000000000000000".to_string()); // all zeros
    tokens.push("99999999999999999999999999999".to_string()); // wide, nonzero
    tokens.push("-99999999999999999999999999999".to_string());
    for tok in &tokens {
        let bytes = tok.as_bytes();
        let start = 0;
        let ds = matches!(bytes[0], b'+' | b'-') as usize;
        let got = parse_lit(bytes, start, ds, bytes.len());
        let want = tok.parse::<i32>().ok();
        assert_eq!(
            got, want,
            "parse_lit({tok:?}) = {got:?} but str::parse = {want:?}"
        );
    }
}

#[test]
fn scan_paths_agree_deterministic() {
    // Well-formed basics.
    assert_paths_agree(b"p cnf 2 2\n1 2 0\n-1 -2 0\n");
    assert_paths_agree(b"c comment\np cnf 1 1\n1 0\n");
    assert_paths_agree(b"p cnf 1 1\n0\n"); // empty clause
    assert_paths_agree(b"p cnf 3 1\n1 -2\n3 0\n"); // clause across lines
    assert_paths_agree(b"p cnf 3 2\n1 2 0 3 0\n"); // two clauses one line
    assert_paths_agree(b"p cnf 2 2\n+1 -0 0\n007 0\n"); // signs, -0, leading zeros
    // Every whitespace member (and the excluded \x0B) as separator.
    assert_paths_agree(b"p cnf 2 2\x201\x09-2\x0c0\x0a\x0d1 0\n");
    // Malformed: the error paths must stay reachable and identical.
    assert_paths_agree(b"1 -2 0\n"); // clause before problem line
    assert_paths_agree(b"p cnf 2 1\n1 3 0\n"); // var beyond declared count
    assert_paths_agree(b"p cnf 2 1\n1 2\n"); // unterminated
    assert_paths_agree(b"p cnf 2 2\n1 2 0\n"); // clause count mismatch
    assert_paths_agree(b"p cnf 2 1\nx 0\n"); // non-digit token
    assert_paths_agree(b"p cnf 2 1\n- 0\n"); // lone sign
    assert_paths_agree(b"p cnf 2 1\n--5 0\n");
    assert_paths_agree(b"p cnf 2 1\n999999999999 0\n"); // i32 overflow
    assert_paths_agree(b"p cnf 2 1\n-999999999999 0\n");
    assert_paths_agree(b"p cnf 2 1\n2147483648 0\n"); // i32::MAX + 1
    assert_paths_agree(b"p cnf 2 1\n-2147483648 0\n"); // i32::MIN, valid
    assert_paths_agree(b"p cnf 2 1\n2147483649 0\n");
    assert_paths_agree(b"p cnf\n"); // truncated problem line
    assert_paths_agree(b"p cnf x y\n1 0\n");
    assert_paths_agree(b""); // empty file
    assert_paths_agree(b"p cnf 2 1\n"); // declared but absent clause
    assert_paths_agree(b"p cnf 2 1\n1 2 c3 0\n"); // 'c' swallows rest of line
    assert_paths_agree(b"p cnf 2 1\n1 p 2 0\n"); // 'p' line skipped silently
    assert_paths_agree(b"p cnf 2 1\n1 2 0 c\xa0\n"); // invalid UTF-8 comment
    assert_paths_agree(b"p cnf 2 1\n1 2 0\nc"); // comment, no newline at EOF
    assert_paths_agree(b"p cnf 2 1\n1 2 0"); // no newline after last clause
    assert_paths_agree(b"p cnf 2 1\n1 2 0 \t \r \x0c \n"); // ws tail at EOF
}

#[test]
fn scan_paths_agree_at_block_boundaries() {
    // The AVX2 kernels decide in 32-byte blocks; every token/whitespace
    // arrangement around a block edge must agree with the scalar walk.
    for pad in 0..96usize {
        // Token starting exactly at each offset near the edges.
        let body = format!(
            "p cnf 9 2\n{}1 -2 0\n{}34 0\n",
            " ".repeat(pad),
            " ".repeat(pad)
        );
        assert_paths_agree(body.as_bytes());
    }
    // Whitespace runs crossing block edges (length 30..=66).
    for ws_len in 28..=68usize {
        for ws in [" ", "\t", "\n", "\r\n", " \t\x0c "] {
            let sep = ws.repeat(ws_len / ws.len() + 1);
            let body = format!("p cnf 9 1\n1{sep}2{sep}3{sep}0\n");
            assert_paths_agree(body.as_bytes());
        }
    }
    // Digit runs crossing block edges: leading zeros make long runs.
    for zeros in [28usize, 29, 30, 31, 32, 33, 34, 63, 64, 65, 100] {
        let body = format!("p cnf 9 1\n{}5 0\n", "0".repeat(zeros));
        assert_paths_agree(body.as_bytes());
    }
    // Exact multiples of 32 for the whole buffer (tail-path coverage).
    for total in [0usize, 1, 31, 32, 33, 63, 64, 65, 95, 96, 97, 128, 160] {
        let mut body = String::from("p cnf 9 1\n1 0\n");
        while body.len() < total {
            body.push(' ');
        }
        body.truncate(total);
        assert_paths_agree(body.as_bytes());
    }
    // Digit run ending exactly at EOF (no terminator after it).
    for tail in [
        "5".to_string(),
        "55".to_string(),
        "0".repeat(31) + "5",
        "0".repeat(32) + "5",
    ] {
        let body = format!("p cnf 9 1\n1 0\n{tail}");
        assert_paths_agree(body.as_bytes());
    }
    // All-digit final block (the all-32-digits advance branch).
    let all_digits = "1".repeat(96);
    let body = format!("p cnf 9 1\n{all_digits}");
    assert_paths_agree(body.as_bytes());
    // All-whitespace tail blocks (the all-32-ws advance branch).
    assert_paths_agree(b"p cnf 9 1\n1 0\n                              \n");
}

#[test]
fn scan_paths_agree_randomized() {
    // Deterministic xorshift64* – no external RNG so the corpus is
    // reproducible from the seed alone.
    let mut state: u64 = 0x9E3779B97F4A7C15;
    let mut next = move || {
        state ^= state << 13;
        state ^= state >> 7;
        state ^= state << 17;
        state
    };
    let gen_case = |next: &mut dyn FnMut() -> u64| -> Vec<u8> {
        let mode = next() % 4;
        let mut out: Vec<u8> = Vec::new();
        match mode {
            0 => {
                // Structured CNF: header, random small clauses.
                out.extend_from_slice(b"p cnf 64 200\n");
                for _ in 0..200 {
                    let len = next() % 5;
                    for _ in 0..=len {
                        let v = (next() % 64) as i64 + 1;
                        let lit = if next().is_multiple_of(2) { v } else { -v };
                        out.extend_from_slice(lit.to_string().as_bytes());
                        out.push(b' ');
                    }
                    out.extend_from_slice(b"0\n");
                }
            }
            1 => {
                // Header plus random byte soup (malformed-heavy).
                out.extend_from_slice(b"p cnf 999 5\n");
                for _ in 0..(next() % 4096) {
                    out.push((next() % 256) as u8);
                }
            }
            2 => {
                // Random tokens from a hostile alphabet.
                let alphabet: Vec<u8> = b"0123456789-+ cpcnf\t\n\r\x0c[]%$@\xC3\xA0".to_vec();
                out.extend_from_slice(b"p cnf 50 1\n");
                for _ in 0..(next() % 512) {
                    out.push(alphabet[(next() % alphabet.len() as u64) as usize]);
                }
            }
            _ => {
                // No header at all (exercises the early-error paths).
                for _ in 0..(next() % 256) {
                    out.push(b"0123456789 -+c\n"[(next() % 14) as usize]);
                }
            }
        }
        out
    };
    for iter in 0..3000 {
        let case = gen_case(&mut next);
        let scalar = FlatCnf::scan_body(&case, false);
        let simd = FlatCnf::scan_body(&case, have_avx2());
        assert_eq!(scalar, simd, "iteration {iter} diverged on {case:?}");
    }
}
