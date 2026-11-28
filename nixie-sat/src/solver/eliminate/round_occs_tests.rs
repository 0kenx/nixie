//! `round_occs_tests`: tests for `eliminate`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;

fn assert_views(occs: &RoundOccs, reference: &[Vec<ClauseId>], log: &[String]) {
    for (code, expected) in reference.iter().enumerate() {
        assert_eq!(occs.len(code), expected.len(), "code {code}: {log:?}");
        assert_eq!(occs.combined(code), *expected, "code {code}: {log:?}");
        assert_eq!(
            occs.iter(code).collect::<Vec<_>>(),
            *expected,
            "code {code}: {log:?}"
        );
    }
}

/// Reference differential: every RoundOccs operation must leave the
/// combined view identical to the plain `Vec<Vec<ClauseId>>` it
/// replaced, under the eliminator's operation mix (bulk connect with
/// exact counts, mid-round pushes, flush rewrites, swap_removes,
/// clears). On failure the op log pinpoints the first divergent op.
#[test]
fn round_occs_matches_vec_semantics() {
    let mut rng: u64 = 0x9E3779B97F4A7C15;
    let mut next = || {
        rng ^= rng << 13;
        rng ^= rng >> 7;
        rng ^= rng << 17;
        rng
    };
    for round in 0..40u64 {
        let n = 8 + (next() % 24) as usize;
        let counts: Vec<u32> = (0..n).map(|_| (next() % 6) as u32).collect();
        // Generate the connect stream, then apply it to both shapes.
        // Clause ids are unique per list in the eliminator (a clause
        // holds distinct literals, so it connects at most once per
        // literal); duplicates would make `position` ambiguous.
        let mut ids = Vec::new();
        for (code, &c) in counts.iter().enumerate() {
            for _ in 0..c {
                ids.push((code, ClauseId(next() as u32)));
            }
        }
        // Real construction interleaves literal lists in clause order;
        // adjacent span boundaries must stay fixed as other lists fill.
        for i in (1..ids.len()).rev() {
            let j = (next() % (i as u64 + 1)) as usize;
            ids.swap(i, j);
        }
        let stream = ids;
        let mut ref_occs: Vec<Vec<ClauseId>> = vec![Vec::new(); n];
        let mut occs = RoundOccs::new(n);
        occs.layout(&counts);
        let mut log: Vec<String> = Vec::new();
        let mut fresh = 1_000_000u32 + round as u32 * 10_000;
        assert_views(&occs, &ref_occs, &log);
        for &(code, cid) in &stream {
            ref_occs[code].push(cid);
            occs.connect(code, cid);
            log.push(format!("connect({code}, {cid:?})"));
            assert_views(&occs, &ref_occs, &log);
        }
        for _ in 0..300 {
            let code = (next() as usize) % n;
            match next() % 5 {
                0 => {
                    // Pushed ids are fresh clause ids (resolvents):
                    // globally unique, like `add_original` returns.
                    fresh += 1;
                    let cid = ClauseId(fresh);
                    ref_occs[code].push(cid);
                    occs.push(code, cid);
                    log.push(format!("push({code}, {cid:?})"));
                }
                1 => {
                    if !ref_occs[code].is_empty() {
                        let pos = (next() as usize) % ref_occs[code].len();
                        let cid = ref_occs[code][pos];
                        assert_eq!(
                            occs.position(code, cid),
                            Some(pos),
                            "position mismatch round {round} after ops: {log:?}"
                        );
                        ref_occs[code].swap_remove(pos);
                        occs.swap_remove(code, pos);
                        log.push(format!("swap_remove({code}, {pos})"));
                    }
                }
                2 => {
                    // Flush rewrite: keep a prefix, stably sorted.
                    let keep = (next() as usize) % (ref_occs[code].len() + 1);
                    let mut kept: Vec<ClauseId> = ref_occs[code][..keep].to_vec();
                    kept.sort_by_key(|&c| c.0);
                    ref_occs[code] = kept.clone();
                    occs.rewrite(code, &kept);
                    log.push(format!("rewrite({code}, keep={keep})"));
                }
                3 => {
                    ref_occs[code].clear();
                    occs.clear(code);
                    log.push(format!("clear({code})"));
                }
                _ => {}
            }
            assert_views(&occs, &ref_occs, &log);
        }
    }
}
