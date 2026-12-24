# Cross-seed summary for the paired instruction probes (`smt_probe_ab.sh`,
# `paired_instructions.sh`): what an instruction ratio looks like as a
# distribution over trajectories, not as the point the default seed gives
# (spec/system/measurement.md §4.1, §4.2).
#
# stdin, one line per (cell, pass):
#   cell <TAB> pass label <TAB> base instructions <TAB> cand instructions <TAB> flag
# flag: ok, shift (the arms' counters differ: two different searches are being
# priced), mismatch (the arms' verdicts differ). A pair is valid when both
# instruction counts are positive; a cell a pass leaves without a verdict
# inside the cap has none, and is listed, not dropped.
#
# Prints the geomean per pass; its min, median and max across passes; and per
# cell the geomean, the extreme passes and the spread between them, widest
# first. A cell whose ratio depends on the pass is where a cost is
# path-dependent; a cell with no valid pair under some pass is where the cap,
# not the change, decided.  And if every cell gives the same ratio on every
# pass, the report says so and names the arm that did not move, from what the
# probes know and the table does not: -v same=1 (one binary in both arms: the
# floor), -v base_moved=0|1 and -v cand_moved=0|1 (whether an arm's counters
# changed under any seed).  Fed ratios alone, it says what to check.
BEGIN { FS = "\t" }
function short(c,    p, n) {
    n = split(c, p, "/")
    sub(/\.(smt2|cnf)$/, "", p[n])
    return n > 1 ? p[n - 1] "/" p[n] : p[n]
}
{
    cell = $1; pass = $2
    if (!(pass in seen)) { seen[pass] = 1; passorder[++npasses] = pass }
    if (!(cell in cellseen)) { cellseen[cell] = 1; cellorder[++ncells] = cell }
    valid = ($3 > 0 && $4 > 0)
    flag = $5
    if (flag == "shift") { shifted[pass]++; shiftedcell[cell]++ }
    if (flag == "mismatch") { mismatch[pass]++; mismatchcell[cell]++ }
    if (!valid) { nopair[pass]++; nopass[cell] = nopass[cell] " " pass }
    if (valid && flag != "mismatch") {
        r = $4 / $3
        lr[pass] += log(r); np[pass]++
        cl[cell] += log(r); cn[cell]++
        if (!(cell in cmin) || r < cmin[cell]) { cmin[cell] = r; cminpass[cell] = pass }
        if (!(cell in cmax) || r > cmax[cell]) { cmax[cell] = r; cmaxpass[cell] = pass }
        # the ratio to four decimals, and whether every pass gave the same one
        if (!(cell in r4)) r4[cell] = sprintf("%.4f", r)
        else if (sprintf("%.4f", r) != r4[cell]) moved[cell] = 1
        lrall += log(r); nall++
    }
}
END {
    printf "\n=== across %d passes: per pass, then per cell ===\n", npasses
    printf "%-10s %9s %6s %8s %8s %9s\n", "pass", "geomean", "pairs", "shifted", "no-pair", "mismatch"
    k = 0; lg = 0; mn = 0; mx = 0
    for (i = 1; i <= npasses; i++) {
        p = passorder[i]
        g = np[p] > 0 ? exp(lr[p] / np[p]) : 0
        printf "%-10s %9.4f %6d %8d %8d %9d\n", p, g, np[p] + 0, shifted[p] + 0, nopair[p] + 0, mismatch[p] + 0
        if (np[p] == 0) continue
        gs[++k] = g; lg += log(g)
        if (mn == 0 || g < mn) { mn = g; minpass = p }
        if (g > mx) { mx = g; maxpass = p }
    }
    if (k == 0) { print "no valid pair in any pass"; exit }
    # the median of the per-pass geomeans: an insertion sort of k values
    for (i = 2; i <= k; i++) {
        v = gs[i]; j = i - 1
        while (j >= 1 && gs[j] > v) { gs[j + 1] = gs[j]; j-- }
        gs[j + 1] = v
    }
    med = k % 2 ? gs[(k + 1) / 2] : sqrt(gs[k / 2] * gs[k / 2 + 1])
    printf "per-pass geomean: min %.4f (%s)  median %.4f  max %.4f (%s)\n", mn, minpass, med, mx, maxpass
    printf "geometric mean over passes %.4f;  over every pair %.4f (%d pairs)\n", exp(lg / k), exp(lrall / nall), nall

    # per cell, widest spread first
    printf "\n%-44s %4s %9s  %-18s %-18s %8s %8s %9s\n", "cell", "n", "geomean", "min (pass)", "max (pass)", "spread", "shifted", "mismatch"
    m = 0
    for (i = 1; i <= ncells; i++) {
        c = cellorder[i]
        if (cn[c] > 0 || mismatchcell[c] > 0) { key[++m] = cn[c] > 0 ? cmax[c] / cmin[c] : 0; idx[m] = c }
    }
    for (i = 2; i <= m; i++) {
        v = key[i]; c = idx[i]; j = i - 1
        while (j >= 1 && key[j] < v) { key[j + 1] = key[j]; idx[j + 1] = idx[j]; j-- }
        key[j + 1] = v; idx[j + 1] = c
    }
    wide = ""
    for (i = 1; i <= m; i++) {
        c = idx[i]
        if (cn[c] == 0) {   # a cell every pass mismatched on: no pair to price
            printf "%-44s %4d %9s  %18s %18s %8s %8d %9d\n", short(c), 0, "n/a", "-", "-", "n/a", shiftedcell[c] + 0, mismatchcell[c]
            continue
        }
        printf "%-44s %4d %9.4f  %8.4f (%-8s) %8.4f (%-8s) %8.3f %8d %9d\n", short(c), cn[c], exp(cl[c] / cn[c]), \
            cmin[c], cminpass[c], cmax[c], cmaxpass[c], key[i], shiftedcell[c] + 0, mismatchcell[c] + 0
        if (key[i] > 1.05) wide = wide sprintf(" %s(%.3f-%.3f)", short(c), cmin[c], cmax[c])
    }
    sub(/^ /, "", wide)
    printf "\ncells whose highest and lowest ratio differ by more than 5%%: %s\n", wide == "" ? "none" : wide
    lost = ""
    for (i = 1; i <= ncells; i++) {
        c = cellorder[i]
        if (c in nopass) lost = lost "\n  " short(c) ":" nopass[c]
    }
    printf "cells with no valid pair under some pass: %s\n", lost == "" ? "none" : lost
    # An arm whose counters did not move under any seed does not read the row
    # here, and every seeded pass is a fixed point against a draw (measurement.md
    # §4.1); the probes know it from the counters and say so with -v (compared
    # as strings: an unset variable is both "" and 0).  Fed ratios alone, only
    # the symptom is visible: every pass the same ratio.
    still = 0
    for (i = 1; i <= m; i++) if (!(idx[i] in moved)) still++
    if (npasses > 1 && m > 0 && same != "1") {
        if (base_moved == "0" && cand_moved == "0") {
            printf "NEITHER ARM'S COUNTERS MOVED UNDER ANY SEED: neither reads the row here.\n"
            printf "(A binary that predates the seed row, before 2026-12-23, ignores NIXIE_SAT_SEED.)\n"
            printf "This is one pass measured %d times, not a distribution.\n", npasses
        } else if (base_moved == "0") {
            printf "THE BASELINE'S COUNTERS DID NOT MOVE UNDER ANY SEED: it does not read the row, or no cell here draws from it.\n"
            printf "Every seeded pass compares a moving candidate with one fixed point (measurement.md §4.1).\n"
            printf "Pair against a binary that has the seed row.\n"
        } else if (cand_moved == "0") {
            printf "THE CANDIDATE'S COUNTERS DID NOT MOVE UNDER ANY SEED: it does not read the row, or no cell here draws from it.\n"
            printf "Every seeded pass compares a fixed candidate with a moving baseline (measurement.md §4.1).\n"
        } else if (still == m) {
            if (base_moved == "1" && cand_moved == "1") {
                printf "Both arms moved with the seed, and the ratio is the same to four decimals on every pass:\n"
                printf "a cost that does not depend on the trajectory.\n"
            } else {
                printf "EVERY PASS GIVES THE SAME RATIO on all %d cells.\n", m
                printf "If neither arm's counters moved under the seeds, a binary predates the seed row and ignores it:\n"
                printf "one pass measured %d times.\n", npasses
            }
        }
    }
}
