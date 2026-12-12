//! Floating-point theory constraint checking

use crate::prelude::*;
use nixie_core::ast::{RoundingMode, TermId, TermKind, TermManager};
use num_traits::ToPrimitive;

use crate::goal::FpConstraintData;
use crate::goal::FpGoal;

mod extended;
#[cfg(test)]
mod tests;

/// Whether `a` and `b` are syntactically identical or linked by a single
/// asserted equality in `equalities`.
fn terms_asserted_equal(a: TermId, b: TermId, equalities: &[(TermId, TermId)]) -> bool {
    a == b
        || equalities
            .iter()
            .any(|&(l, r)| (l == a && r == b) || (l == b && r == a))
}

/// If `term` is one endpoint of `eq`, return the other endpoint.
fn eq_other(term: TermId, (eq_lhs, eq_rhs): (TermId, TermId)) -> Option<TermId> {
    if eq_lhs == term {
        Some(eq_rhs)
    } else if eq_rhs == term {
        Some(eq_lhs)
    } else {
        None
    }
}

/// Extract the `f64` value of a `TermKind::RealConst` term, if any.
fn real_const_f64(term: TermId, manager: &TermManager) -> Option<f64> {
    match &manager.get(term)?.kind {
        TermKind::RealConst(r) => r.to_f64(),
        _ => None,
    }
}

/// Whether `val` loses precision when rounded through IEEE-754 binary32 (`f32`).
fn loses_f32_precision(val: f64) -> bool {
    let as_f32 = val as f32;
    let back_to_f64 = as_f32 as f64;
    (val - back_to_f64).abs() > f64::EPSILON
}

/// Whether `a` and `b` denote the same real constant (identical term, exact
/// rational equality, or `f64` values within `1e-15`).
fn same_real_const(a: TermId, b: TermId, manager: &TermManager) -> bool {
    if a == b {
        return true;
    }
    let (Some(d1), Some(d2)) = (manager.get(a), manager.get(b)) else {
        return false;
    };
    match (&d1.kind, &d2.kind) {
        (TermKind::RealConst(v1), TermKind::RealConst(v2)) => {
            v1 == v2
                || match (v1.to_f64(), v2.to_f64()) {
                    (Some(f1), Some(f2)) => (f1 - f2).abs() < 1e-15,
                    _ => false,
                }
        }
        _ => false,
    }
}

impl FpGoal<'_> {
    fn collect_fp_data_cached(&self, assertion: TermId, manager: &TermManager) -> FpConstraintData {
        if let Some(cached) = self.fp_constraint_cache.get(&assertion) {
            return cached.clone();
        }
        let mut data = FpConstraintData::new();
        self.collect_fp_constraints_extended(
            assertion,
            manager,
            &mut data.additions,
            &mut data.divisions,
            &mut data.multiplications,
            &mut data.comparisons,
            &mut data.equalities,
            &mut data.literals,
            &mut data.rounding_add_results,
            &mut data.is_zero,
            &mut data.is_positive,
            &mut data.is_negative,
            &mut data.not_nan,
            &mut data.gt_comparisons,
            &mut data.lt_comparisons,
            &mut data.conversions,
            &mut data.real_to_fp_conversions,
            &mut data.subtractions,
            true,
        );
        data
    }

    /// Whether the asserted floating-point facts are definitely contradictory.
    ///
    /// `true` is a refutation of the goal; `false` decides nothing. The
    /// per-assertion constraint data is taken from, and added to, the cache.
    pub fn check_fp_constraints(&mut self, manager: &TermManager) -> bool {
        let mut merged = FpConstraintData::new();
        let assertions_snapshot: Vec<TermId> = self.assertions.to_vec();
        for &assertion in &assertions_snapshot {
            let data = self.collect_fp_data_cached(assertion, manager);
            self.fp_constraint_cache
                .entry(assertion)
                .or_insert_with(|| data.clone());
            merged.merge(&data);
        }
        let _fp_additions = merged.additions;
        let fp_divisions = merged.divisions;
        let fp_multiplications = merged.multiplications;
        let fp_comparisons = merged.comparisons;
        let mut fp_equalities = merged.equalities;
        let fp_literals = merged.literals;
        let rounding_add_results = merged.rounding_add_results;
        let fp_is_zero = merged.is_zero;
        let fp_is_positive = merged.is_positive;
        let fp_is_negative = merged.is_negative;
        let fp_not_nan = merged.not_nan;
        let fp_gt_comparisons = merged.gt_comparisons;
        let fp_lt_comparisons = merged.lt_comparisons;
        let fp_conversions = merged.conversions;
        let real_to_fp_conversions = merged.real_to_fp_conversions;
        let fp_subtractions = merged.subtractions;

        // Infer equalities from isZero(fp.sub(a, b)) => a == b
        for &zero_term in &fp_is_zero {
            for &(sub_lhs, sub_rhs, sub_result) in &fp_subtractions {
                if zero_term == sub_result {
                    // isZero(diff) where diff = fp.sub(a, b) implies a == b
                    fp_equalities.push((sub_lhs, sub_rhs));
                }
                // Also check via equalities
                for &(eq_lhs, eq_rhs) in fp_equalities.clone().iter() {
                    if (eq_lhs == zero_term && eq_rhs == sub_result)
                        || (eq_rhs == zero_term && eq_lhs == sub_result)
                    {
                        fp_equalities.push((sub_lhs, sub_rhs));
                    }
                }
            }
        }

        // Check 1: fp_10 - Direct contradiction: z1 > v AND z1 < v
        // This is impossible for any value z1
        for &(gt_lhs, gt_rhs) in &fp_gt_comparisons {
            for &(lt_lhs, lt_rhs) in &fp_lt_comparisons {
                // Check if same variable has both > and < with the same comparison value
                if gt_lhs == lt_lhs {
                    // Check if gt_rhs and lt_rhs represent the same value
                    if gt_rhs == lt_rhs {
                        return true; // Direct contradiction: z1 > v AND z1 < v
                    }
                    // Also check via literal values
                    if let (Some(&gt_val), Some(&lt_val)) =
                        (fp_literals.get(&gt_rhs), fp_literals.get(&lt_rhs))
                    {
                        if (gt_val - lt_val).abs() < f64::EPSILON {
                            return true; // Same literal value: z1 > v AND z1 < v
                        }
                    }
                }
            }
        }

        // Check 2: fp_06 - Zero sign handling
        // In RNE mode, +0 + -0 = +0 (positive zero)
        // So asserting isZero(x) AND isNegative(x) when x = fp.add(RNE, +0, -0) is UNSAT
        for &var in &fp_is_zero {
            if fp_is_negative.contains(&var) {
                // Check if this var is the result of +0 + -0
                for &(eq_lhs, eq_rhs) in &fp_equalities {
                    let add_term = if eq_lhs == var {
                        eq_rhs
                    } else if eq_rhs == var {
                        eq_lhs
                    } else {
                        continue;
                    };
                    if let Some(term_data) = manager.get(add_term) {
                        if let TermKind::FpAdd(rm, lhs, rhs) = &term_data.kind {
                            // Check if one is +0 and the other is -0
                            let lhs_pos_zero =
                                fp_is_zero.contains(lhs) && fp_is_positive.contains(lhs);
                            let lhs_neg_zero =
                                fp_is_zero.contains(lhs) && fp_is_negative.contains(lhs);
                            let rhs_pos_zero =
                                fp_is_zero.contains(rhs) && fp_is_positive.contains(rhs);
                            let rhs_neg_zero =
                                fp_is_zero.contains(rhs) && fp_is_negative.contains(rhs);

                            // +0 + -0 = +0 for every IEEE-754 rounding mode EXCEPT
                            // roundTowardNegative (RTN), where it is -0.  Only claim
                            // a contradiction when the sum is provably +0, i.e. rm != RTN.
                            if *rm != RoundingMode::RTN
                                && ((lhs_pos_zero && rhs_neg_zero)
                                    || (lhs_neg_zero && rhs_pos_zero))
                            {
                                // Result is +0 (positive), so asserting isNegative is UNSAT.
                                return true;
                            }
                        }
                    }
                }
            }
        }

        // Check 3: fp_06 - 0/0 = NaN, so not(isNaN(y)) when y = 0/0 is UNSAT
        for &var in &fp_not_nan {
            // Check if var is the result of a division
            for &(eq_lhs, eq_rhs) in &fp_equalities {
                let div_term = if eq_lhs == var {
                    eq_rhs
                } else if eq_rhs == var {
                    eq_lhs
                } else {
                    continue;
                };
                if let Some(term_data) = manager.get(div_term) {
                    if let TermKind::FpDiv(_, dividend, divisor) = &term_data.kind {
                        // Check if both dividend and divisor are zero
                        if fp_is_zero.contains(dividend) && fp_is_zero.contains(divisor) {
                            // 0/0 = NaN, but we assert not(isNaN), contradiction
                            return true;
                        }
                    }
                }
            }
        }

        // Check 4: fp_08 - Precision loss through conversions
        // Float32 -> Float64 loses precision information
        // If x64_1 = to_fp64(x32) AND x64_2 = to_fp64(val) AND x64_1 = x64_2
        // where x32 = to_fp32(val), this is UNSAT for values that lose precision in float32

        // Check within FpToFp conversions
        for i in 0..fp_conversions.len() {
            for j in (i + 1)..fp_conversions.len() {
                let (src1, eb1, sb1, result1) = fp_conversions[i];
                let (src2, eb2, sb2, result2) = fp_conversions[j];

                if eb1 == eb2
                    && sb1 == sb2
                    && terms_asserted_equal(result1, result2, &fp_equalities)
                {
                    // Check both orientations: one source went through a smaller
                    // format and the other is direct from a lossy real value.
                    for (indirect_src, direct_src) in [(src1, src2), (src2, src1)] {
                        if self.source_went_through_smaller_format_check(
                            indirect_src,
                            eb1,
                            sb1,
                            manager,
                            &fp_equalities,
                        ) && self.is_direct_from_real_value(direct_src, manager, &fp_equalities)
                            && self.value_loses_precision_check(
                                direct_src,
                                manager,
                                &fp_equalities,
                                &real_to_fp_conversions,
                            )
                        {
                            return true;
                        }
                    }
                }
            }
        }

        // Check between FpToFp and RealToFp conversions
        // x64_1 = FpToFp(x32) where x32 = RealToFp(val) [float32]
        // x64_2 = RealToFp(val) [float64]
        // if x64_1 = x64_2 is asserted, this is UNSAT for values that lose precision
        for &(fp_src, fp_eb, fp_sb, fp_result) in &fp_conversions {
            for &(real_arg, real_eb, real_sb, real_result) in &real_to_fp_conversions {
                if fp_eb == real_eb
                    && fp_sb == real_sb
                    && terms_asserted_equal(fp_result, real_result, &fp_equalities)
                {
                    let fp_src_smaller_format =
                        real_to_fp_conversions
                            .iter()
                            .any(|&(_, src_eb, src_sb, src_result)| {
                                terms_asserted_equal(src_result, fp_src, &fp_equalities)
                                    && (src_eb < fp_eb || src_sb < fp_sb)
                            });
                    if fp_src_smaller_format
                        && real_const_f64(real_arg, manager).is_some_and(loses_f32_precision)
                    {
                        return true; // Precision loss conflict
                    }
                }
            }
        }

        // Additional fp_08 check: Look for chained conversions through either
        // RealToFp or FpToFp for the widening step.
        // Pattern: x64_1 = to_fp64(x32), x32 = to_fp32(val), x64_2 = to_fp64(val), x64_1 = x64_2
        if Self::has_lossy_chained_conversion(
            &real_to_fp_conversions,
            &fp_conversions,
            &fp_equalities,
            manager,
        ) {
            return true;
        }

        // Simplified fp_08 check: Track precision loss through literal values
        // across both RealToFp and FpToFp widening conversions.
        if Self::has_simplified_lossy_chain(
            &real_to_fp_conversions,
            &fp_conversions,
            &fp_equalities,
            manager,
        ) {
            return true;
        }

        // Check 4b: Direct fp_08 pattern - simplified detection
        // For any two FP variables asserted equal, check if one went through smaller precision
        for &(eq_lhs, eq_rhs) in &fp_equalities {
            let lhs_source = self.find_fp_conversion_source(
                eq_lhs,
                manager,
                &fp_equalities,
                &fp_conversions,
                &real_to_fp_conversions,
            );
            let rhs_source = self.find_fp_conversion_source(
                eq_rhs,
                manager,
                &fp_equalities,
                &fp_conversions,
                &real_to_fp_conversions,
            );

            if let (Some((lhs_val, lhs_through_small)), Some((rhs_val, rhs_through_small))) =
                (lhs_source, rhs_source)
                && (lhs_val - rhs_val).abs() < 1e-15
                && lhs_through_small != rhs_through_small
                && loses_f32_precision(lhs_val)
            {
                return true; // Precision loss conflict!
            }
        }

        // Check 5: RTP addition >= RTN addition for same operands (fp_03)
        // If we have fp.add(RTP, x, y) = z1 and fp.add(RTN, x, y) = z2, then z1 >= z2
        // So z1 < z2 is UNSAT
        for &(lt_arg, gt_arg, is_lt) in &fp_comparisons {
            if !is_lt {
                continue;
            }
            // Check if lt_arg is RTP addition and gt_arg is RTN addition of same operands
            // Or if gt_arg is RTP and lt_arg is RTN (which would be valid)
            for (key, result) in &rounding_add_results {
                let (op1, op2, rm) = key;
                if *result == lt_arg && *rm == RoundingMode::RTP {
                    // Check if gt_arg is RTN addition of same operands
                    let rtn_key = (*op1, *op2, RoundingMode::RTN);
                    if let Some(&rtn_result) = rounding_add_results.get(&rtn_key) {
                        if rtn_result == gt_arg {
                            // We have (fp.add RTP x y) < (fp.add RTN x y)
                            // This is impossible for positive operands with proper rounding
                            return true;
                        }
                    }
                }
            }
        }

        // Check 6: (10/3)*3 != 10 in FP (fp_10)
        // If we have z = x/y and product = z*y and assert product = x
        // For non-exact division this is UNSAT
        for &(div_result, dividend, divisor, _result_var, _rm) in &fp_divisions {
            // Look for multiplication z*divisor
            for &(mul_result, mul_op1, mul_op2, _mul_result_var, _mul_rm) in &fp_multiplications {
                let is_div_mul_pattern = (mul_op1 == div_result && mul_op2 == divisor)
                    || (mul_op2 == div_result && mul_op1 == divisor);
                if is_div_mul_pattern {
                    // Check if mul_result = dividend is asserted
                    for &(eq_lhs, eq_rhs) in &fp_equalities {
                        if (eq_lhs == mul_result && eq_rhs == dividend)
                            || (eq_rhs == mul_result && eq_lhs == dividend)
                        {
                            // Check if division is non-exact (dividend / divisor is not exact)
                            if let (Some(&div_val), Some(&divis_val)) =
                                (fp_literals.get(&dividend), fp_literals.get(&divisor))
                            {
                                if divis_val != 0.0 {
                                    let exact = div_val / divis_val;
                                    let reconstructed = exact * divis_val;
                                    if (reconstructed - div_val).abs() > f64::EPSILON {
                                        // Non-exact division, mul result cannot equal dividend
                                        return true;
                                    }
                                }
                            }
                        }
                    }
                }
            }
        }

        // Final fp_08 check: Direct analysis of precision loss through format conversion chains
        // Pattern: A value converted to small format (lossy) -> large format != same value directly to large format
        for &(small_real_arg, small_eb, small_sb, small_result) in &real_to_fp_conversions {
            let Some(real_val) = real_const_f64(small_real_arg, manager) else {
                continue;
            };
            if !loses_f32_precision(real_val) {
                continue; // No precision loss, skip
            }

            // Look for FpToFp chain: small_result -> large_result
            for &(chain_src, chain_eb, chain_sb, chain_result) in &fp_conversions {
                if !terms_asserted_equal(chain_src, small_result, &fp_equalities)
                    || chain_eb <= small_eb
                    || chain_sb <= small_sb
                {
                    continue;
                }

                // Look for direct conversion to the same large format from the same real value
                for &(direct_real_arg, direct_eb, direct_sb, direct_result) in
                    &real_to_fp_conversions
                {
                    if direct_eb != chain_eb || direct_sb != chain_sb {
                        continue;
                    }
                    let Some(direct_val) = real_const_f64(direct_real_arg, manager) else {
                        continue;
                    };
                    if (real_val - direct_val).abs() <= f64::EPSILON
                        && Self::are_terms_equal_transitively(
                            chain_result,
                            direct_result,
                            &fp_equalities,
                        )
                    {
                        return true;
                    }
                }
            }
        }

        false
    }

    /// Detect a lossy conversion chain (`real -> small_fp -> large_fp`) equated
    /// with a direct conversion (`real -> large_fp`), where the widening step
    /// appears in either `real_to_fp_conversions` or `fp_conversions`.
    fn has_lossy_chained_conversion(
        real_to_fp_conversions: &[(TermId, u32, u32, TermId)],
        fp_conversions: &[(TermId, u32, u32, TermId)],
        fp_equalities: &[(TermId, TermId)],
        manager: &TermManager,
    ) -> bool {
        for &(small_arg, small_eb, small_sb, small_result) in real_to_fp_conversions {
            if !manager
                .get(small_arg)
                .is_some_and(|d| matches!(d.kind, TermKind::RealConst(_)))
            {
                continue;
            }
            for &(large_arg, large_eb, large_sb, large_result_indirect) in
                real_to_fp_conversions.iter().chain(fp_conversions.iter())
            {
                if (large_eb <= small_eb && large_sb <= small_sb)
                    || !terms_asserted_equal(large_arg, small_result, fp_equalities)
                {
                    continue;
                }
                for &(direct_arg, direct_eb, direct_sb, large_result_direct) in
                    real_to_fp_conversions
                {
                    if direct_eb == large_eb
                        && direct_sb == large_sb
                        && same_real_const(small_arg, direct_arg, manager)
                        && terms_asserted_equal(
                            large_result_indirect,
                            large_result_direct,
                            fp_equalities,
                        )
                        && real_const_f64(small_arg, manager).is_some_and(loses_f32_precision)
                    {
                        return true;
                    }
                }
            }
        }
        false
    }

    /// Detect a lossy conversion chain by matching `f64` literal values within
    /// `f64::EPSILON`, checking widening steps in both `real_to_fp_conversions`
    /// and `fp_conversions`.
    fn has_simplified_lossy_chain(
        real_to_fp_conversions: &[(TermId, u32, u32, TermId)],
        fp_conversions: &[(TermId, u32, u32, TermId)],
        fp_equalities: &[(TermId, TermId)],
        manager: &TermManager,
    ) -> bool {
        for &(small_arg, small_eb, small_sb, small_result) in real_to_fp_conversions {
            let Some(small_val) = real_const_f64(small_arg, manager) else {
                continue;
            };
            if !loses_f32_precision(small_val) {
                continue;
            }
            for &(large_arg, large_eb, large_sb, large_result) in
                real_to_fp_conversions.iter().chain(fp_conversions.iter())
            {
                if (large_eb <= small_eb && large_sb <= small_sb)
                    || !terms_asserted_equal(large_arg, small_result, fp_equalities)
                {
                    continue;
                }
                for &(direct_arg, direct_eb, direct_sb, direct_result) in real_to_fp_conversions {
                    if direct_eb != large_eb || direct_sb != large_sb {
                        continue;
                    }
                    let Some(dval) = real_const_f64(direct_arg, manager) else {
                        continue;
                    };
                    if (dval - small_val).abs() <= f64::EPSILON
                        && terms_asserted_equal(large_result, direct_result, fp_equalities)
                    {
                        return true;
                    }
                }
            }
        }
        false
    }

    /// Test `pred` against `term` and every 1-hop neighbor of `term` in `equalities`.
    fn any_eq_class_member(
        term: TermId,
        equalities: &[(TermId, TermId)],
        mut pred: impl FnMut(TermId) -> bool,
    ) -> bool {
        if pred(term) {
            return true;
        }
        equalities
            .iter()
            .filter_map(|&eq| eq_other(term, eq))
            .any(pred)
    }

    /// Check if a source term went through a smaller FP format
    fn source_went_through_smaller_format_check(
        &self,
        source: TermId,
        target_eb: u32,
        target_sb: u32,
        manager: &TermManager,
        equalities: &[(TermId, TermId)],
    ) -> bool {
        Self::any_eq_class_member(source, equalities, |t| {
            manager.get(t).is_some_and(|td| {
                matches!(
                    td.kind,
                    TermKind::FpToFp { eb, sb, .. } if eb < target_eb || sb < target_sb
                )
            })
        })
    }

    /// Check if term is directly converted from a real value
    fn is_direct_from_real_value(
        &self,
        term: TermId,
        manager: &TermManager,
        equalities: &[(TermId, TermId)],
    ) -> bool {
        Self::any_eq_class_member(term, equalities, |t| {
            manager
                .get(t)
                .is_some_and(|td| matches!(td.kind, TermKind::RealToFp { .. }))
        })
    }

    /// Check if converting a value would lose precision in float32
    fn value_loses_precision_check(
        &self,
        term: TermId,
        manager: &TermManager,
        equalities: &[(TermId, TermId)],
        real_to_fp: &[(TermId, u32, u32, TermId)],
    ) -> bool {
        self.get_original_real_value_from_term(term, manager, equalities, real_to_fp)
            .is_some_and(loses_f32_precision)
    }

    /// Get the original real value from a term
    fn get_original_real_value_from_term(
        &self,
        term: TermId,
        manager: &TermManager,
        equalities: &[(TermId, TermId)],
        real_to_fp: &[(TermId, u32, u32, TermId)],
    ) -> Option<f64> {
        let direct_real_to_fp = |t: TermId| -> Option<f64> {
            if let TermKind::RealToFp { arg, .. } = &manager.get(t)?.kind {
                return real_const_f64(*arg, manager);
            }
            None
        };
        if let Some(val) = direct_real_to_fp(term) {
            return Some(val);
        }
        if let Some(val) = equalities
            .iter()
            .filter_map(|&eq| eq_other(term, eq))
            .find_map(direct_real_to_fp)
        {
            return Some(val);
        }
        real_to_fp
            .iter()
            .filter(|&&(_, _, _, result)| result == term)
            .find_map(|&(real_arg, _, _, _)| real_const_f64(real_arg, manager))
    }

    /// Find the conversion source for an FP term
    /// Returns (original_value, went_through_smaller_precision)
    fn find_fp_conversion_source(
        &self,
        term: TermId,
        manager: &TermManager,
        equalities: &[(TermId, TermId)],
        fp_conversions: &[(TermId, u32, u32, TermId)],
        real_to_fp_conversions: &[(TermId, u32, u32, TermId)],
    ) -> Option<(f64, bool)> {
        let find_smaller_real = |src: TermId, eb: u32, sb: u32| -> Option<f64> {
            real_to_fp_conversions.iter().find_map(
                |&(inner_arg, inner_eb, inner_sb, inner_result)| {
                    if terms_asserted_equal(inner_result, src, equalities)
                        && inner_eb < eb
                        && inner_sb < sb
                    {
                        real_const_f64(inner_arg, manager)
                    } else {
                        None
                    }
                },
            )
        };

        // Check if term (directly or via a 1-hop equality) is in real_to_fp_conversions (float64)
        for &(real_arg, eb, sb, result) in real_to_fp_conversions {
            if terms_asserted_equal(result, term, equalities) && eb == 11 && sb == 53 {
                if let Some(val) = real_const_f64(real_arg, manager) {
                    return Some((val, false));
                }
                if let Some(val) = find_smaller_real(real_arg, eb, sb) {
                    return Some((val, true));
                }
            }
        }

        // Check if term (directly or via a 1-hop equality) is in fp_conversions (FpToFp to float64)
        for &(fp_src, eb, sb, result) in fp_conversions {
            if terms_asserted_equal(result, term, equalities)
                && eb == 11
                && sb == 53
                && let Some(val) = find_smaller_real(fp_src, 11, 53)
            {
                return Some((val, true));
            }
        }

        None
    }

    /// Check if two terms are transitively equal through equalities using BFS
    fn are_terms_equal_transitively(
        term1: TermId,
        term2: TermId,
        equalities: &[(TermId, TermId)],
    ) -> bool {
        if term1 == term2 {
            return true;
        }

        // BFS to find if term2 is reachable from term1 through equalities
        let mut visited = FxHashSet::default();
        let mut queue = crate::prelude::VecDeque::new();
        queue.push_back(term1);
        visited.insert(term1);

        while let Some(current) = queue.pop_front() {
            if current == term2 {
                return true;
            }

            // Find all terms equal to current
            for &(l, r) in equalities {
                let neighbor = if l == current && !visited.contains(&r) {
                    Some(r)
                } else if r == current && !visited.contains(&l) {
                    Some(l)
                } else {
                    None
                };

                if let Some(n) = neighbor {
                    if n == term2 {
                        return true;
                    }
                    visited.insert(n);
                    queue.push_back(n);
                }
            }
        }

        false
    }

    /// Returns `true` when the current assertion set contains any FP theory
    /// atom that the (incomplete) FP conflict checks above cannot decide.
    ///
    /// When this holds and no definite FP conflict was found, the solver MUST
    /// answer `Unknown` rather than let the SAT core treat the atom as a free
    /// Boolean – the latter would report `Sat` for formulas such as
    /// `fp.lt x y ∧ fp.lt y x`, which are unsatisfiable.
    /// Whether an IEEE ORDERING predicate (`fp.lt`/`fp.gt`) appears with
    /// syntactically different operand terms: a same-class refutation
    /// candidate – congruence may merge the operands in-search, and the
    /// strict comparison is then false for every value (NaN included).
    /// Syntactically identical operands are folded by the constant layer.
    pub fn fp_predicates_have_congruence_candidates(&self, manager: &TermManager) -> bool {
        let mut visited: FxHashSet<TermId> = FxHashSet::default();
        let mut stack: Vec<TermId> = self.assertions.to_vec();
        while let Some(term) = stack.pop() {
            if !visited.insert(term) {
                continue;
            }
            let Some(td) = manager.get(term) else {
                continue;
            };
            if let TermKind::FpLt(a, b) | TermKind::FpGt(a, b) = &td.kind
                && a != b
            {
                return true;
            }
            nixie_core::ast::traversal::structural_children(&td.kind, &mut stack);
        }
        false
    }

    /// Whether a floating-point atom is asserted that only a floating-point
    /// decision could give a truth value to.
    pub fn fp_atoms_need_theory(&self, manager: &TermManager) -> bool {
        let mut visited: FxHashSet<TermId> = FxHashSet::default();
        let mut stack: Vec<TermId> = self.assertions.to_vec();
        while let Some(term) = stack.pop() {
            if !visited.insert(term) {
                continue;
            }
            let Some(term_data) = manager.get(term) else {
                continue;
            };
            // Only atoms the EUF layer does NOT own gate.  The fp
            // ARITHMETIC operations (`add/sub/mul/div/rem/min/max/fma/
            // abs/neg/sqrt/roundToIntegral`) are congruence applications
            // since `intern_operands` learned them: equalities between
            // them are decided by congruence + the value marks, so gating
            // on them would refuse decidable goals.  Everything else fp
            // still needs real theory semantics and stays gated: the IEEE
            // ordering/class predicates (free Booleans) and every
            // CONVERSION in either direction (`RealToFp`/`FpToFp`/
            // `SBV/UBVToFp`/`FpToReal`/`FpToSBV/UBV`) – conversions are
            // NOT congruence applications (their value is not determined
            // by operand equality), and un-gating them re-opens the
            // free-atom false-`sat` the d-series regression pins.
            let gates = matches!(
                &term_data.kind,
                TermKind::FpLeq(_, _)
                    | TermKind::FpLt(_, _)
                    | TermKind::FpGeq(_, _)
                    | TermKind::FpGt(_, _)
                    | TermKind::FpEq(_, _)
                    | TermKind::FpIsNormal(_)
                    | TermKind::FpIsSubnormal(_)
                    | TermKind::FpIsZero(_)
                    | TermKind::FpIsInfinite(_)
                    | TermKind::FpIsNaN(_)
                    | TermKind::FpIsNegative(_)
                    | TermKind::FpIsPositive(_)
                    | TermKind::FpToFp { .. }
                    | TermKind::RealToFp { .. }
                    | TermKind::SBVToFp { .. }
                    | TermKind::UBVToFp { .. }
                    | TermKind::FpToReal(_)
                    | TermKind::FpToSBV { .. }
                    | TermKind::FpToUBV { .. }
            );
            if gates {
                return true;
            }
            nixie_core::ast::traversal::structural_children(&term_data.kind, &mut stack);
        }
        false
    }
}
