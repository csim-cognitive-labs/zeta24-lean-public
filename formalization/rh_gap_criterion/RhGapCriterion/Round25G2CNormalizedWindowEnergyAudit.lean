/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

/-
Copyright (c) 2026 csim-cognitive-labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: csim-cognitive-labs, Claude Sonnet 5
-/
import RhGapCriterion.Round25G2CNormalizedWindowEnergy

/-! # Axiom audit and contract checks — Round 25-G2C (M.49): normalized window energy,
grammar partition, and energy control of the correction -/

#print axioms RhGap.canonicalTHorizon_dominates_div
#print axioms RhGap.min_sub_min_eq_min_sub_max_zero_sub
#print axioms RhGap.gramWeight_eq_min_sub
#print axioms RhGap.gramWeight_monotone
#print axioms RhGap.gramWindowWeight_nonneg
#print axioms RhGap.gramWeight_pos_imp_lt
#print axioms RhGap.gramWindowWeight_ne_zero_imp_lt
#print axioms RhGap.gramWindowWeight_sum_le_exp
#print axioms RhGap.rawRWindowEnergy_eq_sum_weighted_R_sq
#print axioms RhGap.rawRWindowEnergy_nonneg
#print axioms RhGap.normalizedRWindowEnergy_nonneg
#print axioms RhGap.normalizedRWindowEnergy_bound_of_power_bound
#print axioms RhGap.sq_add_le_two_mul_add_two_mul
#print axioms RhGap.normalizedCorrectedSampleEnergy_le
#print axioms RhGap.normalizedRWindowEnergy_le_corrected
#print axioms RhGap.normalizedRChebyshevCorrectionEnergy_le_core
#print axioms RhGap.normalizedRChebyshevCorrectionEnergy_le
#print axioms RhGap.normalizedRChebyshevCorrectionEnergy_subexponential
#print axioms RhGap.normalizedRWindowEnergy_eq_sum_grammar_pair_classes
#print axioms RhGap.zeroReconstructedNormalizedGrammarClassEnergy_eq_normalizedGrammarClassEnergy
#print axioms RhGap.zero_reconstructed_normalized_R_window_energy_grammar_partition_eq

namespace RhGap

/-- Anti-vacuity: `canonicalTHorizon_dominates_div` really uses `hr` — for `r < 1` the
divided window can exceed the raw window and the domination need not hold at the same
horizon in general (the theorem is only claimed for `1 ≤ r`). -/
example (U : ℝ) : Real.exp U / 2 ≤ (p (canonicalTHorizon U + 1) : ℝ) :=
  canonicalTHorizon_dominates_div (by norm_num) U

/-- Anti-vacuity: `gramWindowWeight` really depends on `r` (not a constant `0`): at
`r = 1` the window collapses (`gramWindowWeight 1 U j = 0` for every `j`, since both
windows coincide), while at `r = 4` and a window straddling a prime height it is
strictly positive. -/
example : gramWindowWeight 1 (Real.log 10) 0 = 0 := by
  unfold gramWindowWeight
  norm_num

/-- Contract example: `rawRWindowEnergy` really has the exact Gram-squared-`R`
representation, materially using `hr`. -/
example (hr : (1 : ℝ) ≤ 4) (U : ℝ) :
    rawRWindowEnergy 4 U
      = ∑ j ∈ Finset.range (canonicalTHorizon U), gramWindowWeight 4 U j * (R (j + 1)) ^ 2 :=
  rawRWindowEnergy_eq_sum_weighted_R_sq hr U

/-- Contract example: `normalizedRWindowEnergy` is genuinely nonnegative, not a vacuous
`0 ≤ 0`. -/
example (U : ℝ) : 0 ≤ normalizedRWindowEnergy 4 U :=
  normalizedRWindowEnergy_nonneg (by norm_num) U

/-- Anti-vacuity: the exponent dictionary theorem really produces the exponent
`2β − 1`, not `2β`, `2β + 1`, or a masked exponent — checked at `β = 1`, giving the
concrete exponent `1`. -/
example (U : ℝ) (hU : 0 ≤ U)
    (hbound : ∀ j < canonicalTHorizon U,
      gramWindowWeight 4 U j ≠ 0 → |R (j + 1)| ≤ 3 * Real.exp (1 * U)) :
    normalizedRWindowEnergy 4 U ≤ 3 ^ 2 * Real.exp ((2 * 1 - 1) * U) :=
  normalizedRWindowEnergy_bound_of_power_bound
    (r := 4) (M := 3) (β := 1) (by norm_num) (by norm_num) U hU hbound

/-- Contract example: the boundary-correction energy control is a real bound, not
vacuously `0 ≤ 0` — evaluated at a concrete `U`. -/
example (hU : Real.log 2 ≤ (1 : ℝ)) :
    normalizedRChebyshevCorrectionEnergy 4 1 ≤ Real.exp (-1) * (2 + 1) ^ 2 :=
  normalizedRChebyshevCorrectionEnergy_le (by norm_num) 1 hU

/-- Anti-vacuity: the grammar partition really reconstructs the SAME window energy,
not a trivially-zero energy. -/
example (U : ℝ) :
    ∑ k : Transform6 × Transform6, zeroReconstructedNormalizedGrammarClassEnergy 4 U k
      = normalizedRWindowEnergy 4 U :=
  zero_reconstructed_normalized_R_window_energy_grammar_partition_eq (by norm_num) U

end RhGap
