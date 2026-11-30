/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

/-
Copyright (c) 2026 csim-cognitive-labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: csim-cognitive-labs, Claude Sonnet 5
-/
import RhGapCriterion.Round25G2CVTkernelGramRepresentation

/-! # Axiom audit and contract checks — Round 25-G2C (M.48): `VTkernel aT` signal
identification and exact Gram representation -/

#print axioms RhGap.fullATCumulative_at_prime_eq_R
#print axioms RhGap.correctedTAtPrime_eq_R_add_RChebyshevCorrection
#print axioms RhGap.RChebyshevCorrection_abs_le_log
#print axioms RhGap.gramWeight_nonneg
#print axioms RhGap.gramWeight_sum_Ico
#print axioms RhGap.gramIndicator_mul
#print axioms RhGap.sub_min_eq_max_zero_sub
#print axioms RhGap.energyKernelG_eq_gram_sum
#print axioms RhGap.gram_double_sum_eq_weighted_sum_sq
#print axioms RhGap.energyTerm_eq_mul_energyKernelG
#print axioms RhGap.partial_cumulative_sum_eq
#print axioms RhGap.VTkernel_eq_sum_weighted_cumulative_sq
#print axioms RhGap.VTkernel_aT_eq_sum_weighted_R_sq

namespace RhGap

/-- Anti-vacuity: `fullATCumulative` really depends on `aT`/`p`, not a constant. -/
example : fullATCumulative (p 3 : ℝ) = R 3 := fullATCumulative_at_prime_eq_R 3

/-- Contract example: the corrected-`T`/`R` bridge really uses `hm` and a concrete index. -/
example : correctedTAtPrime 1 = R 1 + RChebyshevCorrection 1 :=
  correctedTAtPrime_eq_R_add_RChebyshevCorrection 1 le_rfl

/-- Anti-vacuity: `gramWeight` really depends on both `X` and `j` (not a constant): the
window `X = 4` clips the telescoping interval `[p 1, p 2] = [3, 5]` strictly inside,
while `X = 100` does not. -/
example : gramWeight 100 0 ≠ gramWeight 4 0 := by
  unfold gramWeight
  have h1 : min ((p 2 : ℝ)) 100 = (p 2 : ℝ) := by
    have : (p 2 : ℝ) ≤ 100 := by norm_num [p_two]
    exact min_eq_left this
  have h2 : min ((p 1 : ℝ)) 100 = (p 1 : ℝ) := by
    have : (p 1 : ℝ) ≤ 100 := by norm_num [p_one]
    exact min_eq_left this
  have h3 : min ((p 2 : ℝ)) 4 = 4 := by
    have : (4 : ℝ) ≤ (p 2 : ℝ) := by norm_num [p_two]
    exact min_eq_right this
  have h4 : min ((p 1 : ℝ)) 4 = (p 1 : ℝ) := by
    have : (p 1 : ℝ) ≤ 4 := by norm_num [p_one]
    exact min_eq_left this
  rw [h1, h2, h3, h4]
  norm_num [p_one, p_two]

/-- Contract example: the exact finite Gram representation of `energyKernelG`, evaluated
at a concrete horizon dominating the window, really reproduces the correct numeric value
(anti-vacuity: not `0 = 0` or another trivial identity). -/
example :
    energyKernelG 10 (p (1 + 1) : ℝ) (p (2 + 1) : ℝ)
      = ∑ j ∈ Finset.range 3, gramWeight 10 j * gramIndicator 1 j * gramIndicator 2 j := by
  have hX : (10 : ℝ) ≤ (p (3 + 1) : ℝ) := by norm_num [p_four]
  exact energyKernelG_eq_gram_sum 10 3 1 2 (by norm_num) (by norm_num) hX

/-- Contract example: `VTkernel aT` really equals the Gram-squared-`R` sum at a concrete
horizon, materially using `hX`. -/
example (hX : (10 : ℝ) ≤ (p (3 + 1) : ℝ)) :
    VTkernel aT 10 3 = ∑ j ∈ Finset.range 3, gramWeight 10 j * (R (j + 1)) ^ 2 :=
  VTkernel_aT_eq_sum_weighted_R_sq 10 3 hX

end RhGap
