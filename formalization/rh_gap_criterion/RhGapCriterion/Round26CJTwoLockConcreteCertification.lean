/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

/-
Copyright (c) 2026 csim-cognitive-labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: csim-cognitive-labs, OpenAI
-/
import RhGapCriterion.Round26CHTwoLockAlgebra
import RhGapCriterion.Round26CIGrammarQAdapter
import RhGapCriterion.CompleteStateCirculation

/-!
# Round 26-CJ — concrete numeric certification for the CH/CI two-lock core

This file certifies one finite real-prime block and one finite lift witness.  It does not
specialize the abstract lift to Gram points, theta, zeta zeros, or an `N(g_n)` counting law.
The remaining locks stay open.
-/

open Finset

namespace RhGap

noncomputable section

/-! ## Real prime block p2..p9 -/

theorem certification_prime_block_values :
    [p 2, p 3, p 4, p 5, p 6, p 7, p 8, p 9]
      = [5, 7, 11, 13, 17, 19, 23, 29] := by
  norm_num [p_two, p_three, p_four, p_five, p_six, p_seven, p_eight, p_nine]

theorem certification_prime_block_gaps :
    [gnat 2, gnat 3, gnat 4, gnat 5, gnat 6, gnat 7, gnat 8]
      = [2, 4, 2, 4, 2, 4, 6] := by
  unfold gnat
  norm_num [p_two, p_three, p_four, p_five, p_six, p_seven, p_eight, p_nine]

theorem certification_prime_block_families :
    [gnat 2 % 6, gnat 3 % 6, gnat 4 % 6, gnat 5 % 6,
      gnat 6 % 6, gnat 7 % 6, gnat 8 % 6]
      = [2, 4, 2, 4, 2, 4, 0] := by
  unfold gnat
  norm_num [p_two, p_three, p_four, p_five, p_six, p_seven, p_eight, p_nine]

theorem certification_change_indicator_block :
    [grammarChangeIndicator 2 0, grammarChangeIndicator 2 1,
      grammarChangeIndicator 2 2, grammarChangeIndicator 2 3,
      grammarChangeIndicator 2 4, grammarChangeIndicator 2 5,
      grammarChangeIndicator 2 6]
      = [1, 1, 1, 1, 1, 1, 0] := by
  unfold grammarChangeIndicator gnat
  norm_num [p_two, p_three, p_four, p_five, p_six, p_seven, p_eight, p_nine]

theorem certification_adjacent_sign_block :
    [grammarAdjacentSign 2 0, grammarAdjacentSign 2 1,
      grammarAdjacentSign 2 2, grammarAdjacentSign 2 3,
      grammarAdjacentSign 2 4, grammarAdjacentSign 2 5,
      grammarAdjacentSign 2 6]
      = [-1, -1, -1, -1, -1, -1, 1] := by
  unfold grammarAdjacentSign grammarChangeIndicator gnat
  norm_num [p_two, p_three, p_four, p_five, p_six, p_seven, p_eight, p_nine]

/-! ## CH/CI bridge -/

theorem certification_adjacentSign_cast_eq_sign_product
    (n k : ℕ) (h : 2 ≤ n + k) :
    (grammarAdjacentSign n k : ℝ)
      = grammarSignReal (n + k) * grammarSignReal (n + k + 1) := by
  rw [grammarAdjacentSign_eq_one_sub_two_weight_sq n k h]
  rw [grammarSign_product_eq_one_sub_two_weight_sq n k h]
  rw [grammarWeightReal_eq_intCast]
  push_cast
  ring

/-! ## Concrete `C`, `V`, `Q` channel over the certified block -/

def certificationBlockWeight (k : ℕ) : ℝ := k + 1

theorem certification_numeric_real_prime_block_C :
    commonWeightedSum 7 certificationBlockWeight = 28 := by
  unfold commonWeightedSum certificationBlockWeight
  norm_num

theorem certification_numeric_real_prime_block_V :
    changeSquareWeightedSum 2 7 certificationBlockWeight = 21 := by
  unfold changeSquareWeightedSum certificationBlockWeight grammarWeightReal
  rw [show Finset.range 7 = {0, 1, 2, 3, 4, 5, 6} by decide]
  simp [stateWeight, p_two, p_three, p_four, p_five, p_six, p_seven, p_eight, p_nine]
  norm_num

theorem certification_numeric_real_prime_block_Q :
    orderQWeightedSum 2 7 certificationBlockWeight = -14 := by
  unfold orderQWeightedSum certificationBlockWeight grammarSignReal
  rw [show Finset.range 7 = {0, 1, 2, 3, 4, 5, 6} by decide]
  simp [stateWeight, p_two, p_three, p_four, p_five, p_six, p_seven, p_eight, p_nine]
  norm_num

theorem certification_numeric_real_prime_block_C_sub_Q :
    commonWeightedSum 7 certificationBlockWeight
      - orderQWeightedSum 2 7 certificationBlockWeight = 42 := by
  rw [certification_numeric_real_prime_block_C, certification_numeric_real_prime_block_Q]
  norm_num

theorem certification_numeric_real_prime_block_twoV :
    2 * changeSquareWeightedSum 2 7 certificationBlockWeight = 42 := by
  rw [certification_numeric_real_prime_block_V]
  norm_num

theorem certification_numeric_real_prime_block_C_sub_Q_eq_twoV :
    commonWeightedSum 7 certificationBlockWeight
      - orderQWeightedSum 2 7 certificationBlockWeight
      = 2 * changeSquareWeightedSum 2 7 certificationBlockWeight := by
  exact common_sub_orderQ_eq_two_changeSquare 2 7 certificationBlockWeight (by norm_num)

/-! ## Concrete lift witness -/

theorem certification_totalOccupancy_three_two :
    totalOccupancy 3 2 = 7 := by
  norm_num [totalOccupancy]

theorem certification_lift_total_521_500 :
    discreteArgumentLift 521 500 = 20 := by
  norm_num [discreteArgumentLift]

theorem certification_lift_line_519_500 :
    discreteArgumentLift 519 500 = 18 := by
  norm_num [discreteArgumentLift]

theorem certification_lift_gap :
    discreteArgumentLift 521 500 - discreteArgumentLift 519 500 = 2 := by
  norm_num [discreteArgumentLift]

theorem certification_two_member_cell_step_lift :
    discreteArgumentLift 521 (500 + 1) - discreteArgumentLift 519 500 = 1 := by
  simpa using
    (discreteArgumentLift_step (N := 519) (Nnext := 521) (n := 500) (c := 2)
      (by norm_num : (521 : ℤ) = 519 + 2))

def certificationTotal3 : Fin 3 → ℤ
  | ⟨0, _⟩ => 100
  | ⟨1, _⟩ => 200
  | ⟨2, _⟩ => 221

def certificationLine3 : Fin 3 → ℤ
  | ⟨0, _⟩ => 100
  | ⟨1, _⟩ => 200
  | ⟨2, _⟩ => 219

def certificationOff3 : Fin 3 → ℤ
  | ⟨0, _⟩ => 0
  | ⟨1, _⟩ => 0
  | ⟨2, _⟩ => 1

theorem certification_finite_three_cell_total_line_defect :
    (∑ i : Fin 3, certificationTotal3 i) - (∑ i : Fin 3, certificationLine3 i) = 2 := by
  norm_num [Fin.sum_univ_three, certificationTotal3, certificationLine3]

theorem certification_finite_three_cell_total_line_defect_eq_two_offline :
    (∑ i : Fin 3, certificationTotal3 i) - (∑ i : Fin 3, certificationLine3 i)
      = 2 * (∑ i : Fin 3, certificationOff3 i) := by
  norm_num [Fin.sum_univ_three, certificationTotal3, certificationLine3, certificationOff3]

end

end RhGap

#print axioms RhGap.certification_prime_block_values
#print axioms RhGap.certification_prime_block_gaps
#print axioms RhGap.certification_prime_block_families
#print axioms RhGap.certification_change_indicator_block
#print axioms RhGap.certification_adjacent_sign_block
#print axioms RhGap.certification_adjacentSign_cast_eq_sign_product
#print axioms RhGap.certification_numeric_real_prime_block_C
#print axioms RhGap.certification_numeric_real_prime_block_V
#print axioms RhGap.certification_numeric_real_prime_block_Q
#print axioms RhGap.certification_numeric_real_prime_block_C_sub_Q_eq_twoV
#print axioms RhGap.certification_totalOccupancy_three_two
#print axioms RhGap.certification_lift_gap
#print axioms RhGap.certification_two_member_cell_step_lift
#print axioms RhGap.certification_finite_three_cell_total_line_defect
