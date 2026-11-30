/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

/-
Copyright (c) 2026 csim-cognitive-labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: csim-cognitive-labs, OpenAI
-/
import RhGapCriterion.SemanticTransportClosure20260821.FullyAlignedIntegratedFirstReturnCurl

/-!
# Fully aligned strict right-half barycentric bound

This module derives C8 from the existing finite right-half support.  Every zero in that support
has `1 / 2 < re < 1` and strictly positive analytic order.  On nonempty support, termwise strict
comparison therefore gives

    0 < D_right(T) < (1 / 2) * N'(1 / 2, T).

The same statement is then rewritten through the already-proved weighted and unweighted
right-half rectangle identities.  No boundary cancellation, criticality, or new scientific
premise is introduced.
-/

open Complex Finset Set
open scoped BigOperators

noncomputable section

namespace RhGap

/-- On nonempty strict-right-half support, its weighted defect is strictly less than one half of
the corresponding multiplicity counter. -/
theorem rightHalf_weighted_defect_lt_half_mul_nprime
    (T : ℝ) (hne : Nonempty (rightHalfPositiveZeros T)) :
    riemannZeta.zeroes_sum (Set.Ioo (1 / 2 : ℝ) 1) (Set.Ioo 0 T)
        (fun rho : ℂ => rho.re - (1 / 2 : ℝ))
      < (1 / 2 : ℝ) * riemannZeta.N' (1 / 2) T := by
  classical
  rw [rightHalf_weighted_zeroes_sum_eq_finite_sum,
    nprime_half_eq_finite_order_sum]
  have hsupp : (rightHalfPositiveZerosFinset T).Nonempty := by
    obtain ⟨rho⟩ := hne
    refine ⟨(rho : ℂ), ?_⟩
    change (rho : ℂ) ∈ (rightHalfPositiveZeros_finite T).toFinset
    exact (Set.Finite.mem_toFinset (rightHalfPositiveZeros_finite T)
      (a := (rho : ℂ))).mpr rho.property
  calc
    (∑ rho ∈ rightHalfPositiveZerosFinset T,
        (rho.re - (1 / 2 : ℝ)) * (riemannZeta.order rho : ℝ))
        < ∑ rho ∈ rightHalfPositiveZerosFinset T,
            (1 / 2 : ℝ) * (riemannZeta.order rho : ℝ) := by
          exact Finset.sum_lt_sum_of_nonempty hsupp (fun rho hrho => by
            have hrhoSet : rho ∈ rightHalfPositiveZeros T := by
              simpa [rightHalfPositiveZerosFinset] using
                (Set.Finite.mem_toFinset (rightHalfPositiveZeros_finite T)
                  (a := rho)).mp hrho
            have hdelta : rho.re - (1 / 2 : ℝ) < 1 / 2 := by
              linarith [hrhoSet.1.2]
            have horder : 0 < (riemannZeta.order rho : ℝ) := by
              exact_mod_cast rightHalfPositiveZero_order_pos ⟨rho, hrhoSet⟩
            exact mul_lt_mul_of_pos_right hdelta horder)
    _ = (1 / 2 : ℝ) *
        ∑ rho ∈ rightHalfPositiveZerosFinset T,
          (riemannZeta.order rho : ℝ) := by
          rw [Finset.mul_sum]

namespace SemanticTransportClosure20260821
namespace FullyAlignedSameEventContext

variable {T : ℝ} (X : FullyAlignedSameEventContext T)

include X in
/-- **C8.** The actual same-event off-line context has a nonempty right-half support, so its
weighted defect lies strictly between zero and one half of its unweighted count. -/
theorem strictRightHalfBarycentricBound :
    0 < riemannZeta.zeroes_sum (Set.Ioo (1 / 2 : ℝ) 1) (Set.Ioo 0 T)
          (fun rho : ℂ => rho.re - (1 / 2 : ℝ))
      ∧
    riemannZeta.zeroes_sum (Set.Ioo (1 / 2 : ℝ) 1) (Set.Ioo 0 T)
          (fun rho : ℂ => rho.re - (1 / 2 : ℝ))
        < (1 / 2 : ℝ) * riemannZeta.N' (1 / 2) T := by
  constructor
  · exact RhGap.SemanticTransportClosure20260821.FullyAlignedSameEventContext.rightHalfWeightedDefect_pos X
  · apply RhGap.rightHalf_weighted_defect_lt_half_mul_nprime
    obtain ⟨R⟩ :=
      RhGap.SemanticTransportClosure20260821.FullyAlignedSameEventContext.identifiedRightHalfRepresentative_exists X
    exact ⟨⟨(R.rep : ℂ), R.memRightHalf⟩⟩

include X in
/-- C5-C8 composition: the contribution of the identified member is itself strictly below
one half of the full right-half multiplicity counter. -/
theorem identifiedRadialContribution_lt_half_mul_nprime
    (R : X.IdentifiedRightHalfRepresentative) :
    |(X.zero : ℂ).re - (1 / 2 : ℝ)| * (riemannZeta.order (R.rep : ℂ) : ℝ)
      < (1 / 2 : ℝ) * riemannZeta.N' (1 / 2) T := by
  exact lt_of_le_of_lt (X.absRadial_mul_order_le_globalRightHalfDefect R)
    (X.strictRightHalfBarycentricBound.2)

include X in
/-- C1-C8 composition: four times the weighted defect is strictly below the real-valued
integer lift discrepancy. -/
theorem four_mul_weightedDefect_lt_discreteArgumentLift_gap (n : ℤ) :
    4 * riemannZeta.zeroes_sum (Set.Ioo (1 / 2 : ℝ) 1) (Set.Ioo 0 T)
          (fun rho : ℂ => rho.re - (1 / 2 : ℝ))
      < ((RhGap.discreteArgumentLift (alignedTotalCountInt T) n
            - RhGap.discreteArgumentLift (alignedLineCountInt T) n : ℤ) : ℝ) := by
  rw [alignedDiscreteArgumentLift_gap_eq_two_W]
  unfold alignedOffLinePairCountInt
  norm_num
  rw [alignedRightMultiplicityNat_cast_eq_nprime_half]
  linarith [X.strictRightHalfBarycentricBound.2]

include X in
/-- Exact weighted/unweighted rectangle form of C8 on the same padded rectangle and cutoff. -/
theorem weightedUnweightedRectangleStrictComparison
    (R : RhGap.RightHalfPaddedRectangle T) :
    0 < -((RectangleIntegral' RhGap.weightedRightHalfNegLogDeriv
          R.lowerLeft R.upperRight).re)
      ∧
    -((RectangleIntegral' RhGap.weightedRightHalfNegLogDeriv
          R.lowerLeft R.upperRight).re)
      < (1 / 2 : ℝ) *
          -((RectangleIntegral' RhGap.negLogDerivRiemannZeta
            R.lowerLeft R.upperRight).re) := by
  have hbound := strictRightHalfBarycentricBound X
  constructor
  · rw [RhGap.rightHalf_weighted_rectangle_real_identity R]
    exact hbound.1
  · rw [RhGap.rightHalf_weighted_rectangle_real_identity R,
      RhGap.rightHalf_rectangle_argument_principle_identity R]
    norm_num
    exact hbound.2

end FullyAlignedSameEventContext
end SemanticTransportClosure20260821

#print axioms RhGap.rightHalf_weighted_defect_lt_half_mul_nprime
#print axioms RhGap.SemanticTransportClosure20260821.FullyAlignedSameEventContext.strictRightHalfBarycentricBound
#print axioms RhGap.SemanticTransportClosure20260821.FullyAlignedSameEventContext.identifiedRadialContribution_lt_half_mul_nprime
#print axioms RhGap.SemanticTransportClosure20260821.FullyAlignedSameEventContext.four_mul_weightedDefect_lt_discreteArgumentLift_gap
#print axioms RhGap.SemanticTransportClosure20260821.FullyAlignedSameEventContext.weightedUnweightedRectangleStrictComparison

end RhGap
