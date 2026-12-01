/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

/-
Copyright (c) 2026 csim-cognitive-labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: csim-cognitive-labs, OpenAI
-/
import RhGapCriterion.SemanticTransportClosure20260821.FullyAlignedRigidityClosure
import RhGapCriterion.Round26CNRightHalfRectangleIdentity

/-!
# Fully aligned individual -> global right-half defect weld

Old H14 knew that the global strict-right-half defect was positive, but its existential witness
forgot whether the responsible member was `rho` or `reflectConjZero rho`.  The fully aligned
context preserves this identity.  That makes a new, exact and nonterminal composition possible:

the individual radial defect of THE SAME mirror pair contributes a specific nonnegative term to
the finite right-half sum, hence is bounded above by that global sum.

This is not boundary vanishing and does not assume criticity.  It is the missing S4 -> S9
provenance weld.
-/

open Complex Finset Set
open scoped BigOperators

noncomputable section

namespace RhGap.SemanticTransportClosure20260821
namespace FullyAlignedSameEventContext

variable {T : ℝ} (X : FullyAlignedSameEventContext T)

/-- The identified right-half representative carries exactly the ABSOLUTE radial defect of the
original mirror pair.  The two cases are `rho` itself when `Re rho>1/2`, or the functional
mirror when `Re rho<1/2`. -/
theorem identifiedRightHalf_re_sub_half_eq_abs_radial
    (R : X.IdentifiedRightHalfRepresentative) :
    (R.rep : ℂ).re - (1 / 2 : ℝ) = |(X.zero : ℂ).re - (1 / 2 : ℝ)| := by
  rcases R.isMemberOrMirror with hrep | hrep
  · rw [hrep]
    have hpos : 0 < (X.zero : ℂ).re - (1 / 2 : ℝ) := by
      have := R.memRightHalf.1.1
      simpa [hrep] using sub_pos.mpr this
    rw [abs_of_pos hpos]
  · rw [hrep, RhGap.reflectConjZero_re]
    have hleft : (X.zero : ℂ).re - (1 / 2 : ℝ) < 0 := by
      have hr := R.memRightHalf.1.1
      rw [hrep, RhGap.reflectConjZero_re] at hr
      linarith
    rw [abs_of_neg hleft]
    ring

/-- Every summand of the strict-right-half radial defect is nonnegative. -/
theorem rightHalfFiniteSummand_nonneg
    {rho : ℂ} (hrho : rho ∈ RhGap.rightHalfPositiveZerosFinset T) :
    0 ≤ (rho.re - (1 / 2 : ℝ)) * (riemannZeta.order rho : ℝ) := by
  have hrhoSet : rho ∈ RhGap.rightHalfPositiveZeros T := by
    simpa [RhGap.rightHalfPositiveZerosFinset] using
      (Set.Finite.mem_toFinset (RhGap.rightHalfPositiveZeros_finite T) (a := rho)).mp hrho
  have hre : 0 ≤ rho.re - (1 / 2 : ℝ) := by linarith [hrhoSet.1.1]
  have hord : 0 ≤ (riemannZeta.order rho : ℝ) := by
    exact_mod_cast le_of_lt (RhGap.rightHalfPositiveZero_order_pos ⟨rho, hrhoSet⟩)
  exact mul_nonneg hre hord

/-- The identified member really occurs in the finite support used by the global defect. -/
theorem identifiedRightHalf_mem_finset
    (R : X.IdentifiedRightHalfRepresentative) :
    (R.rep : ℂ) ∈ RhGap.rightHalfPositiveZerosFinset T := by
  change (R.rep : ℂ) ∈ (RhGap.rightHalfPositiveZeros_finite T).toFinset
  exact (Set.Finite.mem_toFinset (RhGap.rightHalfPositiveZeros_finite T)
    (a := (R.rep : ℂ))).mpr R.memRightHalf

/-- **S4 -> S9 SAME-MEMBER WELD.**

The global right-half defect is at least the contribution of the identified representative of
the SAME off-line pair.  No other zero is discarded by equality; all other terms are only used
through their proved nonnegativity. -/
theorem absRadial_mul_order_le_globalRightHalfDefect
    (R : X.IdentifiedRightHalfRepresentative) :
    |(X.zero : ℂ).re - (1 / 2 : ℝ)| * (riemannZeta.order (R.rep : ℂ) : ℝ)
      ≤ riemannZeta.zeroes_sum (Set.Ioo (1 / 2 : ℝ) 1) (Set.Ioo 0 T)
          (fun rho : ℂ => rho.re - (1 / 2 : ℝ)) := by
  rw [RhGap.rightHalf_weighted_zeroes_sum_eq_finite_sum T]
  have hmem := X.identifiedRightHalf_mem_finset R
  have hsingle :
      ((R.rep : ℂ).re - (1 / 2 : ℝ)) * (riemannZeta.order (R.rep : ℂ) : ℝ)
        ≤ ∑ rho ∈ RhGap.rightHalfPositiveZerosFinset T,
            (rho.re - (1 / 2 : ℝ)) * (riemannZeta.order rho : ℝ) := by
    exact Finset.single_le_sum
      (fun rho hrho => rightHalfFiniteSummand_nonneg (T := T) hrho) hmem
  rw [X.identifiedRightHalf_re_sub_half_eq_abs_radial R] at hsingle
  exact hsingle

/-- The lower-bound term itself is strictly positive under the sole off-line assumption. -/
theorem identifiedRadialContribution_pos
    (R : X.IdentifiedRightHalfRepresentative) :
    0 < |(X.zero : ℂ).re - (1 / 2 : ℝ)| * (riemannZeta.order (R.rep : ℂ) : ℝ) := by
  have hsub : (X.zero : ℂ).re - (1 / 2 : ℝ) ≠ 0 :=
    sub_ne_zero.mpr X.base.discovery.offLine
  have habs : 0 < |(X.zero : ℂ).re - (1 / 2 : ℝ)| :=
    abs_pos.mpr hsub
  have hord : 0 < (riemannZeta.order (R.rep : ℂ) : ℝ) := by
    exact_mod_cast RhGap.rightHalfPositiveZero_order_pos ⟨(R.rep : ℂ), R.memRightHalf⟩
  exact mul_pos habs hord

/-- Consequently the previously global positivity is now explicitly sourced by the same pair. -/
theorem samePairForcesGlobalRightHalfDefect_pos
    (R : X.IdentifiedRightHalfRepresentative) :
    0 < riemannZeta.zeroes_sum (Set.Ioo (1 / 2 : ℝ) 1) (Set.Ioo 0 T)
      (fun rho : ℂ => rho.re - (1 / 2 : ℝ)) :=
  lt_of_lt_of_le (X.identifiedRadialContribution_pos R)
    (X.absRadial_mul_order_le_globalRightHalfDefect R)

#print axioms RhGap.SemanticTransportClosure20260821.FullyAlignedSameEventContext.identifiedRightHalf_re_sub_half_eq_abs_radial
#print axioms RhGap.SemanticTransportClosure20260821.FullyAlignedSameEventContext.absRadial_mul_order_le_globalRightHalfDefect
#print axioms RhGap.SemanticTransportClosure20260821.FullyAlignedSameEventContext.samePairForcesGlobalRightHalfDefect_pos

end FullyAlignedSameEventContext
end RhGap.SemanticTransportClosure20260821
