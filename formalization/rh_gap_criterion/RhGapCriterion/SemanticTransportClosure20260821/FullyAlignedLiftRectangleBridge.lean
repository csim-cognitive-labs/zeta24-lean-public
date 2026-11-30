/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

/-
Copyright (c) 2026 csim-cognitive-labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: csim-cognitive-labs, OpenAI
-/
import RhGapCriterion.SemanticTransportClosure20260821.FullyAlignedMetricInertiaReadout
import RhGapCriterion.Round26CNRightHalfRectangleIdentity

/-!
# Fully aligned integer-lift / argument-principle bridge

This module performs the direct C1 composition required by S15.  Both sides were already
proved from the same true right-half zero support:

* S13: `lift_total - lift_line = 2 W`;
* S14: the unweighted right-half rectangle integral equals `-N'(1/2,T)`;
* S12: the same integer `W` is exactly the natural right-half multiplicity whose real cast is
  `N'(1/2,T)`.

Therefore the lift discrepancy is exactly minus twice the real part of the same argument-
principle rectangle integral.  This is not a new hypothesis and not a terminal cancellation;
it is a lossless identification of two already-existing descriptions of the same off-line pair
count.
-/

open Complex

noncomputable section

namespace RhGap.SemanticTransportClosure20260821

/-- **Exact S13-S14 weld.** The integer lift discrepancy and the right-half argument-principle
rectangle are two exact readouts of the same `W(T)` counter. -/
theorem alignedDiscreteArgumentLift_gap_eq_neg_two_rectangle_re
    (T : ℝ) (n : ℤ) (R : RhGap.RightHalfPaddedRectangle T) :
    ((RhGap.discreteArgumentLift (alignedTotalCountInt T) n
        - RhGap.discreteArgumentLift (alignedLineCountInt T) n : ℤ) : ℝ)
      = -2 *
        (RectangleIntegral' RhGap.negLogDerivRiemannZeta
          R.lowerLeft R.upperRight).re := by
  rw [alignedDiscreteArgumentLift_gap_eq_two_W,
    RhGap.rightHalf_rectangle_argument_principle_identity R]
  unfold alignedOffLinePairCountInt
  norm_num
  rw [alignedRightMultiplicityNat_cast_eq_nprime_half]

namespace FullyAlignedSameEventContext

variable {T : ℝ} (X : FullyAlignedSameEventContext T)

/-- In the actual off-line case, the same bridge is accompanied by the already-proved
integer lower bound.  This theorem does not assert boundary vanishing; it records the exact
sign/magnitude forced by the identified right-half pair. -/
theorem liftRectangleBridge_ge_two
    (I : X.IdentifiedRightHalfRepresentative)
    (n : ℤ) (R : RhGap.RightHalfPaddedRectangle T) :
    (2 : ℝ) ≤
      -2 *
        (RectangleIntegral' RhGap.negLogDerivRiemannZeta
          R.lowerLeft R.upperRight).re := by
  rw [← alignedDiscreteArgumentLift_gap_eq_neg_two_rectangle_re T n R]
  exact_mod_cast X.sameObjectDiscreteArgumentLift_gap_ge_two I n

end FullyAlignedSameEventContext

#print axioms RhGap.SemanticTransportClosure20260821.alignedDiscreteArgumentLift_gap_eq_neg_two_rectangle_re
#print axioms RhGap.SemanticTransportClosure20260821.FullyAlignedSameEventContext.liftRectangleBridge_ge_two

end RhGap.SemanticTransportClosure20260821
