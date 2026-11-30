/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

/-
Copyright (c) 2026 csim-cognitive-labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: csim-cognitive-labs, OpenAI
-/
import RhGapCriterion.SemanticTransportClosure20260821.TransformedReturnAlgebra

/-!
# Countermodel for the non-discriminating cumulative rigidities

This file formalizes the exact semantic correction discovered in the rebuild: transporting the
grammar, reciprocal mirror deformation, exact return, and reversal covariance can all hold
simultaneously with a nonzero radial defect.

Therefore no proof may derive RH from those properties alone.  An independent naturality/fixed
symmetry statement is genuinely stronger.
-/

noncomputable section

namespace RhGap.SemanticTransportClosure20260821

/-- The cumulative algebraic rigidities that are known to survive off the critical line. -/
def KnownReturnRigidities (R d : ℝ) : Prop :=
  returnProduct (radialTransport R d) = 1 ∧
  reverse (radialTransport R d) = radialTransport R (-d) ∧
  reverse (reverse (radialTransport R d)) = radialTransport R d

/-- All known return/covariance rigidities hold for every defect. -/
theorem knownReturnRigidities_hold {R d : ℝ} (hR : 0 < R) :
    KnownReturnRigidities R d := by
  refine ⟨radial_returnProduct_eq_one hR, reverse_radialTransport R d, ?_⟩
  simp

/-- Explicit off-critical countermodel: at `d=1`, all known return rigidities hold but
naturality fails for every genuine ratio `R>1`. -/
theorem knownRigidities_admit_nonzero_defect {R : ℝ} (hR : 1 < R) :
    KnownReturnRigidities R 1 ∧
    (1 : ℝ) ≠ 0 ∧
    ¬ NaturalUnderReversal (radialTransport R 1) := by
  refine ⟨knownReturnRigidities_hold (lt_trans zero_lt_one hR), one_ne_zero, ?_⟩
  intro hnat
  have hzero := (radial_naturality_iff_defect_zero hR).mp hnat
  norm_num at hzero

/-- Hence the implication from the already-known return rigidities to naturality is false. -/
theorem knownReturnRigidities_do_not_force_naturality {R : ℝ} (hR : 1 < R) :
    ¬ (∀ d : ℝ, KnownReturnRigidities R d →
      NaturalUnderReversal (radialTransport R d)) := by
  intro H
  have hknown := knownReturnRigidities_hold (R := R) (d := 1) (lt_trans zero_lt_one hR)
  have hnat := H 1 hknown
  exact (knownRigidities_admit_nonzero_defect hR).2.2 hnat

#print axioms RhGap.SemanticTransportClosure20260821.knownReturnRigidities_hold
#print axioms RhGap.SemanticTransportClosure20260821.knownRigidities_admit_nonzero_defect
#print axioms RhGap.SemanticTransportClosure20260821.knownReturnRigidities_do_not_force_naturality

end RhGap.SemanticTransportClosure20260821
