/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

/-
Copyright (c) 2026 csim-cognitive-labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: csim-cognitive-labs, OpenAI
-/
import RhGapCriterion.SemanticTransportClosure20260821.ActualPartneredTransport
import RhGapCriterion.SemanticTransportClosure20260821.TrueZeroClosure

/-!
# Project / semantic-rebuild bridge — 2026-08-22

The independent semantic rebuild deliberately introduced local definitions of trivial and true
nontrivial zeros.  This file proves that those definitions and the rebuilt radial transport are
not a second semantic universe: they coincide with the actual project zero predicate, mirror,
and localized partnered transport.

No new premise is introduced.  Every theorem below is an equality or definitional-equivalence
bridge between already constructed objects.
-/

open Complex

noncomputable section

namespace RhGap.SemanticTransportClosure20260821

/-- The rebuilt trivial-zero predicate is definitionally the project predicate. -/
theorem isTrivialZero_iff_project (ρ : ℂ) :
    IsTrivialZero ρ ↔ RhGap.IsTrivialZetaZero ρ := by
  rfl

/-- The rebuilt true-nontrivial-zero predicate is definitionally the project predicate. -/
theorem isTrueNontrivialZero_iff_project (ρ : ℂ) :
    IsTrueNontrivialZero ρ ↔ RhGap.IsNontrivialZetaZero ρ := by
  rfl

/-- The generic semantic mirror is exactly the underlying complex point of the project's total
mirror involution on true nontrivial zeros. -/
theorem mirrorPoint_eq_projectMirror
    (ρ : {z : ℂ // RhGap.IsNontrivialZetaZero z}) :
    mirrorPoint (ρ : ℂ) = (RhGap.reflectConjZero ρ : ℂ) := by
  rfl

/-- The radial defect used by the independent algebra is exactly the radial defect stored in
the actual localized partnership. -/
theorem radialDefect_eq_actualPartnershipDefect {T : ℝ}
    (W : RhGap.LocalizedMirrorPairPrimeWeldCase T) :
    radialDefect (W.zero : ℂ) = W.partnership.defect.radial := by
  exact (actualPartneredDefect_eq_zeroRadial W).symm

/-- The `zeroRadialTransport` used by the terminal true-zero layer is exactly the transformed
radial transport extracted from the actual localized project partnership, when evaluated at the
same genuine prime-history scale ratio. -/
theorem zeroRadialTransport_eq_actualPartneredTransport {T : ℝ}
    (W : RhGap.LocalizedMirrorPairPrimeWeldCase T) :
    zeroRadialTransport W.partnership.block.ratio (W.zero : ℂ)
      = actualPartneredRadialTransport W := by
  unfold zeroRadialTransport actualPartneredRadialTransport zeroRadialDefect
  have hd : (W.zero : ℂ).re - 1 / 2 = W.partnership.defect.radial := by
    rw [← W.partnership_zero]
    exact W.partnership.radial_eq.symm
  rw [hd]

/-- Consequently the terminal layer's local naturality proposition and naturality of the actual
partnered carrier are literally the same proposition at the actual selected scale. -/
theorem zeroRadialNaturality_iff_actualPartneredNaturality {T : ℝ}
    (W : RhGap.LocalizedMirrorPairPrimeWeldCase T) :
    NaturalUnderReversal
        (zeroRadialTransport W.partnership.block.ratio (W.zero : ℂ))
      ↔ ActualPartneredNaturality W := by
  rw [zeroRadialTransport_eq_actualPartneredTransport]
  rfl

/-- The actual project zero can be consumed by the independent true-zero terminal API without
changing its mathematical predicate. -/
theorem actualProjectZero_isTrueNontrivialZero {T : ℝ}
    (W : RhGap.LocalizedMirrorPairPrimeWeldCase T) :
    IsTrueNontrivialZero (W.zero : ℂ) := by
  exact (isTrueNontrivialZero_iff_project (W.zero : ℂ)).2 W.zero.property

#print axioms RhGap.SemanticTransportClosure20260821.isTrueNontrivialZero_iff_project
#print axioms RhGap.SemanticTransportClosure20260821.mirrorPoint_eq_projectMirror
#print axioms RhGap.SemanticTransportClosure20260821.zeroRadialTransport_eq_actualPartneredTransport
#print axioms RhGap.SemanticTransportClosure20260821.zeroRadialNaturality_iff_actualPartneredNaturality

end RhGap.SemanticTransportClosure20260821
