/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

/-
Copyright (c) 2026 csim-cognitive-labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: csim-cognitive-labs, OpenAI
-/
import RhGapCriterion.SemanticTransportClosure20260821.FullyAlignedSameEventContext
import RhGapCriterion.Round27DLocalizedPartnership
import RhGapCriterion.Round26FRFiberedCanonicalPartnership

/-!
# Final same-object first-return closure object

This module removes the former terminal hypothesis
`FirstReturnMemberSensitiveFidelity` from the active architecture.

The object that had been treated as "missing" is not a new proposition.  It is the already
constructed same-object partnership, first isolated on 2026-08-19 as
`FiberedCanonicalZeroPrimePartnership` and then strengthened, on the same semantic line, as
`CanonicalLocalizedZeroPrimePartnership`.

The fully-aligned first-return context already contains that strengthened object as
`X.partnership`.

Semantic content of the existing object, with no new premise:

* the genuine zero `X.zero` and its genuine functional mirror;
* one common height fiber;
* the canonical zero source and the complete localized capture;
* the same real first-return prime block `X.block`;
* `M^Z = M` on that same capture and same block;
* the canonical grammar projections of that same `primeSide`;
* the direct and reflected canonical carriers;
* the two radial readings of the same height fiber;
* the oriented transport reconstructed from those two carriers;
* the exact grammatical return on the real first-return block;
* the already-certified off-line non-return of the same member on that same block.

No new scientific condition, no new socket and no replacement witness are introduced here.
This file is therefore a same-object replacement certificate, not a conditional RH theorem.
-/

open Complex Finset

noncomputable section

namespace RhGap.SemanticTransportClosure20260821

namespace FullyAlignedSameEventContext

variable {T : ℝ} (X : FullyAlignedSameEventContext T)

/-- The final object is literally the localized partnership already stored in `X`. -/
theorem finalObject_zero : X.partnership.zero = X.zero :=
  X.partnership_zero

/-- The final object uses literally the same first-return block. -/
theorem finalObject_block : X.partnership.block = X.block :=
  X.partnership_block

/-- The same complete capture reads the canonical prime grammar `M`. -/
theorem finalObject_primeSide_eq_M :
    X.partnership.capture.primeSide
      = RhGap.completeGrammarBlockOf RhGap.piCount RhGap.p RhGap.gnat
          X.block.pStart X.block.pLen :=
  X.capture_primeSide_eq_M

/-- The same complete capture simultaneously reads the zero-reconstructed grammar `M^Z`. -/
theorem finalObject_primeSide_eq_MZ :
    X.partnership.capture.primeSide
      = RhGap.completeGrammarBlockOf RhGap.zerosPrimeCount RhGap.zerosPrimePosition
          RhGap.zerosPrimeGap X.block.pStart X.block.pLen :=
  X.capture_primeSide_eq_MZ

/-- The genuine member is present in the complete zero capture of the final object. -/
theorem finalObject_zero_mem_capture :
    (X.zero : ℂ) ∈ X.partnership.capture.zeroSide.members :=
  X.zero_mem_capture

/-- Its genuine mirror is present in the same complete zero capture. -/
theorem finalObject_mirror_mem_capture :
    (X.mirror : ℂ) ∈ X.partnership.capture.zeroSide.members :=
  X.mirror_mem_capture

/-- The direct branch is the canonical carrier of the member of this partnership. -/
theorem finalObject_directCarrier :
    X.partnership.directCarrier = RhGap.canonicalCarrier X.partnership.context.zero :=
  X.partnership.directCarrier_eq

/-- The reflected branch is the canonical carrier of the mirror of the same defect. -/
theorem finalObject_reflectedCarrier :
    X.partnership.reflectedCarrier = RhGap.canonicalCarrier X.partnership.defect.mirror :=
  X.partnership.reflectedCarrier_eq

/-- The direct radial reading belongs to the partnership's own common height fiber. -/
theorem finalObject_directFiber :
    X.partnership.directFiber
      = RhGap.PrimeHeightCrossPairFiber
          (X.partnership.context.zero : ℂ).im
          (X.partnership.context.zero : ℂ).re :=
  X.partnership.directFiber_eq

/-- The reflected radial reading belongs to the same height fiber, at the reflected position. -/
theorem finalObject_reflectedFiber :
    X.partnership.reflectedFiber
      = RhGap.PrimeHeightCrossPairFiber
          (X.partnership.context.zero : ℂ).im
          (1 - (X.partnership.context.zero : ℂ).re) :=
  X.partnership.reflectedFiber_eq

/-- The final object's selected block is an exact grammatical return. -/
theorem finalObject_grammaticalReturn :
    (∏ n ∈ Finset.Ico X.partnership.block.pStart X.partnership.block.pEnd,
        (1 - 2 * RhGap.cross n)) = 1 := by
  simpa only [X.partnership_block] using X.grammaticalReturn

/-- The off-line consequence remains attached to the same member and the same return. -/
theorem finalObject_offLine_memberDoesNotReturn :
    ‖RhGap.trueZeroCarrier X.zero X.finish‖
      ≠ ‖RhGap.trueZeroCarrier X.zero X.start‖ :=
  X.liftedMemberDoesNotReturn

/-- One theorem records the exact core identity of the final object, with no hypothesis. -/
theorem finalObject_sameObject_certificate :
    X.partnership.zero = X.zero
      ∧ X.partnership.block = X.block
      ∧ X.partnership.capture.primeSide
          = RhGap.completeGrammarBlockOf RhGap.piCount RhGap.p RhGap.gnat
              X.block.pStart X.block.pLen
      ∧ X.partnership.capture.primeSide
          = RhGap.completeGrammarBlockOf RhGap.zerosPrimeCount RhGap.zerosPrimePosition
              RhGap.zerosPrimeGap X.block.pStart X.block.pLen
      ∧ (X.zero : ℂ) ∈ X.partnership.capture.zeroSide.members
      ∧ (X.mirror : ℂ) ∈ X.partnership.capture.zeroSide.members :=
  ⟨X.finalObject_zero, X.finalObject_block,
    X.finalObject_primeSide_eq_M, X.finalObject_primeSide_eq_MZ,
    X.finalObject_zero_mem_capture, X.finalObject_mirror_mem_capture⟩

end FullyAlignedSameEventContext

/-- A positive-height off-line true zero produces the fully-aligned context containing the
existing localized same-object partnership. -/
theorem positive_offLine_zero_gives_fullyAligned_case
    (rho : {z : ℂ // RhGap.IsNontrivialZetaZero z})
    (hpos : 0 < (rho : ℂ).im)
    (hoff : (rho : ℂ).re ≠ 1 / 2) :
    ∃ T : ℝ, Nonempty (FullyAlignedSameEventContext T) := by
  let T : ℝ := |(rho : ℂ).im| + 1
  have hheight : |(rho : ℂ).im| < T := by
    dsimp [T]
    linarith
  have hmem : rho ∈ RhGap.positiveRepresentatives T := by
    unfold RhGap.positiveRepresentatives
    rw [Finset.mem_filter, RhGap.mem_heightConstellation]
    exact ⟨hheight, hpos⟩
  exact ⟨T, fullyAlignedSameEventContext_exists T rho hmem hoff⟩

/-- A negative-height off-line true zero is moved by conjugation without changing its real
coordinate, and therefore produces the same kind of final same-object context. -/
theorem negative_offLine_zero_gives_fullyAligned_case
    (rho : {z : ℂ // RhGap.IsNontrivialZetaZero z})
    (hneg : (rho : ℂ).im < 0)
    (hoff : (rho : ℂ).re ≠ 1 / 2) :
    ∃ T : ℝ, Nonempty (FullyAlignedSameEventContext T) := by
  let rhoc : {z : ℂ // RhGap.IsNontrivialZetaZero z} := RhGap.conjugateMate rho
  have hposc : 0 < (rhoc : ℂ).im := by
    dsimp [rhoc]
    rw [RhGap.conjugateMate_coe]
    simp only [Complex.conj_im]
    exact neg_pos.mpr hneg
  have hoffc : (rhoc : ℂ).re ≠ 1 / 2 := by
    intro hc
    apply hoff
    dsimp [rhoc] at hc
    rw [RhGap.conjugateMate_coe] at hc
    simpa using hc
  exact positive_offLine_zero_gives_fullyAligned_case rhoc hposc hoffc

/-- Every genuine off-line nontrivial zero yields a fully-aligned context containing the final
same-object partnership.  No terminal fidelity hypothesis occurs in the statement. -/
theorem offLine_zero_gives_fullyAligned_case
    (rho : {z : ℂ // RhGap.IsNontrivialZetaZero z})
    (hoff : (rho : ℂ).re ≠ 1 / 2) :
    ∃ T : ℝ, Nonempty (FullyAlignedSameEventContext T) := by
  have him : (rho : ℂ).im ≠ 0 := RhGap.nontrivial_zeta_zero_im_ne_zero rho.property
  rcases lt_or_gt_of_ne him with hneg | hpos
  · exact negative_offLine_zero_gives_fullyAligned_case rho hneg hoff
  · exact positive_offLine_zero_gives_fullyAligned_case rho hpos hoff

#print axioms RhGap.SemanticTransportClosure20260821.FullyAlignedSameEventContext.finalObject_zero
#print axioms RhGap.SemanticTransportClosure20260821.FullyAlignedSameEventContext.finalObject_block
#print axioms RhGap.SemanticTransportClosure20260821.FullyAlignedSameEventContext.finalObject_primeSide_eq_M
#print axioms RhGap.SemanticTransportClosure20260821.FullyAlignedSameEventContext.finalObject_primeSide_eq_MZ
#print axioms RhGap.SemanticTransportClosure20260821.FullyAlignedSameEventContext.finalObject_directFiber
#print axioms RhGap.SemanticTransportClosure20260821.FullyAlignedSameEventContext.finalObject_reflectedFiber
#print axioms RhGap.SemanticTransportClosure20260821.FullyAlignedSameEventContext.finalObject_grammaticalReturn
#print axioms RhGap.SemanticTransportClosure20260821.FullyAlignedSameEventContext.finalObject_offLine_memberDoesNotReturn
#print axioms RhGap.SemanticTransportClosure20260821.FullyAlignedSameEventContext.finalObject_sameObject_certificate
#print axioms RhGap.SemanticTransportClosure20260821.positive_offLine_zero_gives_fullyAligned_case
#print axioms RhGap.SemanticTransportClosure20260821.negative_offLine_zero_gives_fullyAligned_case
#print axioms RhGap.SemanticTransportClosure20260821.offLine_zero_gives_fullyAligned_case

end RhGap.SemanticTransportClosure20260821
