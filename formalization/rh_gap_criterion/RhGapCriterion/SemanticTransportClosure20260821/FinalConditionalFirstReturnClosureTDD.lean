/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

/-
Copyright (c) 2026 csim-cognitive-labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: csim-cognitive-labs, OpenAI
-/
import RhGapCriterion.SemanticTransportClosure20260821.FinalConditionalFirstReturnClosure

/-!
# TDD — final same-object partnership replacement

The former terminal proposition `FirstReturnMemberSensitiveFidelity` is no longer part of the
active TDD.  The test target is the already existing localized same-object partnership carried
by every `FullyAlignedSameEventContext` as `X.partnership`.

No new mathematical hypothesis is introduced.
-/

open Complex Finset

noncomputable section

namespace RhGap.SemanticTransportClosure20260821.FinalConditionalFirstReturnClosureTDD

/-! ## T1 — the final object is literally the partnership already stored in the context -/

example {T : ℝ} (X : FullyAlignedSameEventContext T) :
    X.partnership.zero = X.zero :=
  X.finalObject_zero

example {T : ℝ} (X : FullyAlignedSameEventContext T) :
    X.partnership.block = X.block :=
  X.finalObject_block

/-! ## T2 — the same capture is simultaneously `M` and `M^Z` -/

example {T : ℝ} (X : FullyAlignedSameEventContext T) :
    X.partnership.capture.primeSide
      = RhGap.completeGrammarBlockOf RhGap.piCount RhGap.p RhGap.gnat
          X.block.pStart X.block.pLen :=
  X.finalObject_primeSide_eq_M

example {T : ℝ} (X : FullyAlignedSameEventContext T) :
    X.partnership.capture.primeSide
      = RhGap.completeGrammarBlockOf RhGap.zerosPrimeCount RhGap.zerosPrimePosition
          RhGap.zerosPrimeGap X.block.pStart X.block.pLen :=
  X.finalObject_primeSide_eq_MZ

/-! ## T3 — the true member and its mirror are in the same full capture -/

example {T : ℝ} (X : FullyAlignedSameEventContext T) :
    (X.zero : ℂ) ∈ X.partnership.capture.zeroSide.members :=
  X.finalObject_zero_mem_capture

example {T : ℝ} (X : FullyAlignedSameEventContext T) :
    (X.mirror : ℂ) ∈ X.partnership.capture.zeroSide.members :=
  X.finalObject_mirror_mem_capture

/-! ## T4 — the same object contains the two canonical carriers -/

example {T : ℝ} (X : FullyAlignedSameEventContext T) :
    X.partnership.directCarrier = RhGap.canonicalCarrier X.partnership.context.zero :=
  X.finalObject_directCarrier

example {T : ℝ} (X : FullyAlignedSameEventContext T) :
    X.partnership.reflectedCarrier = RhGap.canonicalCarrier X.partnership.defect.mirror :=
  X.finalObject_reflectedCarrier

/-! ## T5 — and the two readings of one common height fiber -/

example {T : ℝ} (X : FullyAlignedSameEventContext T) :
    X.partnership.directFiber
      = RhGap.PrimeHeightCrossPairFiber
          (X.partnership.context.zero : ℂ).im
          (X.partnership.context.zero : ℂ).re :=
  X.finalObject_directFiber

example {T : ℝ} (X : FullyAlignedSameEventContext T) :
    X.partnership.reflectedFiber
      = RhGap.PrimeHeightCrossPairFiber
          (X.partnership.context.zero : ℂ).im
          (1 - (X.partnership.context.zero : ℂ).re) :=
  X.finalObject_reflectedFiber

/-! ## T6 — the selected real block is an exact grammatical return -/

example {T : ℝ} (X : FullyAlignedSameEventContext T) :
    (∏ n ∈ Finset.Ico X.partnership.block.pStart X.partnership.block.pEnd,
        (1 - 2 * RhGap.cross n)) = 1 :=
  X.finalObject_grammaticalReturn

/-! ## T7 — the off-line consequence remains on the same member and same return -/

example {T : ℝ} (X : FullyAlignedSameEventContext T) :
    ‖RhGap.trueZeroCarrier X.zero X.finish‖
      ≠ ‖RhGap.trueZeroCarrier X.zero X.start‖ :=
  X.finalObject_offLine_memberDoesNotReturn

/-! ## T8 — one theorem certifies the core same-object weld, unconditionally -/

example {T : ℝ} (X : FullyAlignedSameEventContext T) :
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
  X.finalObject_sameObject_certificate

/-! ## T9 — every genuine off-line zero produces this fully-aligned object -/

example
    (rho : {z : ℂ // RhGap.IsNontrivialZetaZero z})
    (hoff : (rho : ℂ).re ≠ 1 / 2) :
    ∃ T : ℝ, Nonempty (FullyAlignedSameEventContext T) :=
  offLine_zero_gives_fullyAligned_case rho hoff

/-! ## T10 — endpoint identity remains literal -/

example {T : ℝ} (X : FullyAlignedSameEventContext T) : X.block.pStart = X.start := by
  exact X.block_start

example {T : ℝ} (X : FullyAlignedSameEventContext T) : X.block.pEnd = X.finish := by
  exact X.block_end

#print axioms RhGap.SemanticTransportClosure20260821.FullyAlignedSameEventContext.finalObject_sameObject_certificate
#print axioms RhGap.SemanticTransportClosure20260821.FullyAlignedSameEventContext.finalObject_grammaticalReturn
#print axioms RhGap.SemanticTransportClosure20260821.FullyAlignedSameEventContext.finalObject_offLine_memberDoesNotReturn
#print axioms RhGap.SemanticTransportClosure20260821.offLine_zero_gives_fullyAligned_case

end RhGap.SemanticTransportClosure20260821.FinalConditionalFirstReturnClosureTDD
