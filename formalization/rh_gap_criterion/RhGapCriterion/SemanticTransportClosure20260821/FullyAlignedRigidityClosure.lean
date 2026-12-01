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
import RhGapCriterion.Round27GSemanticAlignmentRepair

/-!
# Fully aligned rigidity closure

This file does not add a terminal law.  It re-instantiates the strongest previously discovered
rigidities on the single event selected by `FullyAlignedSameEventContext`.

The purpose is semantic fidelity: a theorem used in the final contradiction must not silently
switch to another change-family witness, another prime block, another mirror pair, or another
zero capture merely because an existential theorem makes that convenient.
-/

open Complex Finset BigOperators

noncomputable section

namespace RhGap.SemanticTransportClosure20260821
namespace FullyAlignedSameEventContext

variable {T : ℝ} (X : FullyAlignedSameEventContext T)

/-- AR and the full relational/grammar recovery are literally attached to this same zero. -/
theorem relationalRigidities : RhGap.RelationalRigidityBundle T X.zero :=
  X.base.discovery.relational

/-- AW rebuilt at the ACTUAL synchronized start, rather than reusing an unrelated existential
witness stored in the older discovery bundle. -/
def startEarlyMultiLevelDisturbance : RhGap.EarlyMultiLevelDisturbance X.zero := by
  have hfamily := RhGap.canonical_family_occurs_in_both_histories X.start
  refine {
    primeIndex := X.start
    primeIndex_ge_two := X.start_ge_two
    changeFamily := X.startChangeFamily
    weight_ne_zero := X.startGrammarWeight_ne_zero
    weightedStepDefect := X.startGrammarVoiceDefect
    everyLabelledWindowDefect := ?_
    everyFamilyMaskedWindowDefect := ?_
    everyPatternMaskedWindowDefect := ?_
    familyOccursPrime := hfamily.1
    familyOccursReconstructed := hfamily.2
    patternOccursPrime := ?_
    patternOccursReconstructed := ?_
  }
  · intro K hK
    exact RhGap.weightedRowWindow_ne_of_zero_step_ne
      X.zero X.mirror X.start K hK X.startGrammarVoiceDefect
  · intro K hK
    exact RhGap.canonicalFamilyMaskedWindow_ne_of_zero_step_ne
      X.zero X.mirror X.start K hK X.startGrammarVoiceDefect
  · intro w K hK
    exact RhGap.canonicalPatternMaskedWindow_ne_of_zero_step_ne
      X.zero X.mirror X.start K w hK X.startGrammarVoiceDefect
  · intro w
    exact (RhGap.canonical_pattern_occurs_in_both_histories X.start w).1
  · intro w
    exact (RhGap.canonical_pattern_occurs_in_both_histories X.start w).2

/-- BG's positive floor bounds BOTH opposite change edges in the same first return. -/
theorem endpointReflectedFloorBounds :
    (0 < RhGap.reflectedFloor X.zero * (RhGap.p X.start : ℝ)
      ∧ RhGap.reflectedFloor X.zero * (RhGap.p X.start : ℝ)
        ≤ ‖RhGap.reflectedResidueDifference X.zero (RhGap.p X.start : ℝ)‖ ^ 2)
      ∧
    (0 < RhGap.reflectedFloor X.zero * (RhGap.p X.last : ℝ)
      ∧ RhGap.reflectedFloor X.zero * (RhGap.p X.last : ℝ)
        ≤ ‖RhGap.reflectedResidueDifference X.zero (RhGap.p X.last : ℝ)‖ ^ 2) :=
  ⟨X.base.discovery.reflectedFloorAtEveryPrime X.start,
    X.base.discovery.reflectedFloorAtEveryPrime X.last⟩

/-- The reflected pair shares the exact same nonzero oriented Laurent singular datum. -/
theorem commonOrientedSingularDatum :
    RhGap.carrierOrientedResidue X.mirror = RhGap.carrierOrientedResidue X.zero :=
  X.base.discovery.commonOrientedSingularDatum

theorem commonOrientedSingularDatum_ne_zero : RhGap.carrierOrientedResidue X.zero ≠ 0 :=
  X.base.discovery.commonOrientedSingularDatum_ne_zero

/-- Prime -> zero determination is attached to the same global partnership as zero -> prime
reconstruction.  This restores explicit bidirectionality without rank matching. -/
theorem prime_history_determines_same_zero_source
    (F : ℂ → ℂ) (hF : RhGap.IsPrimeDeterminedZetaContinuation F) :
    RhGap.primeDeterminedZeroSource F = X.partnership.global.source :=
  X.partnership.global.prime_history_determines_zero_source F hF

/-- Zero -> prime reconstruction on the exact first-return block. -/
theorem reconstructs_same_prime_block :
    RhGap.encodeZeroGrammar X.partnership.global.source X.block.pStart X.block.pLen
      = RhGap.completeGrammarBlockOf RhGap.piCount RhGap.p RhGap.gnat
          X.block.pStart X.block.pLen :=
  X.partnership.global.reconstructs_prime_history X.block.pStart X.block.pLen

/-- `M^Z=M` on the exact first-return block. -/
theorem MZ_eq_M_same_prime_block :
    RhGap.encodeZeroGrammar X.partnership.global.source X.block.pStart X.block.pLen
      = RhGap.completeGrammarBlockOf RhGap.zerosPrimeCount RhGap.zerosPrimePosition
          RhGap.zerosPrimeGap X.block.pStart X.block.pLen :=
  X.partnership.global.MZ_eq_M X.block.pStart X.block.pLen

/-- Every interior state of the FIRST return is the primitive state opposite to `start`.
The statement is kept at the exact residue level; it says nothing about zero/prime ranks. -/
theorem interiorPrimeResidue_ne_start
    {j : ℕ} (hstart : X.start < j) (hfinish : j < X.finish) :
    RhGap.p j % 6 ≠ RhGap.p X.start % 6 :=
  X.firstReturnMinimal j hstart hfinish

/-- Stronger two-state reading: every strict interior state has the opposite grammar sign. -/
theorem interiorSigma_eq_neg_start
    {j : ℕ} (hstart : X.start < j) (hfinish : j < X.finish) :
    RhGap.sigma j = - RhGap.sigma X.start := by
  have hj2 : 2 ≤ j := le_trans X.start_ge_two hstart.le
  have hs := RhGap.prime_mod6_state X.start_ge_two
  have hj := RhGap.prime_mod6_state hj2
  have hne := X.interiorPrimeResidue_ne_start hstart hfinish
  rcases hs with hs1 | hs5 <;> rcases hj with hj1 | hj5
  · exfalso; apply hne; omega
  · norm_num [RhGap.sigma, RhGap.phi, RhGap.grammarPotentialV2, hs1, hj5]
  · norm_num [RhGap.sigma, RhGap.phi, RhGap.grammarPotentialV2, hs5, hj1]
  · exfalso; apply hne; omega

/-- The FIRST return has exactly the two opposite oriented change edges: `tau15` at one end
and `tau51` at the other.  Maintains may occur in the interior, but no earlier return does. -/
theorem oppositeEndpointOrientations :
    (RhGap.transformOf (RhGap.p X.start % 6) (RhGap.p (X.start + 1) % 6)
          = RhGap.Transform6.tau15
      ∧ RhGap.transformOf (RhGap.p X.last % 6) (RhGap.p X.finish % 6)
          = RhGap.Transform6.tau51)
    ∨
    (RhGap.transformOf (RhGap.p X.start % 6) (RhGap.p (X.start + 1) % 6)
          = RhGap.Transform6.tau51
      ∧ RhGap.transformOf (RhGap.p X.last % 6) (RhGap.p X.finish % 6)
          = RhGap.Transform6.tau15) := by
  obtain ⟨_h0s, h2s, h4s⟩ := RhGap.class_projection_complete X.start_ge_two
  obtain ⟨_h0l, h2l, h4l⟩ := RhGap.class_projection_complete X.last_ge_two
  rcases X.startChangeFamily with hstart2 | hstart4
  · have hs := h2s.mp hstart2
    have hfinish : RhGap.p X.finish % 6 = 5 := by
      rw [X.endpointPrimeResidue, hs.1]
    have hlast : RhGap.p X.last % 6 = 1 := by
      rcases RhGap.prime_mod6_state X.last_ge_two with hl1 | hl5
      · exact hl1
      · exfalso; apply X.lastPrimeResidue_ne_finish; omega
    right
    constructor
    · simp [RhGap.transformOf, hs.1, hs.2]
    · simp [RhGap.transformOf, hlast, hfinish]
  · have hs := h4s.mp hstart4
    have hfinish : RhGap.p X.finish % 6 = 1 := by
      rw [X.endpointPrimeResidue, hs.1]
    have hlast : RhGap.p X.last % 6 = 5 := by
      rcases RhGap.prime_mod6_state X.last_ge_two with hl1 | hl5
      · exfalso; apply X.lastPrimeResidue_ne_finish; omega
      · exact hl5
    left
    constructor
    · simp [RhGap.transformOf, hs.1, hs.2]
    · simp [RhGap.transformOf, hlast, hfinish]

/-- Both endpoint orientations remain row-defective and H3-visible.  This is the exact
same-event pair that a future contradiction must consume. -/
theorem oppositeEndpointDefectPackage :
    (RhGap.RowContributionDefect X.zero X.mirror X.start 0
      ∧ RhGap.RowContributionDefect X.zero X.mirror X.last 0)
      ∧
    (RhGap.constellationOrderedRowPrefixStep T X.start 0 X.base.ordered.zeroIndex
      ≠ RhGap.constellationOrderedRowPrefixStep T X.start 0 X.base.ordered.mirrorIndex)
      ∧
    (RhGap.constellationOrderedRowPrefixStep T X.last 0 X.base.ordered.zeroIndex
      ≠ RhGap.constellationOrderedRowPrefixStep T X.last 0 X.base.ordered.mirrorIndex) :=
  ⟨X.endpointRowDefects, X.firstPrefixDefect, X.lastPrefixDefect⟩

/-- Compact bundle of the load-bearing semantic rigidities now aligned on one event.  It is a
projection theorem, not a new hypothesis type. -/
theorem fullyAlignedLoadBearingFacts :
    RhGap.RelationalRigidityBundle T X.zero
      ∧ Nonempty (RhGap.EarlyMultiLevelDisturbance X.zero)
      ∧ (RhGap.gnat X.start % 6 = 2 ∨ RhGap.gnat X.start % 6 = 4)
      ∧ (RhGap.gnat X.last % 6 = 2 ∨ RhGap.gnat X.last % 6 = 4)
      ∧ RhGap.RowContributionDefect X.zero X.mirror X.start 0
      ∧ RhGap.RowContributionDefect X.zero X.mirror X.last 0
      ∧ (∏ n ∈ Finset.Ico X.block.pStart X.block.pEnd, (1 - 2 * RhGap.cross n)) = 1
      ∧ ((X.zero : ℂ) ∈ X.partnership.capture.zeroSide.members)
      ∧ ((X.mirror : ℂ) ∈ X.partnership.capture.zeroSide.members)
      ∧ (RhGap.carrierOrientedResidue X.mirror = RhGap.carrierOrientedResidue X.zero)
      ∧ RhGap.carrierOrientedResidue X.zero ≠ 0 := by
  exact ⟨X.relationalRigidities, ⟨X.startEarlyMultiLevelDisturbance⟩,
    X.startChangeFamily, X.lastChangeFamily, X.startRowDefect, X.lastRowDefect,
    X.grammaticalReturn, X.zero_mem_capture, X.mirror_mem_capture,
    X.commonOrientedSingularDatum, X.commonOrientedSingularDatum_ne_zero⟩

#print axioms RhGap.SemanticTransportClosure20260821.FullyAlignedSameEventContext.startEarlyMultiLevelDisturbance
#print axioms RhGap.SemanticTransportClosure20260821.FullyAlignedSameEventContext.endpointReflectedFloorBounds
#print axioms RhGap.SemanticTransportClosure20260821.FullyAlignedSameEventContext.prime_history_determines_same_zero_source
#print axioms RhGap.SemanticTransportClosure20260821.FullyAlignedSameEventContext.interiorSigma_eq_neg_start
#print axioms RhGap.SemanticTransportClosure20260821.FullyAlignedSameEventContext.oppositeEndpointOrientations
#print axioms RhGap.SemanticTransportClosure20260821.FullyAlignedSameEventContext.fullyAlignedLoadBearingFacts

end FullyAlignedSameEventContext
end RhGap.SemanticTransportClosure20260821
