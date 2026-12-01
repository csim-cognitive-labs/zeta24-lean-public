/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

/-
Copyright (c) 2026 csim-cognitive-labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: csim-cognitive-labs, OpenAI
-/
import RhGapCriterion.Round26ARRelationalRigidityRecovery
import RhGapCriterion.Round26AVReflectedDifferenceClosedForm
import RhGapCriterion.Round26AWMultiLevelDisturbanceLadder
import RhGapCriterion.Round26BGCorrectivePhaseCandidate
import RhGapCriterion.Round26FDOrientedResidueCarrierWeld
import RhGapCriterion.Round26FDPerronCarrierHolonomy
import RhGapCriterion.Round26FEAccumulatedCarrierResidueRealization
import RhGapCriterion.Round26FHCentralPrimePivotCarrier
import RhGapCriterion.Round26FJSingleLockComposition
import RhGapCriterion.SemanticTransportClosure20260821.MasterSemanticCase

/-!
# Complete discovery semantic spine

This module corrects an important scope error in the active semantic formalisation.
`MasterOffLineSemanticCase.R1ThroughR11` packages the current semantic narrative, but it is NOT
all the rigidity discovered by the programme. In particular it omits the strongest row-sensitive
and true-zero-specific results obtained in AR/AV/AW/BG and the later Perron/Laurent/carrier welds.

The structure below collects, on ONE genuine off-line true zero, the strongest ALREADY-PROVED
facts that must be consumed before declaring that any additional information is required.

No terminal equality, criticality, RH, normality, unitarity, common-factor hypothesis, base
independence, reflected compatibility, or naturality is a field of this object.
-/

open Complex Finset

noncomputable section

namespace RhGap.SemanticTransportClosure20260821

/-- Maximal currently assembled off-line discovery package around a positive-height member. -/
structure CompleteOfflineDiscoveryBundle (T : ℝ) where
  zero : {z : ℂ // RhGap.IsNontrivialZetaZero z}
  zero_mem : zero ∈ RhGap.positiveRepresentatives T
  offLine : (zero : ℂ).re ≠ 1 / 2

  /-- Intrinsic/relational zero grammar, individual row identity and global M^Z=M recovery. -/
  relational : RhGap.RelationalRigidityBundle T zero

  /-- AV: exact reflected Perron difference is eventually strictly increasing on every
  sufficiently large consecutive prime scale. -/
  reflectedDifferenceEventuallyStrict :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      ‖RhGap.reflectedResidueDifference zero (RhGap.p n : ℝ)‖
        < ‖RhGap.reflectedResidueDifference zero (RhGap.p (n + 1) : ℝ)‖

  /-- AV: an actual 2/4 change-family column carries a nonzero row-sensitive defect. -/
  changeFamilyDefect :
    ∃ n : ℕ, 2 ≤ n ∧
      (RhGap.gnat n % 6 = 2 ∨ RhGap.gnat n % 6 = 4) ∧
      RhGap.grammarWeight n 0 ≠ 0 ∧
      RhGap.grammarVoiceStep zero n 0
        ≠ RhGap.grammarVoiceStep (RhGap.reflectConjZero zero) n 0

  /-- AW: the same genuine change-family witness survives every lossless labelled/family/pattern
  view while its family and pattern occur in both histories. -/
  earlyDisturbance : Nonempty (RhGap.EarlyMultiLevelDisturbance zero)

  /-- BG: exact closed-form reflected Perron defect has a strictly positive canonical floor. -/
  reflectedFloorPositive : 0 < RhGap.reflectedFloor zero

  /-- The positive floor controls the exact reflected difference at every prime column. -/
  reflectedFloorAtEveryPrime : ∀ n : ℕ,
    0 < RhGap.reflectedFloor zero * (RhGap.p n : ℝ) ∧
      RhGap.reflectedFloor zero * (RhGap.p n : ℝ)
        ≤ ‖RhGap.reflectedResidueDifference zero (RhGap.p n : ℝ)‖ ^ 2

  /-- FD/FJ: reflection preserves the genuine oriented singular Laurent datum. -/
  commonOrientedSingularDatum :
    RhGap.carrierOrientedResidue (RhGap.reflectConjZero zero)
      = RhGap.carrierOrientedResidue zero

  commonOrientedSingularDatum_ne_zero : RhGap.carrierOrientedResidue zero ≠ 0

  /-- FDPerron: left-base/right-base centered Perron ratio is the direct carrier holonomy. -/
  directPerronCarrierWeld :
    RhGap.centeredPerronResidueSignature zero (RhGap.p 2 : ℝ)
        / RhGap.centeredPerronResidueSignature zero (RhGap.p 4 : ℝ)
      = (RhGap.canonicalCarrier zero).toBlockHolonomy 2 4

  /-- The mirror has the same exact weld to its own reflected carrier holonomy. -/
  reflectedPerronCarrierWeld :
    RhGap.centeredPerronResidueSignature (RhGap.reflectConjZero zero) (RhGap.p 2 : ℝ)
        / RhGap.centeredPerronResidueSignature (RhGap.reflectConjZero zero) (RhGap.p 4 : ℝ)
      = (RhGap.canonicalCarrier (RhGap.reflectConjZero zero)).toBlockHolonomy 2 4

  /-- FJ: the real two-edge return is tau51 then tau15 and reflection acts incidence-wise by
  reciprocal conjugation. -/
  reflectedPivotRelation :
    RhGap.transformOf (RhGap.p 2 % 6) (RhGap.p 3 % 6) = RhGap.Transform6.tau51 ∧
    RhGap.transformOf (RhGap.p 3 % 6) (RhGap.p 4 % 6) = RhGap.Transform6.tau15 ∧
    (RhGap.canonicalCarrier (RhGap.reflectConjZero zero)).toBlockHolonomy 2 4
      = ((starRingEnd ℂ) ((RhGap.canonicalCarrier zero).toBlockHolonomy 2 3))⁻¹
          * ((starRingEnd ℂ) ((RhGap.canonicalCarrier zero).toBlockHolonomy 3 4))⁻¹

/-- Every positive-height off-line true zero carries the whole assembled discovery spine. -/
theorem completeOfflineDiscoveryBundle_exists
    (T : ℝ) (rho : {z : ℂ // RhGap.IsNontrivialZetaZero z})
    (hrho : rho ∈ RhGap.positiveRepresentatives T)
    (hoff : (rho : ℂ).re ≠ 1 / 2) :
    Nonempty (CompleteOfflineDiscoveryBundle T) := by
  have hrel : RhGap.RelationalRigidityBundle T rho :=
    RhGap.relational_rigidity_recovery hrho hoff
  obtain ⟨n, hn, hfam, hw, hstep⟩ := RhGap.change_family_weighted_step_defect_proved hoff
  exact ⟨{
    zero := rho
    zero_mem := hrho
    offLine := hoff
    relational := hrel
    reflectedDifferenceEventuallyStrict := by
      exact RhGap.reflectedDifferenceEventuallyStrictOnPrimes_proved rho hoff
    changeFamilyDefect := ⟨n, hn, hfam, hw, hstep⟩
    earlyDisturbance := RhGap.earlyMultiLevelDisturbance_exists hoff
    reflectedFloorPositive := RhGap.reflectedFloor_pos_of_offline rho hoff
    reflectedFloorAtEveryPrime := fun k =>
      RhGap.reflectedDefect_pos_at_every_prime_column rho hoff k
    commonOrientedSingularDatum := RhGap.carrierOrientedResidue_reflect rho
    commonOrientedSingularDatum_ne_zero := RhGap.carrierOrientedResidue_ne_zero rho
    directPerronCarrierWeld :=
      RhGap.centeredPerronResidueSignature_ratio_eq_carrier_holonomy rho (by norm_num)
    reflectedPerronCarrierWeld :=
      RhGap.centeredPerronResidueSignature_ratio_eq_carrier_holonomy
        (RhGap.reflectConjZero rho) (by norm_num)
    reflectedPivotRelation := RhGap.canonical_tau51_tau15_reflected_blockHolonomy_relation rho
  }⟩

/-- Strong extracted form: every sufficiently large 2/4 column is row-defective. -/
theorem CompleteOfflineDiscoveryBundle.eventual_change_columns_are_defective
    {T : ℝ} (B : CompleteOfflineDiscoveryBundle T) :
    ∃ N : ℕ, 2 ≤ N ∧ ∀ n : ℕ, N ≤ n →
      (RhGap.gnat n % 6 = 2 ∨ RhGap.gnat n % 6 = 4) →
      RhGap.grammarVoiceStep B.zero n 0
        ≠ RhGap.grammarVoiceStep (RhGap.reflectConjZero B.zero) n 0 := by
  obtain ⟨N₀, hN₀⟩ := B.reflectedDifferenceEventuallyStrict
  let N := max N₀ 2
  refine ⟨N, le_max_right _ _, ?_⟩
  intro n hn hfam
  have hn₀ : N₀ ≤ n := le_trans (le_max_left _ _) hn
  have hn2 : 2 ≤ n := le_trans (le_max_right _ _) hn
  have hdef : RhGap.RowContributionDefect B.zero (RhGap.reflectConjZero B.zero) n 0 :=
    RhGap.rowContributionDefect_of_reflectedDifference_norm_lt B.zero n (hN₀ n hn₀)
  have hw : RhGap.grammarWeight n 0 ≠ 0 :=
    RhGap.grammarWeight_ne_zero_of_change_family n hn2 hfam
  exact (RhGap.rowContributionDefect_grammarVoiceStep_iff_of_weight_ne_zero
    B.zero (RhGap.reflectConjZero B.zero) n 0 hw).2 hdef

#print axioms RhGap.SemanticTransportClosure20260821.completeOfflineDiscoveryBundle_exists
#print axioms RhGap.SemanticTransportClosure20260821.CompleteOfflineDiscoveryBundle.eventual_change_columns_are_defective

end RhGap.SemanticTransportClosure20260821
