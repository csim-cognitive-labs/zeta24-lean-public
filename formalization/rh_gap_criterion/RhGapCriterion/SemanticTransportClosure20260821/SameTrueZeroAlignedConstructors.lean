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

/-!
# Same-true-zero constructors

Several historical existence theorems return `Nonempty (...)`.  Their implementations actually
use the supplied true zero verbatim, but the result type forgets that equality.  That loss is
harmless for existence, but harmful for a terminal SAME-OBJECT composition.

This file gives canonical constructors rather than adding another assumption.  Every object is
built by the same already-proved ingredients, with the supplied `rho` definitionally retained
through discovery, ordered rows, first return, carrier, right-half witness and full capture.
-/

open Complex Finset

noncomputable section

namespace RhGap.SemanticTransportClosure20260821

/-- Canonical complete-discovery bundle which definitionally retains the supplied true zero. -/
noncomputable def completeOfflineDiscoveryBundleOf
    (T : ℝ) (rho : {z : ℂ // RhGap.IsNontrivialZetaZero z})
    (hrho : rho ∈ RhGap.positiveRepresentatives T)
    (hoff : (rho : ℂ).re ≠ 1 / 2) :
    CompleteOfflineDiscoveryBundle T := by
  have hrel : RhGap.RelationalRigidityBundle T rho :=
    RhGap.relational_rigidity_recovery hrho hoff
  let hchange := RhGap.change_family_weighted_step_defect_proved hoff
  let n := Classical.choose hchange
  have hn : 2 ≤ n := (Classical.choose_spec hchange).1
  have hfam : RhGap.gnat n % 6 = 2 ∨ RhGap.gnat n % 6 = 4 :=
    (Classical.choose_spec hchange).2.1
  have hw : RhGap.grammarWeight n 0 ≠ 0 :=
    (Classical.choose_spec hchange).2.2.1
  have hstep :
      RhGap.grammarVoiceStep rho n 0 ≠
        RhGap.grammarVoiceStep (RhGap.reflectConjZero rho) n 0 :=
    (Classical.choose_spec hchange).2.2.2
  exact {
    zero := rho
    zero_mem := hrho
    offLine := hoff
    relational := hrel
    reflectedDifferenceEventuallyStrict :=
      RhGap.reflectedDifferenceEventuallyStrictOnPrimes_proved rho hoff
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
  }

@[simp] theorem completeOfflineDiscoveryBundleOf_zero
    (T : ℝ) (rho : {z : ℂ // RhGap.IsNontrivialZetaZero z})
    (hrho : rho ∈ RhGap.positiveRepresentatives T)
    (hoff : (rho : ℂ).re ≠ 1 / 2) :
    (completeOfflineDiscoveryBundleOf T rho hrho hoff).zero = rho := rfl

/-- Canonical exhaustive context on exactly the same supplied zero. -/
noncomputable def exhaustiveSameObjectOfflineContextOf
    (T : ℝ) (rho : {z : ℂ // RhGap.IsNontrivialZetaZero z})
    (hrho : rho ∈ RhGap.positiveRepresentatives T)
    (hoff : (rho : ℂ).re ≠ 1 / 2) :
    ExhaustiveSameObjectOfflineContext T := by
  let D := completeOfflineDiscoveryBundleOf T rho hrho hoff
  have hpos : 0 < (rho : ℂ).im := by
    have hm := hrho
    unfold RhGap.positiveRepresentatives at hm
    rw [Finset.mem_filter] at hm
    exact hm.2
  have hheight : |(rho : ℂ).im| < T :=
    RhGap.positiveRepresentative_height_lt hrho
  let W := Classical.choice (RhGap.orderedPositiveMirrorPairWitness_exists rho hpos hheight)
  let A := Classical.choice (defectAnchoredReturnData_exists rho hrho hoff)
  have himT : (rho : ℂ).im < T := lt_of_le_of_lt (le_abs_self _) hheight
  let RZ := Classical.choice (RhGap.offline_positive_zero_yields_rightHalf
    rho.property hpos himT hoff)
  exact {
    discovery := D
    ordered := W
    anchoredReturn := A
    rightHalfWitness := RZ
  }

@[simp] theorem exhaustiveSameObjectOfflineContextOf_zero
    (T : ℝ) (rho : {z : ℂ // RhGap.IsNontrivialZetaZero z})
    (hrho : rho ∈ RhGap.positiveRepresentatives T)
    (hoff : (rho : ℂ).re ≠ 1 / 2) :
    (exhaustiveSameObjectOfflineContextOf T rho hrho hoff).discovery.zero = rho := rfl

/-- Fully synchronized first-return context which definitionally keeps `rho` as its zero. -/
noncomputable def fullyAlignedSameEventContextOf
    (T : ℝ) (rho : {z : ℂ // RhGap.IsNontrivialZetaZero z})
    (hrho : rho ∈ RhGap.positiveRepresentatives T)
    (hoff : (rho : ℂ).re ≠ 1 / 2) :
    FullyAlignedSameEventContext T := by
  let B := exhaustiveSameObjectOfflineContextOf T rho hrho hoff
  let hstrict := B.discovery.reflectedDifferenceEventuallyStrict
  let N0 := Classical.choose hstrict
  have hN0 := Classical.choose_spec hstrict
  let N := max N0 2
  have hN2 : 2 ≤ N := le_max_right _ _
  have htail : ∀ n : ℕ, N ≤ n →
      ‖RhGap.reflectedResidueDifference B.discovery.zero (RhGap.p n : ℝ)‖
        < ‖RhGap.reflectedResidueDifference B.discovery.zero (RhGap.p (n + 1) : ℝ)‖ := by
    intro n hn
    exact hN0 n (le_trans (le_max_left _ _) hn)
  let hchange := exists_change_family_at_or_after N hN2
  let n := Classical.choose hchange
  have hnN : N ≤ n := (Classical.choose_spec hchange).1
  have hfam : RhGap.gnat n % 6 = 2 ∨ RhGap.gnat n % 6 = 4 :=
    (Classical.choose_spec hchange).2
  have hn2 : 2 ≤ n := le_trans hN2 hnN
  let hex : ∃ m : ℕ, n < m ∧ RhGap.p m % 6 = RhGap.p n % 6 :=
    exists_later_same_residue n hn2
  let m : ℕ := Nat.find hex
  have hm : n < m ∧ RhGap.p m % 6 = RhGap.p n % 6 := Nat.find_spec hex
  have hminimal : ∀ j : ℕ, n < j → j < m →
      RhGap.p j % 6 ≠ RhGap.p n % 6 := by
    intro j hnj hjm heq
    have hjprop : n < j ∧ RhGap.p j % 6 = RhGap.p n % 6 := ⟨hnj, heq⟩
    have hmle : m ≤ j := Nat.find_min' hex hjprop
    omega
  exact {
    base := B
    defectThreshold := N
    defectThreshold_ge_two := hN2
    defectTailStrict := htail
    start := n
    start_ge_threshold := hnN
    startChangeFamily := hfam
    finish := m
    start_lt_finish := hm.1
    endpointPrimeResidue := hm.2
    firstReturnMinimal := hminimal
  }

@[simp] theorem fullyAlignedSameEventContextOf_zero
    (T : ℝ) (rho : {z : ℂ // RhGap.IsNontrivialZetaZero z})
    (hrho : rho ∈ RhGap.positiveRepresentatives T)
    (hoff : (rho : ℂ).re ≠ 1 / 2) :
    (fullyAlignedSameEventContextOf T rho hrho hoff).zero = rho := rfl

@[simp] theorem fullyAlignedSameEventContextOf_mirror
    (T : ℝ) (rho : {z : ℂ // RhGap.IsNontrivialZetaZero z})
    (hrho : rho ∈ RhGap.positiveRepresentatives T)
    (hoff : (rho : ℂ).re ≠ 1 / 2) :
    (fullyAlignedSameEventContextOf T rho hrho hoff).mirror = RhGap.reflectConjZero rho := rfl

/-- Strong existence API with the identity exposed in the theorem type. -/
theorem fullyAlignedSameEventContext_exists_same_zero
    (T : ℝ) (rho : {z : ℂ // RhGap.IsNontrivialZetaZero z})
    (hrho : rho ∈ RhGap.positiveRepresentatives T)
    (hoff : (rho : ℂ).re ≠ 1 / 2) :
    ∃ X : FullyAlignedSameEventContext T, X.zero = rho := by
  exact ⟨fullyAlignedSameEventContextOf T rho hrho hoff, rfl⟩

#print axioms RhGap.SemanticTransportClosure20260821.fullyAlignedSameEventContext_exists_same_zero

end RhGap.SemanticTransportClosure20260821
