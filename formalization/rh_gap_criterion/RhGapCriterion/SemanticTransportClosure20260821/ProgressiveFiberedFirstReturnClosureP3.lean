/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

/-
Copyright (c) 2026 csim-cognitive-labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: csim-cognitive-labs, OpenAI
-/
import RhGapCriterion.SemanticTransportClosure20260821.ProgressiveFiberedFirstReturnClosureP2
import RhGapCriterion.Round27EFiberedPartnershipTDD

/-!
# Active single SI refined by the August 19 partnership TDD

The active SI remains a single object. It stores P2 unchanged and replaces the ad hoc P3
nonterminal fields by the already-proved 32-field `FiberedPartnershipTDDMinusFidelity` on the
literal same localized partnership. No field 33 and no second terminal are introduced.

The older P3 facts that are stronger than, or not literally fields of, the 32-field packet are
preserved below as derived compatibility theorems. In particular radial recovery remains
available without becoming a new scientific premise.

This module does not classify the scientific contact/grammar/Tower spine. Exact contact beta and
gamma recovery and the same-object OFF fracture are implemented in
`FullyAlignedContactBetaWeld`. Historical P0/P1/P2 equivalences below are compatibility audits;
they are not premises of that scientific fracture theorem.
-/

open Complex Finset

noncomputable section

namespace RhGap.SemanticTransportClosure20260821

/-- The unique active SI at one fully-aligned context. -/
structure FiberedFirstReturnClosureP3At
    {T : ℝ} (X : FullyAlignedSameEventContext T) : Prop where
  p2 : FiberedFirstReturnClosureP2At X
  refinedProperties : RhGap.FiberedPartnershipTDDMinusFidelity X.partnership

namespace FiberedFirstReturnClosureP3At

variable {T : ℝ} {X : FullyAlignedSameEventContext T}

/-- Compatibility: the direct branch is still the carrier of the same zero. -/
theorem directCarrierSameZero (h : FiberedFirstReturnClosureP3At X) :
    X.partnership.directCarrier = RhGap.canonicalCarrier X.zero := by
  have hzero : X.partnership.context.zero = X.zero := X.partnership_zero
  rw [X.partnership.directCarrier_eq, hzero]

/-- Compatibility: the reflected branch is still the carrier of the same mirror. -/
theorem reflectedCarrierSameMirror (h : FiberedFirstReturnClosureP3At X) :
    X.partnership.reflectedCarrier = RhGap.canonicalCarrier X.mirror := by
  have hzero : X.partnership.context.zero = X.zero := X.partnership_zero
  have hm : X.partnership.defect.mirror = X.mirror := by
    rw [X.partnership.defect.mirror_eq, X.partnership.defect_zero, hzero]
  rw [X.partnership.reflectedCarrier_eq, hm]

/-- Compatibility: the direct fiber is the same member in the common height fiber. -/
theorem directFiberSameMember (h : FiberedFirstReturnClosureP3At X) :
    X.partnership.directFiber =
      RhGap.PrimeHeightCrossPairFiber (X.zero : ℂ).im (X.zero : ℂ).re := by
  have hzero : X.partnership.context.zero = X.zero := X.partnership_zero
  rw [X.partnership.directFiber_eq, hzero]

/-- Compatibility: the reflected fiber is the same genuine mirror. -/
theorem reflectedFiberSameMirror (h : FiberedFirstReturnClosureP3At X) :
    X.partnership.reflectedFiber =
      RhGap.PrimeHeightCrossPairFiber (X.zero : ℂ).im (1 - (X.zero : ℂ).re) := by
  have hzero : X.partnership.context.zero = X.zero := X.partnership_zero
  rw [X.partnership.reflectedFiber_eq, hzero]

/-- Compatibility: same exact height, now read from the refined TDD. -/
theorem sameHeight (h : FiberedFirstReturnClosureP3At X) :
    (X.mirror : ℂ).im = (X.zero : ℂ).im := by
  simpa using h.refinedProperties.sameHeightSurface

/-- Compatibility: the stored radial defect is exactly the same zero's real displacement. -/
theorem radialDefectSameZero (h : FiberedFirstReturnClosureP3At X) :
    X.partnership.defect.radial = (X.zero : ℂ).re - 1 / 2 := by
  simpa using X.partnership.radial_eq

/-- Compatibility: the mirror carries the opposite radial defect. -/
theorem mirrorRadialOpposite (h : FiberedFirstReturnClosureP3At X) :
    (X.mirror : ℂ).re - 1 / 2 = -X.partnership.defect.radial := by
  have hzero : X.partnership.context.zero = X.zero := X.partnership_zero
  have hm : X.partnership.defect.mirror = X.mirror := by
    rw [X.partnership.defect.mirror_eq, X.partnership.defect_zero, hzero]
  rw [← hm]
  exact X.partnership.opposite_radial

/-- Compatibility: the same block operator is the radial operator of the same defect. -/
theorem operatorRadialSameBlock (h : FiberedFirstReturnClosureP3At X) :
    X.partnership.operator =
      RhGap.blockRadialCrossOperator X.block X.partnership.defect.radial := by
  simpa only [X.partnership_block] using h.refinedProperties.radialOperatorSurface

/-- Non-regression theorem: the injective recovery property already proved before the TDD
replacement remains available on the same SI without becoming a primitive field. -/
theorem radialRecovery (h : FiberedFirstReturnClosureP3At X)
    (Q : RhGap.CanonicalLocalizedZeroPrimePartnership T)
    (hb : Q.block = X.partnership.block)
    (ho : Q.operator 0 1 = X.partnership.operator 0 1) :
    Q.defect.radial = X.partnership.defect.radial :=
  X.partnership.radial_defect_recovered_from_operator Q hb ho

/-- Compatibility: the harmonic Tower still belongs to the same true zero. -/
theorem harmonicTowerSameZero (h : FiberedFirstReturnClosureP3At X) :
    RhGap.RealizesHarmonicTowerModulus
      (RhGap.trueZeroTransportCore X.zero) (X.zero : ℂ) := by
  simpa only [X.partnership_zero] using h.refinedProperties.harmonicTowerSurface

end FiberedFirstReturnClosureP3At

/-- Universal form of the unique active SI. -/
def FirstReturnMemberSensitiveFidelityP3 : Prop :=
  ∀ (T : ℝ) (X : FullyAlignedSameEventContext T),
    FiberedFirstReturnClosureP3At X

/-- Project the refined SI to the literally stored P2 object. -/
theorem P2_of_P3
    (H : FirstReturnMemberSensitiveFidelityP3) :
    FirstReturnMemberSensitiveFidelityP2 := by
  intro T X
  exact (H T X).p2

/-- The 32 refined properties are unconditional theorems of the literal same partnership. -/
theorem P3_of_P2
    (H : FirstReturnMemberSensitiveFidelityP2) :
    FirstReturnMemberSensitiveFidelityP3 := by
  intro T X
  exact {
    p2 := H T X
    refinedProperties := RhGap.fiberedPartnershipTDDMinusFidelity_holds X.partnership
  }

/-- Refinement adds no scientific strength. -/
theorem P3_iff_P2 :
    FirstReturnMemberSensitiveFidelityP3 ↔ FirstReturnMemberSensitiveFidelityP2 :=
  ⟨P2_of_P3, P3_of_P2⟩

/-- Project through P2 to P1. -/
theorem P1_of_P3
    (H : FirstReturnMemberSensitiveFidelityP3) :
    FirstReturnMemberSensitiveFidelityP1 :=
  P1_of_P2 (P2_of_P3 H)

/-- Project through P2/P1 to the unchanged unique P0 compatibility socket. -/
theorem P0_of_P3
    (H : FirstReturnMemberSensitiveFidelityP3) :
    FirstReturnMemberSensitiveFidelityP0 :=
  P0_of_P2 (P2_of_P3 H)

theorem P3_iff_P1 :
    FirstReturnMemberSensitiveFidelityP3 ↔ FirstReturnMemberSensitiveFidelityP1 :=
  ⟨P1_of_P3, fun H => P3_of_P2 (P2_of_P1 H)⟩

theorem P3_iff_P0 :
    FirstReturnMemberSensitiveFidelityP3 ↔ FirstReturnMemberSensitiveFidelityP0 :=
  ⟨P0_of_P3, fun H => P3_of_P2 (P2_of_P0 H)⟩

/-- Historical compatibility closure through the P0 socket. -/
theorem riemannHypothesis_of_P3
    (H : FirstReturnMemberSensitiveFidelityP3) : RiemannHypothesis :=
  riemannHypothesis_of_P2 (P2_of_P3 H)

/-- Force audit only: RH supplies the compatibility socket through the audited lower layers. -/
theorem P3_of_riemannHypothesis
    (hRH : RiemannHypothesis) : FirstReturnMemberSensitiveFidelityP3 :=
  P3_of_P2 (P2_of_riemannHypothesis hRH)

/-- Historical strength audit; not a premise of the scientific contact/Tower fracture. -/
theorem P3_iff_riemannHypothesis :
    FirstReturnMemberSensitiveFidelityP3 ↔ RiemannHypothesis :=
  ⟨riemannHypothesis_of_P3, P3_of_riemannHypothesis⟩

/-- All 32 refined nonterminal properties are available for every fully-aligned context. -/
theorem refinedProperties_hold_for_every_aligned_context :
    ∀ (T : ℝ) (X : FullyAlignedSameEventContext T),
      RhGap.FiberedPartnershipTDDMinusFidelity X.partnership :=
  fun _ X => RhGap.fiberedPartnershipTDDMinusFidelity_holds X.partnership

namespace FullyAlignedSameEventContext

variable {T : ℝ} (X : FullyAlignedSameEventContext T)

/-- Literal compatibility contradiction, retained only to preserve the historical SI identity. -/
theorem contradiction_of_P3
    (h : FiberedFirstReturnClosureP3At X) : False :=
  X.liftedMemberDoesNotReturn h.p2.p1.returnEq

end FullyAlignedSameEventContext

#print axioms RhGap.SemanticTransportClosure20260821.P3_iff_P2
#print axioms RhGap.SemanticTransportClosure20260821.P3_iff_P0
#print axioms RhGap.SemanticTransportClosure20260821.riemannHypothesis_of_P3
#print axioms RhGap.SemanticTransportClosure20260821.P3_iff_riemannHypothesis
#print axioms RhGap.SemanticTransportClosure20260821.refinedProperties_hold_for_every_aligned_context
#print axioms RhGap.SemanticTransportClosure20260821.FiberedFirstReturnClosureP3At.radialRecovery
#print axioms RhGap.SemanticTransportClosure20260821.FullyAlignedSameEventContext.contradiction_of_P3

end RhGap.SemanticTransportClosure20260821
