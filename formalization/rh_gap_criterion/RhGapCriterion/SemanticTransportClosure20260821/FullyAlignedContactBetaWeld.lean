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
import RhGapCriterion.SemanticTransportClosure20260821.FullyAlignedQuartetVonMangoldtWeld
import RhGapCriterion.Round26DAContactDefectWelding
import RhGapCriterion.Round26DRReflectedPairEnergy
import RhGapCriterion.TrueZeroTangentContactGeometry

/-!
# Fully aligned contact / beta / gamma / prime-grammar weld

This module formalizes the contact semantics on the SAME genuine zeta zero carried by one
`FullyAlignedSameEventContext`.

The tangent contacts are not merely detectors.  They are exact coordinates of the same member:

* one true tangent contact together with the same member height recovers `beta = Re rho`;
* two true contacts separated by a positive stage recover `gamma = Im rho`;
* the same contact pair and stage also recover `beta` through the corrected eliminated E44 law;
* the contact is welded to a genuine prime scale through the SAME `towerCharacter(_, rho)`;
* the zero-reconstructed prime grammar remains literally the canonical prime grammar `M^Z=M`.

Therefore an off-line member does NOT alter the algebraic prime grammar.  Instead its radial
coordinate remains encoded in its contacts and Tower transport.  At the same genuine first
grammatical return, the algebraic grammar returns while the member-sensitive contact/Tower
reflection remains split.  This is the precise "false friend" semantic event.

No synthetic off-line point occurs below.  No contact is assigned to a prime by rank.  No
`returnEq`, field 33, criticality assumption, or RH assumption is used to prove the off-line
fracture theorem.
-/

open Complex Finset

noncomputable section

namespace RhGap.SemanticTransportClosure20260821
namespace FullyAlignedSameEventContext

variable {T : ℝ} (X : FullyAlignedSameEventContext T)

/-- The fully-aligned member is genuinely in the positive-height branch. -/
theorem sameZero_positiveHeight : 0 < (X.zero : ℂ).im := by
  have hmem := X.base.discovery.zero_mem
  unfold RhGap.positiveRepresentatives at hmem
  rw [Finset.mem_filter] at hmem
  exact hmem.2

/-- The real coordinate of a genuine nontrivial zero is nonzero, so tangent inversion is
admissible. -/
theorem sameZero_beta_ne_zero : (X.zero : ℂ).re ≠ 0 :=
  ne_of_gt (RhGap.isNontrivialZetaZero_re_mem_Ioo X.zero.property).1

/-- The height of a genuine nontrivial zero is nonzero. -/
theorem sameZero_gamma_ne_zero : (X.zero : ℂ).im ≠ 0 :=
  RhGap.nontrivial_zeta_zero_im_ne_zero X.zero.property

/-- **Exact beta recovery from a true tangent contact.**  The contact is that of `X.zero`
itself; no auxiliary point is introduced. -/
theorem sameZero_beta_eq_gamma_div_tan_contact (k : Int) :
    (X.zero : ℂ).re
      = (X.zero : ℂ).im /
          Real.tan ((X.zero : ℂ).im *
            Real.log (RhGap.trueZeroTangentContact X.zero k)) := by
  unfold RhGap.trueZeroTangentContact
  exact RhGap.beta_eq_gamma_div_tan_tangentContact
    X.sameZero_beta_ne_zero X.sameZero_gamma_ne_zero k

/-- **Exact gamma recovery from two true contacts and a positive stage.** -/
theorem sameZero_gamma_recovered_from_contact_pair
    {m : Nat} (hm : 1 ≤ m) (k : Int) :
    RhGap.e44RecoveredGamma
        (RhGap.trueZeroTangentContact X.zero k)
        (RhGap.trueZeroTangentStageRight X.zero k m) m
      = (X.zero : ℂ).im := by
  unfold RhGap.trueZeroTangentContact RhGap.trueZeroTangentStageRight
  exact RhGap.e44RecoveredGamma_tangentStage X.sameZero_gamma_ne_zero hm k

/-- The true contact pair satisfies the corrected all-stage E44 law for the SAME `beta`. -/
theorem sameZero_contact_pair_satisfies_corrected_E44
    {m : Nat} (hm : 1 ≤ m) (k : Int) :
    RhGap.E44TangentEliminatedLaw
      (RhGap.trueZeroTangentContact X.zero k)
      (RhGap.trueZeroTangentStageRight X.zero k m) m
      (X.zero : ℂ).re :=
  RhGap.trueZero_tangentStage_satisfies_corrected_E44
    X.zero X.sameZero_positiveHeight hm k

/-- **Exact beta recovery from the same two contacts and stage.** -/
theorem sameZero_beta_recovered_from_contact_pair
    {m : Nat} (hm : 1 ≤ m) (k : Int) :
    RhGap.e44TangentRecoveredBeta
        (RhGap.trueZeroTangentContact X.zero k)
        (RhGap.trueZeroTangentStageRight X.zero k m) m
      = (X.zero : ℂ).re := by
  exact RhGap.e44TangentRecoveredBeta_eq hm X.sameZero_beta_ne_zero
    (X.sameZero_contact_pair_satisfies_corrected_E44 hm k)

/-- The same true contact pair simultaneously recovers the two primitive coordinates of the
same member. -/
theorem sameZero_contact_pair_recovers_beta_gamma
    {m : Nat} (hm : 1 ≤ m) (k : Int) :
    RhGap.e44TangentRecoveredBeta
        (RhGap.trueZeroTangentContact X.zero k)
        (RhGap.trueZeroTangentStageRight X.zero k m) m
        = (X.zero : ℂ).re
      ∧ RhGap.e44RecoveredGamma
        (RhGap.trueZeroTangentContact X.zero k)
        (RhGap.trueZeroTangentStageRight X.zero k m) m
        = (X.zero : ℂ).im :=
  ⟨X.sameZero_beta_recovered_from_contact_pair hm k,
   X.sameZero_gamma_recovered_from_contact_pair hm k⟩

/-- The contact-ratio coordinate is an exact reparametrisation of the radial defect of the
SAME true zero stored by the fully-aligned context. -/
theorem sameZero_betaDefect_eq_contactLog :
    (X.zero : ℂ).re - 1 / 2
      = ((X.zero : ℂ).im / Real.pi)
          * Real.log (RhGap.contactRatio (X.zero : ℂ).re (X.zero : ℂ).im) := by
  exact RhGap.re_sub_half_eq_im_div_pi_mul_log_contactRatio
    (X.zero : ℂ).re (X.zero : ℂ).im X.sameZero_gamma_ne_zero

/-- The radial operator of the SAME first-return block can therefore be written directly in
the tangent/contact coordinate of `X.zero`. -/
theorem blockOperator_eq_contactLogRadial :
    RhGap.BlockCrossOperator X.block (X.zero : ℂ)
      = RhGap.blockRadialCrossOperator X.block
          (((X.zero : ℂ).im / Real.pi)
            * Real.log (RhGap.contactRatio (X.zero : ℂ).re (X.zero : ℂ).im)) := by
  rw [X.blockOperator_radial, X.sameZero_betaDefect_eq_contactLog]

/-- On the same genuine off-line member and its genuine same-height mirror, tangent contacts at
the same index are distinct. -/
theorem sameZero_offLine_contact_ne_mirror (k : Int) :
    RhGap.trueZeroTangentContact X.zero k
      ≠ RhGap.trueZeroTangentContact X.mirror k := by
  simpa using RhGap.trueOffline_tangentContact_ne_mirror
    X.zero X.sameZero_positiveHeight X.base.discovery.offLine k

/-- The contact-to-prime move is the exact cocycle of the SAME zero.  It does not assert that
the contact is itself a prime or that zero rank equals prime rank. -/
theorem sameZero_contact_to_prime_cocycle (k : Int) (n : Nat) :
    RhGap.transformedZeroScaleCocycle (X.zero : ℂ)
        (RhGap.trueZeroTangentContact X.zero k) (RhGap.p n : ℝ)
      = RhGap.towerCharacter (RhGap.p n : ℝ) (X.zero : ℂ)
          / RhGap.towerCharacter
              (RhGap.trueZeroTangentContact X.zero k) (X.zero : ℂ) :=
  RhGap.trueZero_tangentContact_to_prime_cocycle X.zero k n

/-- Individual contribution of the SAME true zero on the genuine first edge of the aligned
prime block, before any aggregation over other zeros. -/
theorem sameZero_firstPrimeEdgeContribution :
    RhGap.zeroPrimeStepContribution X.zero X.start 0
      = RhGap.nontrivialZeroResidueTerm (RhGap.p (X.start + 1)) X.zero
          - RhGap.nontrivialZeroResidueTerm (RhGap.p X.start) X.zero :=
  rfl

/-- `M^Z=M` on the exact first-return block, with the algebraic prime grammar kept distinct
from the member-sensitive Tower reflection. -/
theorem sameBlock_primeGrammar_eq_zeroReconstructedGrammar :
    RhGap.completeGrammarBlockOf RhGap.piCount RhGap.p RhGap.gnat
        X.block.pStart X.block.pLen
      = RhGap.completeGrammarBlockOf RhGap.zerosPrimeCount RhGap.zerosPrimePosition
          RhGap.zerosPrimeGap X.block.pStart X.block.pLen :=
  X.capture_primeSide_eq_M.symm.trans X.capture_primeSide_eq_MZ

/-- The tangent/contact detector and the positive reflected-pair energy are two exact detector
coordinates of the SAME `beta`; neither is counted twice as an independent constraint. -/
theorem sameZero_contactRatio_eq_one_iff_reflectedPairEnergy_zero (n : ℕ) :
    RhGap.contactRatio (X.zero : ℂ).re (X.zero : ℂ).im = 1
      ↔ RhGap.reflectedPairEnergy n (X.zero : ℂ) = 0 := by
  rw [RhGap.contactRatio_eq_one_iff
        (X.zero : ℂ).re (X.zero : ℂ).im X.sameZero_gamma_ne_zero,
      RhGap.reflectedPairEnergy_eq_zero_iff]

/-- **Scientific same-object OFF fracture.**

On the literal same genuine off-line zero and the literal same first-return block:

1. the canonical algebraic prime grammar and zero-reconstructed grammar are equal (`M^Z=M`);
2. the algebraic grammar returns exactly on the first-return block;
3. the member and its true mirror retain distinct tangent contacts;
4. the member-sensitive Tower/carrier does not return.

This theorem uses no terminal return equality and no synthetic object. -/
theorem offLine_primeGrammar_contactTower_fracture (k : Int) :
    RhGap.completeGrammarBlockOf RhGap.piCount RhGap.p RhGap.gnat
        X.block.pStart X.block.pLen
      = RhGap.completeGrammarBlockOf RhGap.zerosPrimeCount RhGap.zerosPrimePosition
          RhGap.zerosPrimeGap X.block.pStart X.block.pLen
      ∧ (∏ n ∈ Finset.Ico X.block.pStart X.block.pEnd,
            (1 - 2 * RhGap.cross n)) = 1
      ∧ RhGap.trueZeroTangentContact X.zero k
          ≠ RhGap.trueZeroTangentContact X.mirror k
      ∧ ‖RhGap.trueZeroCarrier X.zero X.finish‖
          ≠ ‖RhGap.trueZeroCarrier X.zero X.start‖ :=
  ⟨X.sameBlock_primeGrammar_eq_zeroReconstructedGrammar,
   X.grammaticalReturn,
   X.sameZero_offLine_contact_ne_mirror k,
   X.liftedMemberDoesNotReturn⟩

/-- Composition-only scientific spine on the one existing `X.partnership`.  Every conjunct is
an already certified projection; no terminal fidelity, criticality, or return equality occurs. -/
theorem samePartnership_primeVonMangoldt_contactTower_spine
    {m : Nat} (hm : 1 ≤ m) (k : Int) :
    X.partnership.zero = X.zero
      ∧ X.partnership.mirror = X.mirror
      ∧ X.partnership.block = X.block
      ∧ X.partnership.capture.source = RhGap.canonicalZetaZeroSource
      ∧ X.partnership.capture.primeSide =
          RhGap.completeGrammarBlockOf RhGap.piCount RhGap.p RhGap.gnat
            X.block.pStart X.block.pLen
      ∧ X.partnership.capture.primeSide =
          RhGap.completeGrammarBlockOf RhGap.zerosPrimeCount RhGap.zerosPrimePosition
            RhGap.zerosPrimeGap X.block.pStart X.block.pLen
      ∧ X.trueQuartet.seed = X.zero
      ∧ X.trueQuartet.sameHeightMirror = X.mirror
      ∧ RhGap.e44TangentRecoveredBeta
          (RhGap.trueZeroTangentContact X.zero k)
          (RhGap.trueZeroTangentStageRight X.zero k m) m = (X.zero : ℂ).re
      ∧ RhGap.e44RecoveredGamma
          (RhGap.trueZeroTangentContact X.zero k)
          (RhGap.trueZeroTangentStageRight X.zero k m) m = (X.zero : ℂ).im
      ∧ RhGap.zeroPrimeStepContribution X.zero X.start 0 =
          RhGap.nontrivialZeroResidueTerm (RhGap.p (X.start + 1)) X.zero
            - RhGap.nontrivialZeroResidueTerm (RhGap.p X.start) X.zero
      ∧ RhGap.transformedZeroScaleCocycle (X.zero : ℂ)
          (RhGap.trueZeroTangentContact X.zero k) (RhGap.p X.start : ℝ)
          = RhGap.towerCharacter (RhGap.p X.start : ℝ) (X.zero : ℂ) /
              RhGap.towerCharacter (RhGap.trueZeroTangentContact X.zero k) (X.zero : ℂ)
      ∧ RhGap.centeredPerronResidueSignature X.zero (RhGap.p X.block.pStart : ℝ) /
          RhGap.centeredPerronResidueSignature X.zero (RhGap.p X.block.pEnd : ℝ)
          = (RhGap.canonicalCarrier X.zero).toBlockHolonomy X.block.pStart X.block.pEnd
      ∧ RhGap.centeredPerronResidueSignature X.mirror (RhGap.p X.block.pStart : ℝ) /
          RhGap.centeredPerronResidueSignature X.mirror (RhGap.p X.block.pEnd : ℝ)
          = (RhGap.canonicalCarrier X.mirror).toBlockHolonomy X.block.pStart X.block.pEnd
      ∧ (∏ n ∈ Finset.Ico X.block.pStart X.block.pEnd,
          (1 - 2 * RhGap.cross n)) = 1
      ∧ RhGap.trueZeroTangentContact X.zero k ≠ RhGap.trueZeroTangentContact X.mirror k
      ∧ ‖RhGap.trueZeroCarrier X.zero X.finish‖ ≠
          ‖RhGap.trueZeroCarrier X.zero X.start‖ := by
  refine ⟨X.partnership_zero, rfl, X.partnership_block, X.partnership.source_canonical,
    X.capture_primeSide_eq_M, X.capture_primeSide_eq_MZ, X.trueQuartet_seed,
    X.trueQuartet_sameHeightMirror, ?_, ?_, X.sameZero_firstPrimeEdgeContribution, ?_,
    X.directPerronCarrierWeld, X.reflectedPerronCarrierWeld, X.grammaticalReturn, ?_,
    X.liftedMemberDoesNotReturn⟩
  · exact X.sameZero_beta_recovered_from_contact_pair hm k
  · exact X.sameZero_gamma_recovered_from_contact_pair hm k
  · exact X.sameZero_contact_to_prime_cocycle k X.start
  · exact X.sameZero_offLine_contact_ne_mirror k

end FullyAlignedSameEventContext
end RhGap.SemanticTransportClosure20260821

#print axioms RhGap.SemanticTransportClosure20260821.FullyAlignedSameEventContext.sameZero_beta_eq_gamma_div_tan_contact
#print axioms RhGap.SemanticTransportClosure20260821.FullyAlignedSameEventContext.sameZero_gamma_recovered_from_contact_pair
#print axioms RhGap.SemanticTransportClosure20260821.FullyAlignedSameEventContext.sameZero_beta_recovered_from_contact_pair
#print axioms RhGap.SemanticTransportClosure20260821.FullyAlignedSameEventContext.sameZero_contact_pair_recovers_beta_gamma
#print axioms RhGap.SemanticTransportClosure20260821.FullyAlignedSameEventContext.blockOperator_eq_contactLogRadial
#print axioms RhGap.SemanticTransportClosure20260821.FullyAlignedSameEventContext.sameZero_offLine_contact_ne_mirror
#print axioms RhGap.SemanticTransportClosure20260821.FullyAlignedSameEventContext.sameZero_contact_to_prime_cocycle
#print axioms RhGap.SemanticTransportClosure20260821.FullyAlignedSameEventContext.sameZero_firstPrimeEdgeContribution
#print axioms RhGap.SemanticTransportClosure20260821.FullyAlignedSameEventContext.sameBlock_primeGrammar_eq_zeroReconstructedGrammar
#print axioms RhGap.SemanticTransportClosure20260821.FullyAlignedSameEventContext.offLine_primeGrammar_contactTower_fracture
#print axioms RhGap.SemanticTransportClosure20260821.FullyAlignedSameEventContext.samePartnership_primeVonMangoldt_contactTower_spine
