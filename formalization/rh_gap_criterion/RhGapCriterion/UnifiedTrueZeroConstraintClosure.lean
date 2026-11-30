/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

/-
Copyright (c) 2026 csim-cognitive-labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: csim-cognitive-labs, OpenAI
-/
import RhGapCriterion.SemanticTransportClosure20260821.MasterSemanticClosure
import RhGapCriterion.SemanticScientificBoundary
import RhGapCriterion.XiAGCertifiedMirrorOffSignature
import RhGapCriterion.E44VonMangoldtGrammarBridge
import RhGapCriterion.TrueZeroE44MirrorContactRigidity
import RhGapCriterion.MemberwiseHeightInverseContradiction
import RhGapCriterion.XiAGBudgetAndDensityBridge

/-!
# Unified true-zero constraint closure

This module implements the 2026-08-27 methodological reset.

No synthetic off-line complex point occurs anywhere below. Every off-line coordinate is read
from one genuine subtype member

    rho : {z : Complex // IsNontrivialZetaZero z}

and every mirror, quartet, semantic return, prime-sensitive weld, E44 radial readout and
height/inverse obstruction is tied back to that same member.

The module has two goals:

1. assemble all already proved OFF consequences on one typed object;
2. certify the exact strength of the still-required second side instead of hiding it in a
   synthetic beta or a target-strength field.
-/

open Complex Finset BigOperators

noncomputable section

namespace RhGap

/-- The only admissible primitive coordinates of a true nontrivial zero. -/
noncomputable def trueZeroBeta
    (rho : {z : Complex // IsNontrivialZetaZero z}) : Real :=
  (rho : Complex).re

noncomputable def trueZeroGamma
    (rho : {z : Complex // IsNontrivialZetaZero z}) : Real :=
  (rho : Complex).im

noncomputable def trueZeroDelta
    (rho : {z : Complex // IsNontrivialZetaZero z}) : Real :=
  trueZeroBeta rho - 1 / 2

@[simp] theorem trueZeroBeta_mirror
    (rho : {z : Complex // IsNontrivialZetaZero z}) :
    trueZeroBeta (reflectConjZero rho) = 1 - trueZeroBeta rho := by
  unfold trueZeroBeta
  exact reflectConjZero_re rho

@[simp] theorem trueZeroGamma_mirror
    (rho : {z : Complex // IsNontrivialZetaZero z}) :
    trueZeroGamma (reflectConjZero rho) = trueZeroGamma rho := by
  unfold trueZeroGamma
  exact reflectConjZero_im rho

@[simp] theorem trueZeroDelta_mirror
    (rho : {z : Complex // IsNontrivialZetaZero z}) :
    trueZeroDelta (reflectConjZero rho) = - trueZeroDelta rho := by
  unfold trueZeroDelta
  rw [trueZeroBeta_mirror]
  ring

/-- One positive-height hypothetical OFF case, with both existing semantic realizations welded to
exactly the same genuine zero. No terminal property is a field. -/
structure UnifiedPositiveOfflineCase (T : Real) where
  zero : {z : Complex // IsNontrivialZetaZero z}
  zero_mem : zero ∈ positiveRepresentatives T
  offLine : (zero : Complex).re ≠ 1 / 2
  master : SemanticTransportClosure20260821.MasterOffLineSemanticCase T
  master_zero : master.zero = zero
  weld : MirrorPairOrderedTroublePrimeCase T
  weld_zero : weld.zero = zero

/-- Both existing same-object constructions can be instantiated simultaneously from one true
positive-height OFF zero. -/
theorem unifiedPositiveOfflineCase_exists
    (T : Real) (rho : {z : Complex // IsNontrivialZetaZero z})
    (hmem : rho ∈ positiveRepresentatives T)
    (hoff : (rho : Complex).re ≠ 1 / 2) :
    Nonempty (UnifiedPositiveOfflineCase T) := by
  obtain ⟨M, hM⟩ :=
    SemanticTransportClosure20260821.masterOffLineSemanticCase_exists_same_zero
      T rho hmem hoff
  obtain ⟨W, hW⟩ :=
    localizedMirrorPairPrimeWeldCase_exists_same_zero T rho hmem hoff
  exact ⟨{
    zero := rho
    zero_mem := hmem
    offLine := hoff
    master := M
    master_zero := hM
    weld := W
    weld_zero := hW
  }⟩

namespace UnifiedPositiveOfflineCase

variable {T : Real} (C : UnifiedPositiveOfflineCase T)

/-- Positive height comes from membership in the real positive representative constellation,
not from an injected ordinate. -/
theorem positiveHeight : 0 < (C.zero : Complex).im := by
  have h := C.zero_mem
  unfold positiveRepresentatives at h
  rw [Finset.mem_filter] at h
  exact h.2

/-- The same member belongs to the underlying true bounded constellation. -/
theorem zero_mem_heightConstellation : C.zero ∈ heightConstellation T := by
  have h := C.zero_mem
  unfold positiveRepresentatives at h
  rw [Finset.mem_filter] at h
  exact h.1

/-- The full genuine quartet attached to the same zero. -/
noncomputable def quartet : TrueZeroQuartet := ⟨C.zero, C.offLine⟩

@[simp] theorem quartet_seed : C.quartet.seed = C.zero := rfl

/-- The quartet has four genuine distinct members. -/
theorem quartet_card_four : C.quartet.members.card = 4 :=
  C.quartet.members_card_eq_four

/-- Every retained certified OFF trace is present on this same true zero. -/
theorem certifiedMirrorSignature : HasCertifiedMirrorOffSignature C.zero :=
  hasCertifiedMirrorOffSignature_of_positive_offline C.zero C.positiveHeight C.offLine

/-- R1--R11 of the actual grammar/tower return are all carried by the master realization of the
same zero. -/
theorem R1ThroughR11 : C.master.R1ThroughR11 :=
  C.master.R1ThroughR11_holds

/-- The pair-sensitive genuine-prime weld is simultaneously available for the same zero. -/
theorem pairSensitiveScientificBoundary :
    orderedInternalGapWithNext T C.weld.trouble.gapIndex = some 0
      ∧ RowContributionDefect C.weld.zero (reflectConjZero C.weld.zero)
          C.weld.partnership.block.pStart 0
      ∧ C.weld.partnership.capture.primeSide
          = cast
              (by rw [C.weld.capturePrimeWindow_starts_at_pairPrimeColumn,
                    C.weld.capturePrimeWindow_has_one_transition])
              C.weld.junction.activeGrammar.full.core.prime.block
      ∧ LocalizedPartnershipCoverage C.weld.partnership
      ∧ C.weld.partnership.defect.radial ≠ 0 :=
  C.weld.scientificBoundary

/-- The radial coordinate of the true zero is nonzero exactly because the member is OFF. -/
theorem trueZeroDelta_ne_zero : trueZeroDelta C.zero ≠ 0 := by
  unfold trueZeroDelta trueZeroBeta
  intro h
  apply C.offLine
  linarith

/-- E44's beta-side defect is nonzero at every genuine positive stage when beta is read from the
same true OFF zero. No synthetic contact or synthetic beta is used. -/
theorem e44RadialDefect_ne_zero
    (m : Nat) (hm : 1 ≤ m) :
    e44RadialDefectFromBeta m (C.zero : Complex).re ≠ 0 := by
  have hbetaPos : 0 < (C.zero : Complex).re :=
    re_pos_of_nontrivial_zeta_zero C.zero.property.1 C.zero.property.2.1
  have hbetaNe : (C.zero : Complex).re ≠ 0 := ne_of_gt hbetaPos
  intro hz
  have hcrit : (C.zero : Complex).re = 1 / 2 :=
    (e44RadialDefectFromBeta_eq_zero_iff hm hbetaNe).mp hz
  exact C.offLine hcrit

/-- The genuine mirror has the complementary beta in the exact E44 mirror-sum identity. -/
theorem e44MirrorDefect_sum
    (m : Nat) :
    e44RadialDefectFromBeta m (C.zero : Complex).re
        + e44RadialDefectFromBeta m (1 - (C.zero : Complex).re)
      = (m : Real) * Real.pi *
          ((2 * (C.zero : Complex).re - 1) ^ 2 /
            ((C.zero : Complex).re * (1 - (C.zero : Complex).re))) := by
  have hbetaPos : 0 < (C.zero : Complex).re :=
    re_pos_of_nontrivial_zeta_zero C.zero.property.1 C.zero.property.2.1
  have hbetaNe : (C.zero : Complex).re ≠ 0 := ne_of_gt hbetaPos
  have hmirrorPos : 0 < (reflectConjZero C.zero : Complex).re :=
    re_pos_of_nontrivial_zeta_zero
      (reflectConjZero C.zero).property.1 (reflectConjZero C.zero).property.2.1
  rw [reflectConjZero_re] at hmirrorPos
  have hmirrorNe : 1 - (C.zero : Complex).re ≠ 0 := ne_of_gt hmirrorPos
  exact e44RadialDefect_mirror_sum m hbetaNe hmirrorNe

/-- The correctly typed internal R12 readout is false on the same OFF master case. -/
theorem not_R12 : ¬ C.master.R12MatrixNaturality :=
  C.master.not_R12MatrixNaturality_from_offLine

/-- No exact E44 contact pair can decode both this true OFF member and its genuine mirror at the
same positive stage. This is SIDE_A at contact level, derived without synthetic points. -/
theorem no_common_E44_contact_pair
    {L R : Real} {m : Nat} (hm : 1 ≤ m) :
    ¬ (E44EliminatedLaw L R m (C.zero : Complex).re
        ∧ E44EliminatedLaw L R m (1 - (C.zero : Complex).re)) :=
  trueOffline_no_common_E44_contact_pair C.zero C.offLine hm

include C in
/-- Any map determined solely by height cannot simultaneously possess a memberwise left inverse
on this actual constellation. This is the exact ZERO/TOWER inverse obstruction specialized to
the same true OFF member. -/
theorem no_heightDetermined_leftInverse
    {alpha : Type*}
    (Phi : {rho : Complex // IsNontrivialZetaZero rho} → alpha)
    (Psi : alpha → {rho : Complex // IsNontrivialZetaZero rho}) :
    ¬ (HeightDetermined Phi ∧
      (∀ rho, rho ∈ heightConstellation T → Psi (Phi rho) = rho)) := by
  rintro ⟨hHeight, hLeft⟩
  have hNo := no_offline_of_heightDetermined_leftInverse T Phi Psi hHeight hLeft
  apply hNo
  exact ⟨C.zero, C.zero_mem_heightConstellation, C.offLine⟩

/-- A contact pair may be used terminally only through an explicit true-zero attachment. This
structure does not create contacts; it records the exact E44 law for beta read from `C.zero`. -/
structure E44Attachment where
  stage : Nat
  stage_pos : 1 ≤ stage
  L : Real
  R : Real
  law : E44EliminatedLaw L R stage (C.zero : Complex).re

namespace E44Attachment

variable (A : C.E44Attachment)

/-- If an E44 contact pair is actually attached to this true OFF member, its contact-only defect
cannot vanish. -/
theorem criticalDefect_ne_zero :
    e44CriticalDefect A.L A.R A.stage ≠ 0 := by
  have hbetaPos : 0 < (C.zero : Complex).re :=
    re_pos_of_nontrivial_zeta_zero C.zero.property.1 C.zero.property.2.1
  have hbetaNe : (C.zero : Complex).re ≠ 0 := ne_of_gt hbetaPos
  intro hz
  have hcrit : (C.zero : Complex).re = 1 / 2 :=
    (e44CriticalDefect_eq_zero_iff A.stage_pos hbetaNe A.law).mp hz
  exact C.offLine hcrit

end E44Attachment

/-- Machine-checkable package of all currently certified consequences assembled on one true OFF
member. The package deliberately contains the three negative terminal readouts: R12 fails,
common mirror contact is impossible, and height-only memberwise inversion is impossible. It does
not contain any producer that would negate them. -/
structure KnownConstraintPacket : Prop where
  quartet : C.quartet.members.card = 4
  signature : HasCertifiedMirrorOffSignature C.zero
  semantic : C.master.R1ThroughR11
  pairSensitive :
    RowContributionDefect C.weld.zero (reflectConjZero C.weld.zero)
      C.weld.partnership.block.pStart 0
  e44AllStages : ∀ m : Nat, 1 ≤ m →
    e44RadialDefectFromBeta m (C.zero : Complex).re ≠ 0
  noCommonContact : ∀ (L R : Real) (m : Nat), 1 ≤ m →
    ¬ (E44EliminatedLaw L R m (C.zero : Complex).re
        ∧ E44EliminatedLaw L R m (1 - (C.zero : Complex).re))
  r12Fails : ¬ C.master.R12MatrixNaturality

/-- All fields of the known constraint packet are theorems; no new scientific premise is used. -/
theorem knownConstraintPacket : C.KnownConstraintPacket := by
  refine ⟨C.quartet_card_four, C.certifiedMirrorSignature, C.R1ThroughR11, ?_, ?_, ?_, C.not_R12⟩
  · exact C.weld.pairSourceDefect_on_partnershipBlock
  · intro m hm
    exact C.e44RadialDefect_ne_zero m hm
  · intro L R m hm
    exact C.no_common_E44_contact_pair hm

end UnifiedPositiveOfflineCase

/-- A universal second-side producer from the entire known packet to internal R12. This is the
precise proposition that would be needed if no more primitive incompatibility is found. -/
def UnifiedKnownConstraintsProduceR12 : Prop :=
  ∀ (T : Real) (C : UnifiedPositiveOfflineCase T),
    C.KnownConstraintPacket → C.master.R12MatrixNaturality

/-- The unified producer is exactly as strong as the already audited master producer. Hence
repackaging all known constraints on one object does not silently create an independent side B. -/
theorem unifiedKnownConstraintsProduceR12_iff_masterR12Producer :
    UnifiedKnownConstraintsProduceR12 ↔
      SemanticTransportClosure20260821.MasterR12Producer := by
  constructor
  · intro H T M
    obtain ⟨W, hW⟩ :=
      localizedMirrorPairPrimeWeldCase_exists_same_zero T M.zero M.zero_mem M.offLine
    let C : UnifiedPositiveOfflineCase T := {
      zero := M.zero
      zero_mem := M.zero_mem
      offLine := M.offLine
      master := M
      master_zero := rfl
      weld := W
      weld_zero := hW
    }
    exact H T C C.knownConstraintPacket
  · intro H T C _
    exact H T C.master

/-- Exact force certificate for the full currently known same-object packet. -/
theorem unifiedKnownConstraintsProduceR12_iff_riemannHypothesis :
    UnifiedKnownConstraintsProduceR12 ↔ RiemannHypothesis :=
  unifiedKnownConstraintsProduceR12_iff_masterR12Producer.trans
    SemanticTransportClosure20260821.masterR12Producer_iff_riemannHypothesis

/-- Once a genuinely independent theorem supplies R12 on one unified OFF case, the two sides are
literally contradictory on the same true zero. -/
theorem false_of_independent_R12
    {T : Real} (C : UnifiedPositiveOfflineCase T)
    (hB : C.master.R12MatrixNaturality) : False :=
  C.master.contradiction_of_R12MatrixNaturality hB

#print axioms RhGap.trueZeroBeta_mirror
#print axioms RhGap.trueZeroGamma_mirror
#print axioms RhGap.unifiedPositiveOfflineCase_exists
#print axioms RhGap.UnifiedPositiveOfflineCase.certifiedMirrorSignature
#print axioms RhGap.UnifiedPositiveOfflineCase.e44RadialDefect_ne_zero
#print axioms RhGap.UnifiedPositiveOfflineCase.no_common_E44_contact_pair
#print axioms RhGap.UnifiedPositiveOfflineCase.no_heightDetermined_leftInverse
#print axioms RhGap.UnifiedPositiveOfflineCase.knownConstraintPacket
#print axioms RhGap.unifiedKnownConstraintsProduceR12_iff_riemannHypothesis
#print axioms RhGap.false_of_independent_R12

end RhGap
