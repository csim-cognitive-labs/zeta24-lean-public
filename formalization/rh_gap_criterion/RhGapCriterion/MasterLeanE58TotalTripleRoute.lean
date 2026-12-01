/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

/-
Copyright (c) 2026 csim-cognitive-labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: csim-cognitive-labs, OpenAI
-/

import RhGapCriterion.ScientificRebuild20260828.ConstraintPreludeCoverage99
import RhGapCriterion.Round27OPassageTransitionOccurrence
import RhGapCriterion.Round27LPairwiseHeightFiberRigidity

/-!
# MASTER LEAN E58 — three-zero / two-gap rigidity with true contact deformation

This file contains only theorem-backed objects already present in the repository.

The proof unit is three genuine ordered nontrivial zeros and their two successive height gaps.
For each true-member contact cell the two endpoints are derived from the member, branch and stage;
they are not stored as free scales. Under OFF the functional mirror has the same height but a
different beta, therefore the true contact placement deforms: both endpoints are different while
the logarithmic contact width stays fixed by the common height.

The arithmetic side remains immutable: on any fixed canonical prime edge the Tower span law is
exact, von Mangoldt reconstructs the canonical occurrence, and a three-height window has two
adjacent rigid transition occurrences with positive prime gaps.

This master does NOT assert that OFF preserves the same contacts, the same contact interval, or
the same prime edges. It does NOT manufacture contact-to-event localization, passage naturality,
or RH from an arbitrary `SemanticStructuralRaccord`.
-/

open Complex Real

noncomputable section

namespace RhGap.ScientificRebuild20260901

/-! ## A. Genuine zero objects -/

abbrev TrivialZero := {z : ℂ // RhGap.IsTrivialZetaZero z}
abbrev NontrivialZero := {z : ℂ // RhGap.IsNontrivialZetaZero z}

def Gamma (rho : NontrivialZero) : ℝ := (rho : ℂ).im
def Beta (rho : NontrivialZero) : ℝ := (rho : ℂ).re

def functionalMirror (rho : NontrivialZero) : NontrivialZero := RhGap.reflectConjZero rho

@[simp] theorem functionalMirror_gamma (rho : NontrivialZero) :
    Gamma (functionalMirror rho) = Gamma rho := by
  exact RhGap.reflectConjZero_im rho

@[simp] theorem functionalMirror_beta (rho : NontrivialZero) :
    Beta (functionalMirror rho) = 1 - Beta rho := by
  exact RhGap.reflectConjZero_re rho

/-! ## B. Mandatory three-zero / two-gap unit -/

structure ZeroPassage where
  left : NontrivialZero
  right : NontrivialZero
  ordered :
    Gamma left < Gamma right ∨
      (Gamma left = Gamma right ∧ Beta left < Beta right)

def ZeroPassage.heightGap (E : ZeroPassage) : ℝ := Gamma E.right - Gamma E.left

structure ThreeZeroWindow where
  z0 : NontrivialZero
  z1 : NontrivialZero
  z2 : NontrivialZero
  order01 :
    Gamma z0 < Gamma z1 ∨ (Gamma z0 = Gamma z1 ∧ Beta z0 < Beta z1)
  order12 :
    Gamma z1 < Gamma z2 ∨ (Gamma z1 = Gamma z2 ∧ Beta z1 < Beta z2)

namespace ThreeZeroWindow

variable (W : ThreeZeroWindow)

def leftPassage : ZeroPassage := ⟨W.z0, W.z1, W.order01⟩
def rightPassage : ZeroPassage := ⟨W.z1, W.z2, W.order12⟩
def leftGap : ℝ := Gamma W.z1 - Gamma W.z0
def rightGap : ℝ := Gamma W.z2 - Gamma W.z1

def hasZeroPassage : Prop := leftGap W = 0 ∨ rightGap W = 0

@[simp] theorem leftPassage_heightGap : (leftPassage W).heightGap = leftGap W := by
  rfl

@[simp] theorem rightPassage_heightGap : (rightPassage W).heightGap = rightGap W := by
  rfl

end ThreeZeroWindow

/-! ## C. True contact cell: exactly two derived endpoints -/

structure TrueMemberContactCell (rho : NontrivialZero) where
  branch : ℤ
  stage : ℕ
  stage_pos : 1 ≤ stage

namespace TrueMemberContactCell

variable {rho : NontrivialZero} (C : TrueMemberContactCell rho)

def leftScale : ℝ := RhGap.trueZeroTangentContact rho C.branch

def rightScale : ℝ := RhGap.trueZeroTangentStageRight rho C.branch C.stage

def contactPair : ℝ × ℝ := (C.leftScale, C.rightScale)

def contacts : List ℝ := [C.leftScale, C.rightScale]

@[simp] theorem contacts_length : C.contacts.length = 2 := by
  rfl

@[simp] theorem contactPair_fst : C.contactPair.1 = C.leftScale := by
  rfl

@[simp] theorem contactPair_snd : C.contactPair.2 = C.rightScale := by
  rfl

theorem recoversGamma :
    RhGap.e44RecoveredGamma C.leftScale C.rightScale C.stage = Gamma rho := by
  exact RhGap.ScientificRebuild20260828.nontrivialContactSignature_recoversGamma
    rho C.branch C.stage_pos

theorem recoversBeta :
    RhGap.e44TangentRecoveredBeta C.leftScale C.rightScale C.stage = Beta rho := by
  exact RhGap.ScientificRebuild20260828.nontrivialContactSignature_recoversBeta
    rho C.branch C.stage_pos

theorem contactWidth :
    RhGap.e44Delta C.leftScale C.rightScale
      = (C.stage : ℝ) * Real.pi / Gamma rho := by
  exact RhGap.ScientificRebuild20260828.trueZero_contactWidth_from_height
    rho C.branch C.stage

end TrueMemberContactCell

/-! ## D. OFF deformation: same height/width, different contact placement -/

theorem offMirror_leftContact_ne
    (rho : NontrivialZero)
    (hgamma : 0 < Gamma rho)
    (hoff : Beta rho ≠ 1 / 2)
    (branch : ℤ) :
    RhGap.trueZeroTangentContact rho branch ≠
      RhGap.trueZeroTangentContact (functionalMirror rho) branch := by
  have hg : 0 < (rho : ℂ).im := by simpa [Gamma] using hgamma
  have ho : (rho : ℂ).re ≠ 1 / 2 := by simpa [Beta] using hoff
  exact RhGap.trueOffline_tangentContact_ne_mirror rho hg ho branch

theorem offMirror_rightContact_ne
    (rho : NontrivialZero)
    (hgamma : 0 < Gamma rho)
    (hoff : Beta rho ≠ 1 / 2)
    (branch : ℤ) (stage : ℕ) :
    RhGap.trueZeroTangentStageRight rho branch stage ≠
      RhGap.trueZeroTangentStageRight (functionalMirror rho) branch stage := by
  have hg : 0 < (rho : ℂ).im := by simpa [Gamma] using hgamma
  have ho : (rho : ℂ).re ≠ 1 / 2 := by simpa [Beta] using hoff
  simpa [functionalMirror, RhGap.trueZeroTangentStageRight, RhGap.tangentStageRight,
    RhGap.trueZeroTangentContact, RhGap.reflectConjZero_re,
    RhGap.reflectConjZero_im] using
      (RhGap.trueOffline_tangentContact_ne_mirror rho hg ho
        (branch + (stage : ℤ)))

theorem offMirror_contactPair_deformation
    (rho : NontrivialZero)
    (C : TrueMemberContactCell rho)
    (hgamma : 0 < Gamma rho)
    (hoff : Beta rho ≠ 1 / 2) :
    C.leftScale ≠ RhGap.trueZeroTangentContact (functionalMirror rho) C.branch
      ∧ C.rightScale ≠
          RhGap.trueZeroTangentStageRight (functionalMirror rho) C.branch C.stage
      ∧ RhGap.e44Delta C.leftScale C.rightScale =
          RhGap.e44Delta
            (RhGap.trueZeroTangentContact (functionalMirror rho) C.branch)
            (RhGap.trueZeroTangentStageRight
              (functionalMirror rho) C.branch C.stage) := by
  refine ⟨?_, ?_, ?_⟩
  · exact offMirror_leftContact_ne rho hgamma hoff C.branch
  · exact offMirror_rightContact_ne rho hgamma hoff C.branch C.stage
  · calc
      RhGap.e44Delta C.leftScale C.rightScale
          = (C.stage : ℝ) * Real.pi / Gamma rho := C.contactWidth
      _ = (C.stage : ℝ) * Real.pi / Gamma (functionalMirror rho) := by
        rw [functionalMirror_gamma]
      _ = RhGap.e44Delta
            (RhGap.trueZeroTangentContact (functionalMirror rho) C.branch)
            (RhGap.trueZeroTangentStageRight
              (functionalMirror rho) C.branch C.stage) := by
        symm
        exact RhGap.ScientificRebuild20260828.trueZero_contactWidth_from_height
          (functionalMirror rho) C.branch C.stage

theorem offMirror_zeroHeightGap_but_lossless
    (rho : NontrivialZero) (hoff : Beta rho ≠ 1 / 2) (n : ℕ) :
    RhGap.zeroHeightGap rho (functionalMirror rho) = 0
      ∧ RhGap.ScientificRebuild20260829.transformedZeroGapOnPrimeEdge
          (rho : ℂ) (functionalMirror rho : ℂ) n ≠ (0, 0) := by
  have ho : (rho : ℂ).re ≠ 1 / 2 := by simpa [Beta] using hoff
  exact RhGap.off_mirror_zeroHeightGap_but_lossless_primeEdgeGap_nonzero rho ho n

theorem off_creates_actual_ordered_zeroPassage
    {H : ℝ} (rho : NontrivialZero)
    (hpos : 0 < Gamma rho)
    (hH : |Gamma rho| < H)
    (hoff : Beta rho ≠ 1 / 2) :
    ∃ j : ℕ, ∃ hj : j < (RhGap.constellationGaps H).length,
      (RhGap.constellationGaps H)[j]'hj = 0 := by
  have hp : 0 < (rho : ℂ).im := by simpa [Gamma] using hpos
  have hbound : |(rho : ℂ).im| < H := by simpa [Gamma] using hH
  have ho : (rho : ℂ).re ≠ 1 / 2 := by simpa [Beta] using hoff
  exact RhGap.off_trueZero_gives_actual_ordered_zeroGap_constructive rho hp hbound ho

/-! ## E. Harmonic Tower and immutable canonical prime edge -/

def towerSpan (T : ℝ) (n : ℕ) : ℝ :=
  RhGap.ScientificRebuild20260829.towerHeightSpanOnPrimeEdge T n

theorem towerSpan_sub (T0 T1 : ℝ) (n : ℕ) :
    towerSpan T1 n - towerSpan T0 n =
      (T1 - T0) / Real.pi *
        RhGap.ScientificRebuild20260829.canonicalPrimeEdgeLogWidth n := by
  exact RhGap.ScientificRebuild20260829.towerHeightSpanOnPrimeEdge_sub T0 T1 n

theorem towerSpanDifference_eq_zero_iff (T0 T1 : ℝ) (n : ℕ) :
    towerSpan T1 n - towerSpan T0 n = 0 ↔ T1 = T0 := by
  exact RhGap.ScientificRebuild20260829.towerHeightSpanDifference_eq_zero_iff T0 T1 n

/-! ## F. Canonical three-prime environment and von-Mangoldt locks -/

structure PrimeEventEnvironment where
  eventStart : ℕ

namespace PrimeEventEnvironment

variable (E : PrimeEventEnvironment)

def predecessor : ℕ := RhGap.p E.eventStart
def pivot : ℕ := RhGap.p (E.eventStart + 1)
def successor : ℕ := RhGap.p (E.eventStart + 2)
def incomingGap : ℕ := pivot E - predecessor E
def outgoingGap : ℕ := successor E - pivot E

def incomingOccurrence : TransitionOccurrence := canonicalTransitionOccurrence E.eventStart
def outgoingOccurrence : TransitionOccurrence := canonicalTransitionOccurrence (E.eventStart + 1)

theorem predecessor_lt_pivot : predecessor E < pivot E := by
  exact RhGap.p_strictMono (Nat.lt_succ_self E.eventStart)

theorem pivot_lt_successor : pivot E < successor E := by
  exact RhGap.p_strictMono (Nat.lt_succ_self (E.eventStart + 1))

theorem incomingGap_pos : 0 < incomingGap E := by
  exact Nat.sub_pos_of_lt (predecessor_lt_pivot E)

theorem outgoingGap_pos : 0 < outgoingGap E := by
  exact Nat.sub_pos_of_lt (pivot_lt_successor E)

theorem occurrences_ne : incomingOccurrence E ≠ outgoingOccurrence E := by
  exact adjacentCanonicalTransitionOccurrences_ne E.eventStart

theorem incoming_vonMangoldt_lock :
    reconstructedTransitionOccurrence E.eventStart = incomingOccurrence E := by
  exact reconstructedTransitionOccurrence_eq_canonical E.eventStart

theorem outgoing_vonMangoldt_lock :
    reconstructedTransitionOccurrence (E.eventStart + 1) = outgoingOccurrence E := by
  exact reconstructedTransitionOccurrence_eq_canonical (E.eventStart + 1)

end PrimeEventEnvironment

/-! ## G. Three zeros give two rigid Tower/prime-edge relations -/

theorem threeZero_twoGap_tower_prime_rigidity
    (W : ThreeZeroWindow) (n : ℕ) :
    TripleTransitionRigidity (Gamma W.z0) (Gamma W.z1) (Gamma W.z2) n := by
  exact tripleTransitionRigidity (Gamma W.z0) (Gamma W.z1) (Gamma W.z2) n

theorem threeZero_twoGap_span_laws
    (W : ThreeZeroWindow) (n : ℕ) :
    towerSpan (Gamma W.z1) n - towerSpan (Gamma W.z0) n =
        ThreeZeroWindow.leftGap W / Real.pi *
          RhGap.ScientificRebuild20260829.canonicalPrimeEdgeLogWidth n
      ∧ towerSpan (Gamma W.z2) (n + 1) - towerSpan (Gamma W.z1) (n + 1) =
        ThreeZeroWindow.rightGap W / Real.pi *
          RhGap.ScientificRebuild20260829.canonicalPrimeEdgeLogWidth (n + 1) := by
  constructor
  · simpa [ThreeZeroWindow.leftGap] using
      (towerSpan_sub (Gamma W.z0) (Gamma W.z1) n)
  · simpa [ThreeZeroWindow.rightGap] using
      (towerSpan_sub (Gamma W.z1) (Gamma W.z2) (n + 1))

/-! ## H. C01-C99 registry and evidence accounting -/

abbrev ConstraintId := RhGap.ScientificRebuild20260828.ConstraintId
abbrev allConstraints := RhGap.ScientificRebuild20260828.allConstraints
abbrev constraintSemantic := RhGap.ScientificRebuild20260828.constraintSemantic
abbrev constraintPhase := RhGap.ScientificRebuild20260828.constraintPhase
abbrev ConstraintEvidence := RhGap.ScientificRebuild20260828.ConstraintEvidence
abbrev constraintEvidence := RhGap.ScientificRebuild20260828.constraintEvidence

theorem master_has_exactly_99_constraints : allConstraints.length = 99 :=
  RhGap.ScientificRebuild20260828.allConstraints_length

theorem master_99_constraints_nodup : allConstraints.Nodup :=
  RhGap.ScientificRebuild20260828.allConstraints_nodup

theorem master_has_exactly_99_evidence_rows :
    (allConstraints.map constraintEvidence).length = 99 := by
  exact RhGap.ScientificRebuild20260828.constraintEvidenceCoverage_length

/-! ## I. Integrity boundary

Removed as erroneous from the former E58 Lean master:

* `ContactDeterminesCanonicalEvent`: interval containment is not a proved contact-generated address;
* `ThreeZeroContactRaccordLaw`: an arbitrary `SemanticStructuralRaccord` is not contact provenance;
* `MiddleMemberOff` / `ThreeZeroMiddleOffTwoGapIncompatibility`: OFF is not a mutation that
  preserves the same contacts or the same two prime edges;
* terminal readiness predicates built from those unproved propositions.

The master now exposes only theorem-backed ingredients. Any later same-passage naturality theorem
must be derived independently; it is not inserted here as a premise.
-/

#check RhGap.ScientificRebuild20260829.preOff_twoChannel_zeroPrimeGap_rigidity
#check RhGap.ScientificRebuild20260828.tourPivotPrime_unique
#check RhGap.ScientificRebuild20260828.tourPivot_vonMangoldt_position_lock
#check RhGap.ScientificRebuild20260828.tourPivot_vonMangoldt_gap_lock

end RhGap.ScientificRebuild20260901

#print axioms RhGap.ScientificRebuild20260901.functionalMirror_gamma
#print axioms RhGap.ScientificRebuild20260901.TrueMemberContactCell.contacts_length
#print axioms RhGap.ScientificRebuild20260901.TrueMemberContactCell.recoversGamma
#print axioms RhGap.ScientificRebuild20260901.TrueMemberContactCell.recoversBeta
#print axioms RhGap.ScientificRebuild20260901.TrueMemberContactCell.contactWidth
#print axioms RhGap.ScientificRebuild20260901.offMirror_leftContact_ne
#print axioms RhGap.ScientificRebuild20260901.offMirror_rightContact_ne
#print axioms RhGap.ScientificRebuild20260901.offMirror_contactPair_deformation
#print axioms RhGap.ScientificRebuild20260901.offMirror_zeroHeightGap_but_lossless
#print axioms RhGap.ScientificRebuild20260901.off_creates_actual_ordered_zeroPassage
#print axioms RhGap.ScientificRebuild20260901.towerSpan_sub
#print axioms RhGap.ScientificRebuild20260901.threeZero_twoGap_tower_prime_rigidity
#print axioms RhGap.ScientificRebuild20260901.threeZero_twoGap_span_laws
#print axioms RhGap.ScientificRebuild20260901.master_has_exactly_99_constraints
#print axioms RhGap.ScientificRebuild20260901.master_has_exactly_99_evidence_rows
