/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

/-
Copyright (c) 2026 csim-cognitive-labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: csim-cognitive-labs, OpenAI
-/

import RhGapCriterion.ZetaTrivialZeroSimplicityP4_5
import RhGapCriterion.Round26B4ConstellationReflectionInvolution
import RhGapCriterion.TrueZeroTangentContactGeometry
import RhGapCriterion.Round26DHTowerSpectralCharacter

/-!
# Zero-family tool foundation

This module is intentionally BEFORE every OFF-line contradiction branch.

It classifies the two genuine zeta-zero families with the SAME tools that are used later:
zerohood, trivial/nontrivial type, real coordinate, height, multiplicity, conjugation,
functional reflection, tangent contacts, corrected E44 recovery and Tower character.

The point is not to invent a new zero object.  The canonical existing objects remain

* `trivialZetaZeroAt n` for trivial zeros;
* `{z : ℂ // IsNontrivialZetaZero z}` for nontrivial zeros.

The important domain distinction is now machine-visible:

* trivial zeros have height zero; their tangent-contact geometry collapses to the single scale
  `1`, so the positive-stage E44 inverse law is NOT an admissible coordinate inverse for that
  family;
* nontrivial zeros have nonzero height and lie in the open critical strip; a fixed positive-stage
  pair of tangent contacts recovers BOTH coordinates and is therefore injective;
* functional reflection is not an internal symmetry of the trivial zero family, while
  `reflectConjZero` is a total involution on the nontrivial family and its fixed points are
  exactly the critical line.

No `Re rho != 1/2` hypothesis occurs in this foundation.
-/

open Complex Real
open scoped ComplexConjugate

noncomputable section

namespace RhGap.ScientificRebuild20260828

/-! ## 1. Trivial zeros: exact canonical family -/

@[simp] theorem trivialZero_re (n : ℕ) :
    (RhGap.trivialZetaZeroAt n).re = -2 * ((n + 1 : ℕ) : ℝ) := by
  simp [RhGap.trivialZetaZeroAt]

@[simp] theorem trivialZero_im (n : ℕ) :
    (RhGap.trivialZetaZeroAt n).im = 0 := by
  simp [RhGap.trivialZetaZeroAt]

 theorem trivialZero_re_lt_zero (n : ℕ) :
    (RhGap.trivialZetaZeroAt n).re < 0 := by
  rw [trivialZero_re]
  have hn : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
  nlinarith

theorem trivialZero_isTrivial (n : ℕ) :
    RhGap.IsTrivialZetaZero (RhGap.trivialZetaZeroAt n) := by
  refine ⟨n, ?_⟩
  simp [RhGap.trivialZetaZeroAt]

 theorem trivialZero_notNontrivial (n : ℕ) :
    ¬ RhGap.IsNontrivialZetaZero (RhGap.trivialZetaZeroAt n) := by
  intro h
  exact h.2.1 (trivialZero_isTrivial n)

 theorem trivialZero_complete_foundation (n : ℕ) :
    riemannZeta (RhGap.trivialZetaZeroAt n) = 0
      ∧ RhGap.IsTrivialZetaZero (RhGap.trivialZetaZeroAt n)
      ∧ (RhGap.trivialZetaZeroAt n).im = 0
      ∧ (RhGap.trivialZetaZeroAt n).re < 0
      ∧ RhGap.zetaZeroMultiplicity (RhGap.trivialZetaZeroAt n) = 1
      ∧ completedRiemannZeta (RhGap.trivialZetaZeroAt n) ≠ 0 := by
  exact ⟨RhGap.riemannZeta_trivialZetaZeroAt n,
    trivialZero_isTrivial n,
    trivialZero_im n,
    trivialZero_re_lt_zero n,
    RhGap.zetaZeroMultiplicity_trivialZetaZeroAt n,
    RhGap.completedRiemannZeta_trivialZetaZeroAt_ne_zero n⟩

/-- Trivial zeros are real, so conjugation fixes each one. -/
@[simp] theorem trivialZero_conj_eq_self (n : ℕ) :
    (starRingEnd ℂ) (RhGap.trivialZetaZeroAt n) = RhGap.trivialZetaZeroAt n := by
  apply Complex.ext <;> simp [RhGap.trivialZetaZeroAt]

/-- Functional reflection of a trivial zeta zero lies in the non-vanishing half-plane.
Hence the functional reflection is NOT an internal symmetry of the trivial-zero family. -/
theorem trivialZero_functionalReflect_not_zetaZero (n : ℕ) :
    riemannZeta (1 - (starRingEnd ℂ) (RhGap.trivialZetaZeroAt n)) ≠ 0 := by
  apply riemannZeta_ne_zero_of_one_le_re
  simp [RhGap.trivialZetaZeroAt]
  positivity

/-! ## 2. Tangent/E44 qualification on the zero-height family -/

/-- At height zero the existing tangent-contact formula is totalized by Lean to the unique
scale `1`.  This is a DOMAIN-DEGENERATION theorem, not a physical contact law for trivial zeros. -/
@[simp] theorem tangentContact_zeroHeight (beta : ℝ) (k : ℤ) :
    RhGap.tangentContact beta 0 k = 1 := by
  simp [RhGap.tangentContact, RhGap.tangentPhase]

@[simp] theorem tangentStageRight_zeroHeight (beta : ℝ) (k : ℤ) (m : ℕ) :
    RhGap.tangentStageRight beta 0 k m = 1 := by
  simp [RhGap.tangentStageRight, tangentContact_zeroHeight]

@[simp] theorem trivialZero_tangentContact_eq_one (n : ℕ) (k : ℤ) :
    RhGap.tangentContact
      (RhGap.trivialZetaZeroAt n).re (RhGap.trivialZetaZeroAt n).im k = 1 := by
  rw [trivialZero_im]
  exact tangentContact_zeroHeight _ _

@[simp] theorem trivialZero_tangentStageRight_eq_one
    (n : ℕ) (k : ℤ) (m : ℕ) :
    RhGap.tangentStageRight
      (RhGap.trivialZetaZeroAt n).re (RhGap.trivialZetaZeroAt n).im k m = 1 := by
  rw [trivialZero_im]
  exact tangentStageRight_zeroHeight _ _ _

 theorem trivialZero_contactDelta_eq_zero
    (n : ℕ) (k : ℤ) (m : ℕ) :
    RhGap.e44Delta
      (RhGap.tangentContact
        (RhGap.trivialZetaZeroAt n).re (RhGap.trivialZetaZeroAt n).im k)
      (RhGap.tangentStageRight
        (RhGap.trivialZetaZeroAt n).re (RhGap.trivialZetaZeroAt n).im k m)
      = 0 := by
  simp [RhGap.e44Delta]

 theorem trivialZero_contactRecoveredGamma_eq_zero
    (n : ℕ) (k : ℤ) (m : ℕ) :
    RhGap.e44RecoveredGamma
      (RhGap.tangentContact
        (RhGap.trivialZetaZeroAt n).re (RhGap.trivialZetaZeroAt n).im k)
      (RhGap.tangentStageRight
        (RhGap.trivialZetaZeroAt n).re (RhGap.trivialZetaZeroAt n).im k m) m
      = 0 := by
  simp [RhGap.e44RecoveredGamma, RhGap.e44Delta]

 theorem trivialZero_contactRecoveredBeta_eq_zero
    (n : ℕ) (k : ℤ) (m : ℕ) :
    RhGap.e44TangentRecoveredBeta
      (RhGap.tangentContact
        (RhGap.trivialZetaZeroAt n).re (RhGap.trivialZetaZeroAt n).im k)
      (RhGap.tangentStageRight
        (RhGap.trivialZetaZeroAt n).re (RhGap.trivialZetaZeroAt n).im k m) m
      = 0 := by
  simp [RhGap.e44TangentRecoveredBeta, RhGap.e44Delta]

/-- The degenerate zero-height contact pair cannot recover the actual negative real coordinate
of a trivial zero.  This formally prevents later code from applying the nontrivial E44 inverse
semantics to the trivial family. -/
theorem trivialZero_contactRecoveredBeta_ne_realPart
    (n : ℕ) (k : ℤ) (m : ℕ) :
    RhGap.e44TangentRecoveredBeta
      (RhGap.tangentContact
        (RhGap.trivialZetaZeroAt n).re (RhGap.trivialZetaZeroAt n).im k)
      (RhGap.tangentStageRight
        (RhGap.trivialZetaZeroAt n).re (RhGap.trivialZetaZeroAt n).im k m) m
      ≠ (RhGap.trivialZetaZeroAt n).re := by
  rw [trivialZero_contactRecoveredBeta_eq_zero]
  exact (ne_of_lt (trivialZero_re_lt_zero n)).symm

/-- At every positive stage, the collapsed trivial contact pair does NOT satisfy the corrected
E44 inverse law for the actual real coordinate of the trivial zero. -/
theorem trivialZero_no_positiveStage_correctedE44
    (n : ℕ) (k : ℤ) {m : ℕ} (hm : 1 ≤ m) :
    ¬ RhGap.E44TangentEliminatedLaw
      (RhGap.tangentContact
        (RhGap.trivialZetaZeroAt n).re (RhGap.trivialZetaZeroAt n).im k)
      (RhGap.tangentStageRight
        (RhGap.trivialZetaZeroAt n).re (RhGap.trivialZetaZeroAt n).im k m)
      m (RhGap.trivialZetaZeroAt n).re := by
  intro hLaw
  have hbeta : (RhGap.trivialZetaZeroAt n).re ≠ 0 :=
    ne_of_lt (trivialZero_re_lt_zero n)
  have hrec := RhGap.e44TangentRecoveredBeta_eq hm hbeta hLaw
  rw [trivialZero_contactRecoveredBeta_eq_zero] at hrec
  exact hbeta hrec.symm

/-! ## 3. Tower qualification on trivial zeros -/

/-- A trivial zeta zero is never unitary for the centered Tower character on a genuine scale
`P > 1`.  Zerohood alone therefore NEVER implies Tower unitarity. -/
theorem trivialZero_tower_not_unitary
    {P : ℝ} (hP : 1 < P) (n : ℕ) :
    ‖RhGap.towerCharacter P (RhGap.trivialZetaZeroAt n)‖ ≠ 1 := by
  intro hunit
  have hre := (RhGap.norm_towerCharacter_eq_one_iff hP
    (RhGap.trivialZetaZeroAt n)).mp hunit
  rw [trivialZero_re] at hre
  have hn : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
  nlinarith

/-! ## 4. Nontrivial zeros: unconditional family constraints -/

 theorem nontrivialZero_complete_foundation
    (rho : {z : ℂ // RhGap.IsNontrivialZetaZero z}) :
    riemannZeta (rho : ℂ) = 0
      ∧ ¬ RhGap.IsTrivialZetaZero (rho : ℂ)
      ∧ (rho : ℂ) ≠ 1
      ∧ 0 < (rho : ℂ).re
      ∧ (rho : ℂ).re < 1
      ∧ (rho : ℂ).im ≠ 0
      ∧ 0 < RhGap.zetaZeroMultiplicity (rho : ℂ) := by
  have hstrip := RhGap.isNontrivialZetaZero_re_mem_Ioo rho.property
  exact ⟨rho.property.1,
    rho.property.2.1,
    rho.property.2.2,
    hstrip.1,
    hstrip.2,
    RhGap.nontrivial_zeta_zero_im_ne_zero rho.property,
    RhGap.zetaZeroMultiplicity_pos rho.property.1⟩

/-- Conjugation is an internal symmetry of the nontrivial-zero family. -/
theorem nontrivialZero_conjugate_isNontrivial
    (rho : {z : ℂ // RhGap.IsNontrivialZetaZero z}) :
    RhGap.IsNontrivialZetaZero ((starRingEnd ℂ) (rho : ℂ)) := by
  exact (RhGap.isNontrivialZetaZero_conj_iff (rho : ℂ)).mpr rho.property

/-- Functional reflection-conjugation is a total internal involution on the nontrivial family.
This statement has NO OFF hypothesis. -/
theorem nontrivialZero_reflection_foundation
    (rho : {z : ℂ // RhGap.IsNontrivialZetaZero z}) :
    RhGap.IsNontrivialZetaZero (RhGap.reflectConjZero rho : ℂ)
      ∧ (RhGap.reflectConjZero rho : ℂ).im = (rho : ℂ).im
      ∧ (RhGap.reflectConjZero rho : ℂ).re = 1 - (rho : ℂ).re
      ∧ RhGap.zetaZeroMultiplicity (RhGap.reflectConjZero rho : ℂ)
          = RhGap.zetaZeroMultiplicity (rho : ℂ)
      ∧ (RhGap.reflectConjZero rho = rho ↔ (rho : ℂ).re = 1 / 2) := by
  exact ⟨(RhGap.reflectConjZero rho).property,
    RhGap.reflectConjZero_im rho,
    RhGap.reflectConjZero_re rho,
    RhGap.reflectConjZero_multiplicity rho,
    RhGap.reflectConjZero_eq_self_iff⟩

/-! ## 5. A fixed positive-stage contact pair is an injective nontrivial-zero observable -/

/-- Existing tangent tools, packaged only as a derived observable.  The zero object itself is
unchanged. -/
noncomputable def nontrivialContactSignature
    (k : ℤ) (m : ℕ)
    (rho : {z : ℂ // RhGap.IsNontrivialZetaZero z}) : ℝ × ℝ :=
  (RhGap.tangentContact (rho : ℂ).re (rho : ℂ).im k,
    RhGap.tangentStageRight (rho : ℂ).re (rho : ℂ).im k m)

 theorem nontrivialContactSignature_recoversGamma
    (rho : {z : ℂ // RhGap.IsNontrivialZetaZero z})
    (k : ℤ) {m : ℕ} (hm : 1 ≤ m) :
    RhGap.e44RecoveredGamma
      (nontrivialContactSignature k m rho).1
      (nontrivialContactSignature k m rho).2 m
      = (rho : ℂ).im := by
  unfold nontrivialContactSignature
  exact RhGap.e44RecoveredGamma_tangentStage
    (RhGap.nontrivial_zeta_zero_im_ne_zero rho.property) hm k

 theorem nontrivialContactSignature_satisfiesCorrectedE44
    (rho : {z : ℂ // RhGap.IsNontrivialZetaZero z})
    (k : ℤ) {m : ℕ} (hm : 1 ≤ m) :
    RhGap.E44TangentEliminatedLaw
      (nontrivialContactSignature k m rho).1
      (nontrivialContactSignature k m rho).2 m (rho : ℂ).re := by
  have hstrip := RhGap.isNontrivialZetaZero_re_mem_Ioo rho.property
  unfold nontrivialContactSignature
  exact RhGap.tangentStage_satisfies_E44TangentEliminatedLaw
    (ne_of_gt hstrip.1)
    (RhGap.nontrivial_zeta_zero_im_ne_zero rho.property)
    hm k

 theorem nontrivialContactSignature_recoversBeta
    (rho : {z : ℂ // RhGap.IsNontrivialZetaZero z})
    (k : ℤ) {m : ℕ} (hm : 1 ≤ m) :
    RhGap.e44TangentRecoveredBeta
      (nontrivialContactSignature k m rho).1
      (nontrivialContactSignature k m rho).2 m
      = (rho : ℂ).re := by
  have hstrip := RhGap.isNontrivialZetaZero_re_mem_Ioo rho.property
  exact RhGap.e44TangentRecoveredBeta_eq hm (ne_of_gt hstrip.1)
    (nontrivialContactSignature_satisfiesCorrectedE44 rho k hm)

/-- This is a major family-level fact: at any fixed contact index and positive stage, the pair
of true tangent contacts determines the complete nontrivial zero member. -/
theorem nontrivialContactSignature_injective
    (k : ℤ) {m : ℕ} (hm : 1 ≤ m) :
    Function.Injective (nontrivialContactSignature k m) := by
  intro rho sigma hsig
  have hL :
      RhGap.tangentContact (rho : ℂ).re (rho : ℂ).im k
        = RhGap.tangentContact (sigma : ℂ).re (sigma : ℂ).im k := by
    exact congrArg Prod.fst hsig
  have hR :
      RhGap.tangentStageRight (rho : ℂ).re (rho : ℂ).im k m
        = RhGap.tangentStageRight (sigma : ℂ).re (sigma : ℂ).im k m := by
    exact congrArg Prod.snd hsig
  have him : (rho : ℂ).im = (sigma : ℂ).im := by
    calc
      (rho : ℂ).im
          = RhGap.e44RecoveredGamma
              (nontrivialContactSignature k m rho).1
              (nontrivialContactSignature k m rho).2 m :=
                (nontrivialContactSignature_recoversGamma rho k hm).symm
      _ = RhGap.e44RecoveredGamma
              (nontrivialContactSignature k m sigma).1
              (nontrivialContactSignature k m sigma).2 m := by
                rw [hsig]
      _ = (sigma : ℂ).im := nontrivialContactSignature_recoversGamma sigma k hm
  have hre : (rho : ℂ).re = (sigma : ℂ).re := by
    calc
      (rho : ℂ).re
          = RhGap.e44TangentRecoveredBeta
              (nontrivialContactSignature k m rho).1
              (nontrivialContactSignature k m rho).2 m :=
                (nontrivialContactSignature_recoversBeta rho k hm).symm
      _ = RhGap.e44TangentRecoveredBeta
              (nontrivialContactSignature k m sigma).1
              (nontrivialContactSignature k m sigma).2 m := by
                rw [hsig]
      _ = (sigma : ℂ).re := nontrivialContactSignature_recoversBeta sigma k hm
  apply Subtype.ext
  exact Complex.ext hre him

/-- The same injective contact observable is reflection-invariant EXACTLY at the critical line.
This is a no-OFF formulation of the criticality detector. -/
theorem nontrivialContactSignature_reflect_eq_iff_critical
    (rho : {z : ℂ // RhGap.IsNontrivialZetaZero z})
    (k : ℤ) {m : ℕ} (hm : 1 ≤ m) :
    nontrivialContactSignature k m (RhGap.reflectConjZero rho)
        = nontrivialContactSignature k m rho
      ↔ (rho : ℂ).re = 1 / 2 := by
  constructor
  · intro h
    have hz : RhGap.reflectConjZero rho = rho :=
      nontrivialContactSignature_injective k hm h
    exact RhGap.reflectConjZero_eq_self_iff.mp hz
  · intro hcrit
    have hz : RhGap.reflectConjZero rho = rho :=
      RhGap.reflectConjZero_eq_self_iff.mpr hcrit
    rw [hz]

/-! ## 6. Tower qualification on nontrivial zeros -/

 theorem nontrivialZero_tower_unitary_iff_critical
    {P : ℝ} (hP : 1 < P)
    (rho : {z : ℂ // RhGap.IsNontrivialZetaZero z}) :
    ‖RhGap.towerCharacter P (rho : ℂ)‖ = 1
      ↔ (rho : ℂ).re = 1 / 2 :=
  RhGap.norm_towerCharacter_eq_one_iff hP (rho : ℂ)

 theorem nontrivialZero_tower_reflection
    {P : ℝ} (hP : 0 < P)
    (rho : {z : ℂ // RhGap.IsNontrivialZetaZero z}) :
    RhGap.towerCharacter P (RhGap.reflectConjZero rho : ℂ)
      = ((starRingEnd ℂ) (RhGap.towerCharacter P (rho : ℂ)))⁻¹ := by
  rw [RhGap.reflectConjZero_coe]
  exact RhGap.towerCharacter_reflect hP (rho : ℂ)

/-! ## 7. Consolidated family qualification -/

/-- The same later tools have fundamentally different certified domains on the two zero families.
This theorem is intentionally descriptive but fully theorem-backed. -/
theorem zeroFamily_tool_separation
    (n : ℕ)
    (rho : {z : ℂ // RhGap.IsNontrivialZetaZero z})
    (k : ℤ) {m : ℕ} (hm : 1 ≤ m) :
    (RhGap.trivialZetaZeroAt n).im = 0
      ∧ (rho : ℂ).im ≠ 0
      ∧ RhGap.zetaZeroMultiplicity (RhGap.trivialZetaZeroAt n) = 1
      ∧ 0 < RhGap.zetaZeroMultiplicity (rho : ℂ)
      ∧ RhGap.tangentContact
          (RhGap.trivialZetaZeroAt n).re (RhGap.trivialZetaZeroAt n).im k = 1
      ∧ RhGap.e44TangentRecoveredBeta
          (nontrivialContactSignature k m rho).1
          (nontrivialContactSignature k m rho).2 m = (rho : ℂ).re
      ∧ RhGap.E44TangentEliminatedLaw
          (nontrivialContactSignature k m rho).1
          (nontrivialContactSignature k m rho).2 m (rho : ℂ).re := by
  exact ⟨trivialZero_im n,
    RhGap.nontrivial_zeta_zero_im_ne_zero rho.property,
    RhGap.zetaZeroMultiplicity_trivialZetaZeroAt n,
    RhGap.zetaZeroMultiplicity_pos rho.property.1,
    trivialZero_tangentContact_eq_one n k,
    nontrivialContactSignature_recoversBeta rho k hm,
    nontrivialContactSignature_satisfiesCorrectedE44 rho k hm⟩

end RhGap.ScientificRebuild20260828

#print axioms RhGap.ScientificRebuild20260828.trivialZero_complete_foundation
#print axioms RhGap.ScientificRebuild20260828.trivialZero_functionalReflect_not_zetaZero
#print axioms RhGap.ScientificRebuild20260828.trivialZero_no_positiveStage_correctedE44
#print axioms RhGap.ScientificRebuild20260828.trivialZero_tower_not_unitary
#print axioms RhGap.ScientificRebuild20260828.nontrivialZero_complete_foundation
#print axioms RhGap.ScientificRebuild20260828.nontrivialZero_reflection_foundation
#print axioms RhGap.ScientificRebuild20260828.nontrivialContactSignature_recoversGamma
#print axioms RhGap.ScientificRebuild20260828.nontrivialContactSignature_recoversBeta
#print axioms RhGap.ScientificRebuild20260828.nontrivialContactSignature_injective
#print axioms RhGap.ScientificRebuild20260828.nontrivialContactSignature_reflect_eq_iff_critical
#print axioms RhGap.ScientificRebuild20260828.nontrivialZero_tower_unitary_iff_critical
#print axioms RhGap.ScientificRebuild20260828.zeroFamily_tool_separation
