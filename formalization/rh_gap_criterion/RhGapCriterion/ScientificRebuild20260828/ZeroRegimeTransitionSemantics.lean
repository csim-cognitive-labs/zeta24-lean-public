/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

/-
Copyright (c) 2026 csim-cognitive-labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: csim-cognitive-labs, OpenAI
-/

import RhGapCriterion.ScientificRebuild20260828.ZeroFamilyToolFoundation

/-!
# Semantic transition from trivial to nontrivial zeta zeros

E44 is not introduced here as an object or as a second zero structure.  The only objects are the
actual zeta zeros already present in the repository.  The formulas are relations that read their
coordinates.

The family change is simultaneous:

* trivial beta is one of the negative even values and gamma is zero;
* nontrivial beta lies in `(0,1)` and gamma is nonzero;
* the trivial relation has one finite left scale and an open/compactified right direction;
* the nontrivial tangent relation has two finite positive scales;
* in the nontrivial regime the same pair of scales recovers both gamma and beta.

No critical-line value is assumed in this transition theorem.
-/

open Complex Real

noncomputable section

namespace RhGap.ScientificRebuild20260828

/-- Finite left scale in the zero-height trivial relation. -/
noncomputable def trivialRelationLeft (n m : ℕ) : ℝ :=
  Real.exp ((m : ℝ) / (RhGap.trivialZetaZeroAt n).re)

/-- Readout of beta from the finite side of the zero-height boundary relation. -/
noncomputable def trivialRelationRecoveredBeta (L : ℝ) (m : ℕ) : ℝ :=
  (m : ℝ) / Real.log L

/-- Exact beta domain separation between the two genuine zeta-zero families. -/
theorem zeroFamilies_beta_domains
    (n : ℕ) (rho : {z : ℂ // RhGap.IsNontrivialZetaZero z}) :
    (RhGap.trivialZetaZeroAt n).re = -2 * ((n + 1 : ℕ) : ℝ)
      ∧ (RhGap.trivialZetaZeroAt n).re < 0
      ∧ 0 < (rho : ℂ).re
      ∧ (rho : ℂ).re < 1 := by
  have hstrip := RhGap.isNontrivialZetaZero_re_mem_Ioo rho.property
  exact ⟨trivialZero_re n, trivialZero_re_lt_zero n, hstrip.1, hstrip.2⟩

/-- Exact height regime separation. -/
theorem zeroFamilies_height_domains
    (n : ℕ) (rho : {z : ℂ // RhGap.IsNontrivialZetaZero z}) :
    (RhGap.trivialZetaZeroAt n).im = 0
      ∧ (rho : ℂ).im ≠ 0 :=
  ⟨trivialZero_im n, RhGap.nontrivial_zeta_zero_im_ne_zero rho.property⟩

/-- The zero-height trivial relation still recovers its actual negative beta from its finite
left scale. -/
theorem trivialRelation_recovers_beta
    (n : ℕ) {m : ℕ} (hm : 1 ≤ m) :
    trivialRelationRecoveredBeta (trivialRelationLeft n m) m
      = (RhGap.trivialZetaZeroAt n).re := by
  unfold trivialRelationRecoveredBeta trivialRelationLeft
  rw [Real.log_exp]
  have hm0Nat : m ≠ 0 := by omega
  have hm0 : (m : ℝ) ≠ 0 := by exact_mod_cast hm0Nat
  have hb0 : (RhGap.trivialZetaZeroAt n).re ≠ 0 :=
    ne_of_lt (trivialZero_re_lt_zero n)
  field_simp

/-- In the nontrivial regime a positive-stage finite contact pair recovers the actual beta. -/
theorem nontrivialRelation_recovers_beta
    (rho : {z : ℂ // RhGap.IsNontrivialZetaZero z})
    (k : ℤ) {m : ℕ} (hm : 1 ≤ m) :
    RhGap.e44TangentRecoveredBeta
      (nontrivialContactSignature k m rho).1
      (nontrivialContactSignature k m rho).2 m
      = (rho : ℂ).re :=
  nontrivialContactSignature_recoversBeta rho k hm

/-- The same finite contact pair recovers the actual nonzero height. -/
theorem nontrivialRelation_recovers_height
    (rho : {z : ℂ // RhGap.IsNontrivialZetaZero z})
    (k : ℤ) {m : ℕ} (hm : 1 ≤ m) :
    RhGap.e44RecoveredGamma
      (nontrivialContactSignature k m rho).1
      (nontrivialContactSignature k m rho).2 m
      = (rho : ℂ).im :=
  nontrivialContactSignature_recoversGamma rho k hm

/-- Single theorem collecting the simultaneous regime change without introducing an E44 object. -/
theorem zeroRegimeTransition_joint_constraints
    (n : ℕ)
    (rho : {z : ℂ // RhGap.IsNontrivialZetaZero z})
    (k : ℤ) {m : ℕ} (hm : 1 ≤ m) :
    (RhGap.trivialZetaZeroAt n).re = -2 * ((n + 1 : ℕ) : ℝ)
      ∧ (RhGap.trivialZetaZeroAt n).re < 0
      ∧ 0 < (rho : ℂ).re
      ∧ (rho : ℂ).re < 1
      ∧ (RhGap.trivialZetaZeroAt n).im = 0
      ∧ (rho : ℂ).im ≠ 0
      ∧ trivialRelationRecoveredBeta (trivialRelationLeft n m) m
          = (RhGap.trivialZetaZeroAt n).re
      ∧ RhGap.e44TangentRecoveredBeta
          (nontrivialContactSignature k m rho).1
          (nontrivialContactSignature k m rho).2 m
          = (rho : ℂ).re
      ∧ RhGap.e44RecoveredGamma
          (nontrivialContactSignature k m rho).1
          (nontrivialContactSignature k m rho).2 m
          = (rho : ℂ).im := by
  have hb := zeroFamilies_beta_domains n rho
  have hg := zeroFamilies_height_domains n rho
  exact ⟨hb.1, hb.2.1, hb.2.2.1, hb.2.2.2,
    hg.1, hg.2,
    trivialRelation_recovers_beta n hm,
    nontrivialRelation_recovers_beta rho k hm,
    nontrivialRelation_recovers_height rho k hm⟩

end RhGap.ScientificRebuild20260828

#print axioms RhGap.ScientificRebuild20260828.zeroFamilies_beta_domains
#print axioms RhGap.ScientificRebuild20260828.zeroFamilies_height_domains
#print axioms RhGap.ScientificRebuild20260828.trivialRelation_recovers_beta
#print axioms RhGap.ScientificRebuild20260828.nontrivialRelation_recovers_beta
#print axioms RhGap.ScientificRebuild20260828.zeroRegimeTransition_joint_constraints
