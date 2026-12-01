/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

/-
Copyright (c) 2026 csim-cognitive-labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: csim-cognitive-labs, OpenAI
-/

import RhGapCriterion.ScientificRebuild20260828.VonMangoldtRigidGrammar
import RhGapCriterion.TrueZeroTangentContactGeometry
import RhGapCriterion.Round26EDTrueZeroFullRigidityIntegration
import RhGapCriterion.SemanticTransportClosure20260821.FullyAlignedSameEventContext

/-!
# Scientific rebuild — member-sensitive reflection of one genuine zeta zero

There is no `OffZero` type here.  The subject is always

  rho : {z : C // IsNontrivialZetaZero z}

and `rho.re != 1/2` is only an additional proposition used in a contradiction branch.

The member-sensitive reflection is not the prime grammar itself.  It is the already compiled
true-zero return object `trueZeroQReturn`, i.e. the grammatical product multiplied by the
transport of the SAME genuine zero.  Tangent contacts recover the SAME member's beta/gamma.

No `zeroMemberState`, no synthetic .4/.6 point, no rank-zero/rank-prime law and no terminal
return equality are used.
-/

open Real Complex Finset BigOperators

noncomputable section

namespace RhGap.ScientificRebuild20260828

/-- A genuine OFF branch is still literally a genuine nontrivial zeta zero. -/
theorem offLine_is_still_true_zero
    (rho : {z : ℂ // RhGap.IsNontrivialZetaZero z})
    (_hoff : (rho : ℂ).re ≠ 1 / 2) :
    RhGap.IsNontrivialZetaZero (rho : ℂ) :=
  rho.property

/-- The member-sensitive grammatical reflection of a genuine zero on a prime block.
It is not a free structure: this is the existing exact `trueZeroQReturn`. -/
noncomputable def memberGrammarReflection
    (M N : ℕ) (rho : {z : ℂ // RhGap.IsNontrivialZetaZero z}) : ℂ :=
  RhGap.trueZeroQReturn M N rho

/-- Exact expansion: grammar factor times transport of the same genuine zero. -/
theorem memberGrammarReflection_def
    (M N : ℕ) (rho : {z : ℂ // RhGap.IsNontrivialZetaZero z}) :
    memberGrammarReflection M N rho
      = ((∏ n ∈ Finset.Ico M N, (1 - 2 * RhGap.cross n) : ℝ) : ℂ)
          * RhGap.trueZeroReturnTransport M N rho :=
  rfl

/-- Exact analytic realization of that same reflection in the twisted harmonic Tower. -/
theorem memberGrammarReflection_eq_tower
    {M N : ℕ} (hM : 2 ≤ M) (hMN : M ≤ N)
    (rho : {z : ℂ // RhGap.IsNontrivialZetaZero z}) :
    memberGrammarReflection M N rho
      = RhGap.twistedTowerCharacter N (rho : ℂ)
          / RhGap.twistedTowerCharacter M (rho : ℂ) := by
  unfold memberGrammarReflection
  exact RhGap.trueZeroQReturn_eq hM hMN rho

/-- At a genuine return of the prime grammar factor, the reflected object becomes exactly the
same-zero transport.  This theorem does NOT assert that the transport equals one. -/
theorem memberGrammarReflection_at_primeGrammarReturn
    {M N : ℕ}
    (rho : {z : ℂ // RhGap.IsNontrivialZetaZero z})
    (hret : (∏ n ∈ Finset.Ico M N, (1 - 2 * RhGap.cross n)) = 1) :
    memberGrammarReflection M N rho = RhGap.trueZeroReturnTransport M N rho := by
  rw [memberGrammarReflection_def, hret]
  simp

/-- Its norm reads the radial coordinate beta-1/2 exactly. -/
theorem norm_memberGrammarReflection
    {M N : ℕ} (hM : 2 ≤ M) (hMN : M ≤ N)
    (rho : {z : ℂ // RhGap.IsNontrivialZetaZero z}) :
    ‖memberGrammarReflection M N rho‖
      = ((RhGap.p N : ℝ) / (RhGap.p M : ℝ))
          ^ (-((rho : ℂ).re - 1 / 2)) := by
  unfold memberGrammarReflection
  exact RhGap.norm_trueZeroQReturn hM hMN rho

/-- One true tangent contact plus the same true height recovers beta exactly. -/
theorem trueZero_beta_from_contact
    (rho : {z : ℂ // RhGap.IsNontrivialZetaZero z})
    (hbeta : (rho : ℂ).re ≠ 0) (hgamma : (rho : ℂ).im ≠ 0) (k : Int) :
    (rho : ℂ).re
      = (rho : ℂ).im /
          Real.tan ((rho : ℂ).im * Real.log (RhGap.trueZeroTangentContact rho k)) := by
  unfold RhGap.trueZeroTangentContact
  exact RhGap.beta_eq_gamma_div_tan_tangentContact hbeta hgamma k

/-- A true contact pair of the same member recovers gamma exactly. -/
theorem trueZero_gamma_from_contact_pair
    (rho : {z : ℂ // RhGap.IsNontrivialZetaZero z})
    (hgamma : (rho : ℂ).im ≠ 0) {m : Nat} (hm : 1 ≤ m) (k : Int) :
    RhGap.e44RecoveredGamma
        (RhGap.trueZeroTangentContact rho k)
        (RhGap.trueZeroTangentStageRight rho k m) m
      = (rho : ℂ).im := by
  unfold RhGap.trueZeroTangentContact RhGap.trueZeroTangentStageRight
  exact RhGap.e44RecoveredGamma_tangentStage hgamma hm k

/-- The same true contact pair satisfies the corrected all-stage E44 law. -/
theorem trueZero_corrected_E44
    (rho : {z : ℂ // RhGap.IsNontrivialZetaZero z})
    (hgamma_pos : 0 < (rho : ℂ).im) {m : Nat} (hm : 1 ≤ m) (k : Int) :
    RhGap.E44TangentEliminatedLaw
      (RhGap.trueZeroTangentContact rho k)
      (RhGap.trueZeroTangentStageRight rho k m) m
      (rho : ℂ).re :=
  RhGap.trueZero_tangentStage_satisfies_corrected_E44 rho hgamma_pos hm k

/-- The same pair recovers beta exactly. -/
theorem trueZero_beta_from_contact_pair
    (rho : {z : ℂ // RhGap.IsNontrivialZetaZero z})
    (hbeta : (rho : ℂ).re ≠ 0) (hgamma_pos : 0 < (rho : ℂ).im)
    {m : Nat} (hm : 1 ≤ m) (k : Int) :
    RhGap.e44TangentRecoveredBeta
      (RhGap.trueZeroTangentContact rho k)
      (RhGap.trueZeroTangentStageRight rho k m) m
      = (rho : ℂ).re := by
  exact RhGap.e44TangentRecoveredBeta_eq hm hbeta
    (trueZero_corrected_E44 rho hgamma_pos hm k)

/-- Member and true functional mirror have different same-index contacts under genuine OFF. -/
theorem trueOffLine_contact_ne_mirror
    (rho : {z : ℂ // RhGap.IsNontrivialZetaZero z})
    (hgamma_pos : 0 < (rho : ℂ).im)
    (hoff : (rho : ℂ).re ≠ 1 / 2) (k : Int) :
    RhGap.trueZeroTangentContact rho k
      ≠ RhGap.trueZeroTangentContact (RhGap.reflectConjZero rho) k := by
  simpa using RhGap.trueOffline_tangentContact_ne_mirror rho hgamma_pos hoff k

/-- Contact-to-prime comparison keeps the literal same zero.  The prime index is an input;
there is no hidden zero-rank/prime-rank identification. -/
theorem trueZero_contact_to_prime_cocycle
    (rho : {z : ℂ // RhGap.IsNontrivialZetaZero z}) (k : Int) (n : Nat) :
    RhGap.transformedZeroScaleCocycle (rho : ℂ)
        (RhGap.trueZeroTangentContact rho k) (RhGap.p n : ℝ)
      = RhGap.towerCharacter (RhGap.p n : ℝ) (rho : ℂ)
          / RhGap.towerCharacter (RhGap.trueZeroTangentContact rho k) (rho : ℂ) :=
  RhGap.trueZero_tangentContact_to_prime_cocycle rho k n

end RhGap.ScientificRebuild20260828

#print axioms RhGap.ScientificRebuild20260828.offLine_is_still_true_zero
#print axioms RhGap.ScientificRebuild20260828.memberGrammarReflection_eq_tower
#print axioms RhGap.ScientificRebuild20260828.memberGrammarReflection_at_primeGrammarReturn
#print axioms RhGap.ScientificRebuild20260828.norm_memberGrammarReflection
#print axioms RhGap.ScientificRebuild20260828.trueZero_beta_from_contact
#print axioms RhGap.ScientificRebuild20260828.trueZero_gamma_from_contact_pair
#print axioms RhGap.ScientificRebuild20260828.trueZero_beta_from_contact_pair
#print axioms RhGap.ScientificRebuild20260828.trueOffLine_contact_ne_mirror
