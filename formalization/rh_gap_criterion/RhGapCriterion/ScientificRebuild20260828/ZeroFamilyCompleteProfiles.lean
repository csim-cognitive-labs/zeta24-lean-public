/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

/-
Copyright (c) 2026 csim-cognitive-labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: csim-cognitive-labs, OpenAI
-/

import RhGapCriterion.ScientificRebuild20260828.ZeroRegimeTransitionSemantics
import RhGapCriterion.TrueZeroQuartet

/-!
# Complete zero-family profiles — PRE-PROOF layer

This file is deliberately upstream of every RH determinacy/closure argument.
It does not prove RH and it does not define a replacement zero object.

The canonical zero objects remain exactly:

* `RhGap.trivialZetaZeroAt n` for the trivial family;
* `{z : ℂ // RhGap.IsNontrivialZetaZero z}` for the nontrivial family;
* `RhGap.TrueZeroQuartet` only when an actual nontrivial zero is assumed off the critical line.

The purpose of the structures below is only to package, BEFORE the proof, all characteristics
that later reasoning is allowed to use.  No desired conclusion is hidden in a field.

Important semantic separation:

* the implementation fact `tangentContact beta 0 k = 1` is a totalisation property of the
  interior tangent formula at height zero; it is NOT used here as the defining contact geometry
  of a trivial zero;
* the trivial family instead carries its genuine zero-height/boundary relation through
  `trivialRelationLeft` and `trivialRelationRecoveredBeta`;
* the nontrivial family carries its two finite tangent contacts, exact height/real-coordinate
  recovery, conjugation/reflection symmetries, multiplicity and Tower behaviour;
* an OFF nontrivial member carries the full four-member quartet before any later argument.
-/

open Complex Real
open scoped ComplexConjugate

noncomputable section

namespace RhGap.ScientificRebuild20260828

/-! ## 1. Trivial family: complete certified profile -/

structure TrivialZeroProfile (n : ℕ) : Prop where
  zerohood : riemannZeta (RhGap.trivialZetaZeroAt n) = 0
  triviality : RhGap.IsTrivialZetaZero (RhGap.trivialZetaZeroAt n)
  beta_exact :
    (RhGap.trivialZetaZeroAt n).re = -2 * ((n + 1 : ℕ) : ℝ)
  beta_negative : (RhGap.trivialZetaZeroAt n).re < 0
  gamma_zero : (RhGap.trivialZetaZeroAt n).im = 0
  multiplicity_one : RhGap.zetaZeroMultiplicity (RhGap.trivialZetaZeroAt n) = 1
  conjugation_fixed :
    (starRingEnd ℂ) (RhGap.trivialZetaZeroAt n) = RhGap.trivialZetaZeroAt n
  functional_reflection_not_zero :
    riemannZeta (1 - (starRingEnd ℂ) (RhGap.trivialZetaZeroAt n)) ≠ 0
  completed_zeta_nonzero :
    completedRiemannZeta (RhGap.trivialZetaZeroAt n) ≠ 0
  boundary_beta_recovery :
    ∀ {m : ℕ}, 1 ≤ m →
      trivialRelationRecoveredBeta (trivialRelationLeft n m) m
        = (RhGap.trivialZetaZeroAt n).re
  tower_nonunitary :
    ∀ {P : ℝ}, 1 < P →
      ‖RhGap.towerCharacter P (RhGap.trivialZetaZeroAt n)‖ ≠ 1

/-- Every canonical trivial zero has the complete pre-proof profile. -/
theorem trivialZero_complete_profile (n : ℕ) : TrivialZeroProfile n := by
  refine ⟨RhGap.riemannZeta_trivialZetaZeroAt n,
    trivialZero_isTrivial n,
    trivialZero_re n,
    trivialZero_re_lt_zero n,
    trivialZero_im n,
    RhGap.zetaZeroMultiplicity_trivialZetaZeroAt n,
    trivialZero_conj_eq_self n,
    trivialZero_functionalReflect_not_zetaZero n,
    RhGap.completedRiemannZeta_trivialZetaZeroAt_ne_zero n,
    ?_, ?_⟩
  · intro m hm
    exact trivialRelation_recovers_beta n hm
  · intro P hP
    exact trivialZero_tower_not_unitary hP n

/-! ## 2. Nontrivial family: complete certified profile -/

structure NontrivialZeroProfile
    (rho : {z : ℂ // RhGap.IsNontrivialZetaZero z}) : Prop where
  zerohood : riemannZeta (rho : ℂ) = 0
  not_trivial : ¬ RhGap.IsTrivialZetaZero (rho : ℂ)
  not_pole : (rho : ℂ) ≠ 1
  beta_positive : 0 < (rho : ℂ).re
  beta_lt_one : (rho : ℂ).re < 1
  gamma_nonzero : (rho : ℂ).im ≠ 0
  multiplicity_positive : 0 < RhGap.zetaZeroMultiplicity (rho : ℂ)

  conjugate_nontrivial :
    RhGap.IsNontrivialZetaZero ((starRingEnd ℂ) (rho : ℂ))

  reflection_nontrivial :
    RhGap.IsNontrivialZetaZero (RhGap.reflectConjZero rho : ℂ)
  reflection_same_height :
    (RhGap.reflectConjZero rho : ℂ).im = (rho : ℂ).im
  reflection_complementary_beta :
    (RhGap.reflectConjZero rho : ℂ).re = 1 - (rho : ℂ).re
  reflection_same_multiplicity :
    RhGap.zetaZeroMultiplicity (RhGap.reflectConjZero rho : ℂ)
      = RhGap.zetaZeroMultiplicity (rho : ℂ)
  reflection_fixed_iff_central :
    RhGap.reflectConjZero rho = rho ↔ (rho : ℂ).re = 1 / 2

  contact_width_from_height :
    ∀ (k : ℤ) (m : ℕ),
      RhGap.e44Delta
          (RhGap.trueZeroTangentContact rho k)
          (RhGap.trueZeroTangentStageRight rho k m)
        = (m : ℝ) * Real.pi / (rho : ℂ).im
  beta_from_height_and_left_contact :
    ∀ (k : ℤ),
      (rho : ℂ).re =
        (rho : ℂ).im /
          Real.tan ((rho : ℂ).im * Real.log (RhGap.trueZeroTangentContact rho k))
  contact_pair_recovers_height :
    ∀ (k : ℤ) {m : ℕ}, 1 ≤ m →
      RhGap.e44RecoveredGamma
        (nontrivialContactSignature k m rho).1
        (nontrivialContactSignature k m rho).2 m
        = (rho : ℂ).im
  contact_pair_recovers_beta :
    ∀ (k : ℤ) {m : ℕ}, 1 ≤ m →
      RhGap.e44TangentRecoveredBeta
        (nontrivialContactSignature k m rho).1
        (nontrivialContactSignature k m rho).2 m
        = (rho : ℂ).re

  tower_unitary_iff_central :
    ∀ {P : ℝ}, 1 < P →
      (‖RhGap.towerCharacter P (rho : ℂ)‖ = 1 ↔ (rho : ℂ).re = 1 / 2)
  tower_reflection :
    ∀ {P : ℝ}, 0 < P →
      RhGap.towerCharacter P (RhGap.reflectConjZero rho : ℂ)
        = ((starRingEnd ℂ) (RhGap.towerCharacter P (rho : ℂ)))⁻¹

/-- Every genuine nontrivial zero has the complete pre-proof profile. -/
theorem nontrivialZero_complete_profile
    (rho : {z : ℂ // RhGap.IsNontrivialZetaZero z}) :
    NontrivialZeroProfile rho := by
  have hbase := nontrivialZero_complete_foundation rho
  have href := nontrivialZero_reflection_foundation rho
  refine ⟨hbase.1,
    hbase.2.1,
    hbase.2.2.1,
    hbase.2.2.2.1,
    hbase.2.2.2.2.1,
    hbase.2.2.2.2.2.1,
    hbase.2.2.2.2.2.2,
    nontrivialZero_conjugate_isNontrivial rho,
    href.1,
    href.2.1,
    href.2.2.1,
    href.2.2.2.1,
    href.2.2.2.2,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro k m
    unfold RhGap.trueZeroTangentContact RhGap.trueZeroTangentStageRight
    exact RhGap.e44Delta_tangentStage
      (RhGap.nontrivial_zeta_zero_im_ne_zero rho.property) k m
  · intro k
    unfold RhGap.trueZeroTangentContact
    have hstrip := RhGap.isNontrivialZetaZero_re_mem_Ioo rho.property
    exact RhGap.beta_eq_gamma_div_tan_tangentContact
      (ne_of_gt hstrip.1)
      (RhGap.nontrivial_zeta_zero_im_ne_zero rho.property) k
  · intro k m hm
    exact nontrivialContactSignature_recoversGamma rho k hm
  · intro k m hm
    exact nontrivialContactSignature_recoversBeta rho k hm
  · intro P hP
    exact nontrivialZero_tower_unitary_iff_critical hP rho
  · intro P hP
    exact nontrivialZero_tower_reflection hP rho

/-- Family-level constraint, available before the proof: at fixed branch and positive stage,
the complete finite contact pair identifies a genuine nontrivial zero member injectively. -/
theorem nontrivial_family_contact_pair_injective
    (k : ℤ) {m : ℕ} (hm : 1 ≤ m) :
    Function.Injective (nontrivialContactSignature k m) :=
  nontrivialContactSignature_injective k hm

/-! ## 3. OFF family: complete quartet profile, still PRE-PROOF -/

structure OffLineQuartetProfile (Q : RhGap.TrueZeroQuartet) : Prop where
  seed_zero : RhGap.IsNontrivialZetaZero (Q.seed : ℂ)
  seed_offline : (Q.seed : ℂ).re ≠ 1 / 2
  seed_gamma_nonzero : (Q.seed : ℂ).im ≠ 0

  same_height_mirror_zero :
    RhGap.IsNontrivialZetaZero (Q.sameHeightMirror : ℂ)
  conjugate_zero : RhGap.IsNontrivialZetaZero (Q.conjugateMember : ℂ)
  opposite_height_mirror_zero :
    RhGap.IsNontrivialZetaZero (Q.oppositeHeightMirror : ℂ)

  same_height_mirror_gamma :
    (Q.sameHeightMirror : ℂ).im = (Q.seed : ℂ).im
  conjugate_gamma :
    (Q.conjugateMember : ℂ).im = -(Q.seed : ℂ).im
  opposite_height_mirror_gamma :
    (Q.oppositeHeightMirror : ℂ).im = -(Q.seed : ℂ).im

  same_height_mirror_beta :
    (Q.sameHeightMirror : ℂ).re = 1 - (Q.seed : ℂ).re
  conjugate_beta :
    (Q.conjugateMember : ℂ).re = (Q.seed : ℂ).re
  opposite_height_mirror_beta :
    (Q.oppositeHeightMirror : ℂ).re = 1 - (Q.seed : ℂ).re

  four_members_distinct :
    Q.seed ≠ Q.conjugateMember
      ∧ Q.seed ≠ Q.sameHeightMirror
      ∧ Q.seed ≠ Q.oppositeHeightMirror
      ∧ Q.conjugateMember ≠ Q.sameHeightMirror
      ∧ Q.conjugateMember ≠ Q.oppositeHeightMirror
      ∧ Q.sameHeightMirror ≠ Q.oppositeHeightMirror
  orbit_card_four : Q.members.card = 4
  multiplicities_equal :
    RhGap.zetaZeroMultiplicity (Q.conjugateMember : ℂ)
        = RhGap.zetaZeroMultiplicity (Q.seed : ℂ)
      ∧ RhGap.zetaZeroMultiplicity (Q.sameHeightMirror : ℂ)
        = RhGap.zetaZeroMultiplicity (Q.seed : ℂ)
      ∧ RhGap.zetaZeroMultiplicity (Q.oppositeHeightMirror : ℂ)
        = RhGap.zetaZeroMultiplicity (Q.seed : ℂ)

/-- Every genuine OFF nontrivial zero carries the complete four-member profile before any
later localization/determinacy argument. -/
theorem offlineQuartet_complete_profile
    (Q : RhGap.TrueZeroQuartet) : OffLineQuartetProfile Q := by
  exact ⟨Q.seed.property,
    Q.offLine,
    Q.seed_im_ne_zero,
    Q.sameHeightMirror.property,
    Q.conjugateMember.property,
    Q.oppositeHeightMirror.property,
    Q.sameHeightMirror_im,
    Q.conjugateMember_im,
    Q.oppositeHeightMirror_im,
    Q.sameHeightMirror_re,
    Q.conjugateMember_re,
    Q.oppositeHeightMirror_re,
    Q.four_members_pairwise_distinct,
    Q.members_card_eq_four,
    Q.all_four_multiplicities_equal⟩

/-! ## 4. Simultaneous trivial/nontrivial regime ledger -/

/-- Single pre-proof theorem collecting the family split without asserting criticality. -/
theorem zeroFamilies_complete_preproof_ledger
    (n : ℕ)
    (rho : {z : ℂ // RhGap.IsNontrivialZetaZero z}) :
    TrivialZeroProfile n ∧ NontrivialZeroProfile rho :=
  ⟨trivialZero_complete_profile n, nontrivialZero_complete_profile rho⟩

end RhGap.ScientificRebuild20260828

#print axioms RhGap.ScientificRebuild20260828.trivialZero_complete_profile
#print axioms RhGap.ScientificRebuild20260828.nontrivialZero_complete_profile
#print axioms RhGap.ScientificRebuild20260828.nontrivial_family_contact_pair_injective
#print axioms RhGap.ScientificRebuild20260828.offlineQuartet_complete_profile
#print axioms RhGap.ScientificRebuild20260828.zeroFamilies_complete_preproof_ledger
