/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

/-
Copyright (c) 2026 csim-cognitive-labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: csim-cognitive-labs, OpenAI
-/
import RhGapCriterion.TrueZeroQuartet
import RhGapCriterion.Round26AVReflectedDifferenceClosedForm
import RhGapCriterion.XiAGUnifiedExactInvariants
import RhGapCriterion.XiAGConcreteRightHalfDegree
import RhGapCriterion.XiAGTerminalClosureEquivalences

/-!
# Certified mirror signature of a genuine off-critical nontrivial zeta zero

This module formalizes one semantic statement and audits its exact logical strength.

For a genuine positive-height nontrivial zeta zero off the critical line, the already-proved
symmetries and counting infrastructure imply simultaneously:

* the full four-member symmetry orbit exists and has cardinal four;
* the centered first moment of that orbit vanishes;
* the common reflected phase cancels exactly at every positive real scale;
* the mirror quotient retains a strictly positive radial second moment;
* the analytic multiplicity is strictly positive;
* a positive integer right-half multiplicity footprint appears and, by monotonicity, persists at
  every larger height cutoff;
* the exact reflected Perron-row difference is eventually strictly increasing on consecutive
  prime scales.

These facts are mutually compatible consequences of OFF zerohood.  They are not, by themselves,
a contradiction.  The module therefore also proves the anti-circularity classification:

  "no genuine positive-height zero can carry this complete certified signature"

is equivalent to the Riemann Hypothesis.

No theorem below assumes RH, absence of OFF zeros, zero right-half count, global interlacing,
or a decaying raw-count bound in order to derive the signature.
-/

open Complex Finset
open scoped ComplexConjugate

noncomputable section

namespace RhGap

/-- The complete conjunction of mirror consequences retained by the current semantic doctrine. -/
def HasCertifiedMirrorOffSignature
    (ρ : {z : ℂ // IsNontrivialZetaZero z}) : Prop :=
  0 < (ρ : ℂ).im ∧
  (ρ : ℂ).re ≠ 1 / 2 ∧
  (∃ Q : TrueZeroQuartet, Q.seed = ρ ∧ Q.members.card = 4) ∧
  centeredQuartetFirstMoment ((ρ : ℂ).re - 1 / 2) (ρ : ℂ).im = 0 ∧
  (∀ x : ℝ, 0 < x →
    (x : ℂ) ^ (ρ : ℂ) *
      (starRingEnd ℂ)
        ((x : ℂ) ^
          ((reflectConjZero ρ : {z : ℂ // IsNontrivialZetaZero z}) : ℂ))
      = (x : ℂ)) ∧
  0 < quartetRadialSecondMoment ((ρ : ℂ).re - 1 / 2) ∧
  0 < zetaZeroMultiplicity (ρ : ℂ) ∧
  (∃ T0 : ℝ,
    (ρ : ℂ).im < T0 ∧
    1 ≤ concreteRightHalfDegree T0 ∧
    ∀ T : ℝ, T0 ≤ T → 1 ≤ concreteRightHalfDegree T) ∧
  (∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    ‖reflectedResidueDifference ρ (p n : ℝ)‖
      < ‖reflectedResidueDifference ρ (p (n + 1) : ℝ)‖)

/-- A positive-height OFF zero creates a positive and permanent concrete right-half integer
footprint.  The representative can be the zero itself or its same-height reflected partner. -/
theorem permanent_rightHalf_footprint_of_positive_offline
    (ρ : {z : ℂ // IsNontrivialZetaZero z})
    (hpos : 0 < (ρ : ℂ).im)
    (hoff : (ρ : ℂ).re ≠ 1 / 2) :
    ∃ T0 : ℝ,
      (ρ : ℂ).im < T0 ∧
      1 ≤ concreteRightHalfDegree T0 ∧
      ∀ T : ℝ, T0 ≤ T → 1 ≤ concreteRightHalfDegree T := by
  let T0 : ℝ := (ρ : ℂ).im + 1
  have himT : (ρ : ℂ).im < T0 := by
    dsimp [T0]
    linarith
  have hnonempty : Nonempty (rightHalfPositiveZeros T0) :=
    offline_positive_zero_yields_rightHalf ρ.property hpos himT hoff
  have hnprime_ne : riemannZeta.N' (1 / 2) T0 ≠ 0 := by
    intro hzero
    have hempty : IsEmpty (rightHalfPositiveZeros T0) :=
      (nprime_half_eq_zero_iff_isEmpty T0).mp hzero
    exact hnonempty.elim (fun z => hempty.false z)
  have hdegree_ne : concreteRightHalfDegree T0 ≠ 0 := by
    intro hzero
    apply hnprime_ne
    rw [← concreteRightHalfDegree_cast_eq_nprime T0, hzero]
    norm_num
  have hdegree_pos : 1 ≤ concreteRightHalfDegree T0 :=
    Nat.one_le_iff_ne_zero.mpr hdegree_ne
  refine ⟨T0, himT, hdegree_pos, ?_⟩
  intro T hT
  exact le_trans hdegree_pos (concreteRightHalfDegree_mono hT)

/-- Every genuine positive-height OFF zero carries all retained mirror traces simultaneously. -/
theorem hasCertifiedMirrorOffSignature_of_positive_offline
    (ρ : {z : ℂ // IsNontrivialZetaZero z})
    (hpos : 0 < (ρ : ℂ).im)
    (hoff : (ρ : ℂ).re ≠ 1 / 2) :
    HasCertifiedMirrorOffSignature ρ := by
  have hx : (ρ : ℂ).re - 1 / 2 ≠ 0 := sub_ne_zero.mpr hoff
  let Q : TrueZeroQuartet := ⟨ρ, hoff⟩
  refine ⟨hpos, hoff, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨Q, rfl, Q.members_card_eq_four⟩
  · exact centeredQuartetFirstMoment_eq_zero ((ρ : ℂ).re - 1 / 2) (ρ : ℂ).im
  · intro x hxpos
    exact cpow_mul_conj_cpow_reflect hxpos ρ
  · exact (quartetRadialSecondMoment_pos_iff ((ρ : ℂ).re - 1 / 2)).2 hx
  · exact zetaZeroMultiplicity_pos ρ.property.1
  · exact permanent_rightHalf_footprint_of_positive_offline ρ hpos hoff
  · exact reflectedDifferenceEventuallyStrictOnPrimes_proved ρ hoff

/-- The signature contains, rather than hides, the two defining OFF predicates. -/
theorem hasCertifiedMirrorOffSignature_iff_positive_offline
    (ρ : {z : ℂ // IsNontrivialZetaZero z}) :
    HasCertifiedMirrorOffSignature ρ ↔
      0 < (ρ : ℂ).im ∧ (ρ : ℂ).re ≠ 1 / 2 := by
  constructor
  · intro h
    exact ⟨h.1, h.2.1⟩
  · rintro ⟨hpos, hoff⟩
    exact hasCertifiedMirrorOffSignature_of_positive_offline ρ hpos hoff

/-- Terminal semantic exclusion statement for the complete certified signature. -/
def NoCertifiedMirrorOffSignature : Prop :=
  ∀ ρ : {z : ℂ // IsNontrivialZetaZero z}, ¬ HasCertifiedMirrorOffSignature ρ

/-- RH excludes the certified OFF signature because RH excludes the OFF predicate it contains. -/
theorem noCertifiedMirrorOffSignature_of_riemannHypothesis
    (hRH : RiemannHypothesis) : NoCertifiedMirrorOffSignature := by
  intro ρ hsig
  have hoff : (ρ : ℂ).re ≠ 1 / 2 := hsig.2.1
  apply hoff
  exact hRH (ρ : ℂ) ρ.property.1 ρ.property.2.1 ρ.property.2.2

/-- Excluding the complete signature forces every positive-height nontrivial zero to be central. -/
theorem positive_height_critical_of_noCertifiedMirrorOffSignature
    (hno : NoCertifiedMirrorOffSignature) :
    ∀ ρ : {z : ℂ // IsNontrivialZetaZero z},
      0 < (ρ : ℂ).im → (ρ : ℂ).re = 1 / 2 := by
  intro ρ hpos
  by_contra hoff
  exact hno ρ (hasCertifiedMirrorOffSignature_of_positive_offline ρ hpos hoff)

/-- Excluding the certified signature is enough to prove the full Mathlib RH statement; negative
heights are transported to positive height by conjugation. -/
theorem riemannHypothesis_of_noCertifiedMirrorOffSignature
    (hno : NoCertifiedMirrorOffSignature) : RiemannHypothesis := by
  intro ρ hzero htriv hne1
  have hnon : IsNontrivialZetaZero ρ := ⟨hzero, htriv, hne1⟩
  have him_ne : ρ.im ≠ 0 := nontrivial_zeta_zero_im_ne_zero hnon
  by_cases hpos : 0 < ρ.im
  · exact positive_height_critical_of_noCertifiedMirrorOffSignature hno ⟨ρ, hnon⟩ hpos
  · have hneg : ρ.im < 0 := lt_of_le_of_ne (le_of_not_gt hpos) him_ne
    have hzeroC : riemannZeta (conj ρ) = 0 :=
      riemannZeta_conj_eq_zero_of_zero hzero
    have hrePos : 0 < ρ.re := re_pos_of_nontrivial_zeta_zero hzero htriv
    have htrivC : ¬ IsTrivialZetaZero (conj ρ) := by
      intro ht
      have hleC := re_le_neg_two_of_isTrivialZetaZero ht
      simp only [Complex.conj_re] at hleC
      linarith
    have hne1C : conj ρ ≠ 1 := conj_ne_one_iff.mpr hne1
    have hnonC : IsNontrivialZetaZero (conj ρ) := ⟨hzeroC, htrivC, hne1C⟩
    have hposC : 0 < (conj ρ).im := by
      simp only [Complex.conj_im]
      linarith
    have hcritC : (conj ρ).re = 1 / 2 :=
      positive_height_critical_of_noCertifiedMirrorOffSignature hno ⟨conj ρ, hnonC⟩ hposC
    simpa only [Complex.conj_re] using hcritC

/-- Anti-circularity certificate: forbidding the complete certified OFF signature is exactly RH,
not an independently weaker theorem merely assembled from the retained consequences. -/
theorem noCertifiedMirrorOffSignature_iff_riemannHypothesis :
    NoCertifiedMirrorOffSignature ↔ RiemannHypothesis :=
  ⟨riemannHypothesis_of_noCertifiedMirrorOffSignature,
    noCertifiedMirrorOffSignature_of_riemannHypothesis⟩

#print axioms RhGap.permanent_rightHalf_footprint_of_positive_offline
#print axioms RhGap.hasCertifiedMirrorOffSignature_of_positive_offline
#print axioms RhGap.hasCertifiedMirrorOffSignature_iff_positive_offline
#print axioms RhGap.positive_height_critical_of_noCertifiedMirrorOffSignature
#print axioms RhGap.riemannHypothesis_of_noCertifiedMirrorOffSignature
#print axioms RhGap.noCertifiedMirrorOffSignature_iff_riemannHypothesis

end RhGap
