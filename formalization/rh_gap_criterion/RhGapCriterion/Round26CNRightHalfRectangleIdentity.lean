/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

/-
Copyright (c) 2026 csim-cognitive-labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: csim-cognitive-labs, OpenAI
-/
import RhGapCriterion.Round26CMRightHalfDefectBridge
import RhGapCriterion.ZetaPerronFiniteRectangle
import RhGapCriterion.ZetaZeroHeightSummability

/-!
# Round 26-CN — exact right-half rectangle identities for the existing `N'` defect

This file reuses the already compiled local `-ζ'/ζ` residue layer and the already compiled
rectangle residue infrastructure.  It does not introduce a new zero counter: every finite sum is
over `rightHalfPositiveZeros T`, the same strict right-half positive-height support underlying
`riemannZeta.N' (1/2) T`.

The identities below are exact argument-principle bridges.  They do not assert that the boundary
integrals vanish.
-/

open Complex Finset Set Filter
open scoped BigOperators Topology

noncomputable section

namespace RhGap

abbrev negLogDerivRiemannZeta (s : ℂ) : ℂ :=
  -logDeriv riemannZeta s

abbrev weightedRightHalfNegLogDeriv (s : ℂ) : ℂ :=
  (s - (1 / 2 : ℂ)) * negLogDerivRiemannZeta s

private lemma finite_real_finset_enclosed_in_Ioo {s : Finset ℝ} {a b : ℝ}
    (hab : a < b) (hs : ∀ x ∈ s, a < x ∧ x < b) :
    ∃ l r : ℝ, a < l ∧ l < r ∧ r < b ∧ ∀ x ∈ s, l < x ∧ x < r := by
  classical
  by_cases hne : s.Nonempty
  · let mn := s.min' hne
    let mx := s.max' hne
    have hmn_mem : mn ∈ s := Finset.min'_mem s hne
    have hmx_mem : mx ∈ s := Finset.max'_mem s hne
    have hamn : a < mn := (hs mn hmn_mem).1
    have hmxb : mx < b := (hs mx hmx_mem).2
    have hmn_le_mx : mn ≤ mx := Finset.min'_le s mx hmx_mem
    refine ⟨(a + mn) / 2, (mx + b) / 2, ?_, ?_, ?_, ?_⟩
    · linarith
    · linarith
    · linarith
    · intro x hx
      have hmnx : mn ≤ x := Finset.min'_le s x hx
      have hxmx : x ≤ mx := Finset.le_max' s x hx
      constructor <;> linarith
  · refine ⟨(2 * a + b) / 3, (a + 2 * b) / 3, ?_, ?_, ?_, ?_⟩
    · linarith
    · linarith
    · linarith
    · intro x hx
      exact (hne ⟨x, hx⟩).elim

/-- A closed rectangle strictly inside the right half of the critical strip and below `T`,
padding exactly the existing support of `riemannZeta.N' (1/2,T)`. -/
structure RightHalfPaddedRectangle (T : ℝ) : Type where
  sigmaL : ℝ
  sigmaR : ℝ
  t0 : ℝ
  t1 : ℝ
  sigmaL_gt_half : (1 / 2 : ℝ) < sigmaL
  sigmaL_lt_sigmaR : sigmaL < sigmaR
  sigmaR_lt_one : sigmaR < 1
  t0_pos : 0 < t0
  t0_lt_t1 : t0 < t1
  t1_lt_T : t1 < T
  support_strict :
    ∀ ρ : ℂ, ρ ∈ rightHalfPositiveZeros T →
      sigmaL < ρ.re ∧ ρ.re < sigmaR ∧ t0 < ρ.im ∧ ρ.im < t1
  rect_zero_mem_support :
    ∀ ρ : ℂ, sigmaL ≤ ρ.re → ρ.re ≤ sigmaR → t0 ≤ ρ.im → ρ.im ≤ t1 →
      riemannZeta ρ = 0 → ρ ∈ rightHalfPositiveZeros T

namespace RightHalfPaddedRectangle

def lowerLeft {T : ℝ} (R : RightHalfPaddedRectangle T) : ℂ :=
  (R.sigmaL : ℂ) + (R.t0 : ℂ) * I

def upperRight {T : ℝ} (R : RightHalfPaddedRectangle T) : ℂ :=
  (R.sigmaR : ℂ) + (R.t1 : ℂ) * I

@[simp] lemma lowerLeft_re {T : ℝ} (R : RightHalfPaddedRectangle T) :
    R.lowerLeft.re = R.sigmaL := by
  simp [lowerLeft]

@[simp] lemma lowerLeft_im {T : ℝ} (R : RightHalfPaddedRectangle T) :
    R.lowerLeft.im = R.t0 := by
  simp [lowerLeft]

@[simp] lemma upperRight_re {T : ℝ} (R : RightHalfPaddedRectangle T) :
    R.upperRight.re = R.sigmaR := by
  simp [upperRight]

@[simp] lemma upperRight_im {T : ℝ} (R : RightHalfPaddedRectangle T) :
    R.upperRight.im = R.t1 := by
  simp [upperRight]

lemma re_le {T : ℝ} (R : RightHalfPaddedRectangle T) :
    R.lowerLeft.re ≤ R.upperRight.re := by
  simp [le_of_lt R.sigmaL_lt_sigmaR]

lemma im_le {T : ℝ} (R : RightHalfPaddedRectangle T) :
    R.lowerLeft.im ≤ R.upperRight.im := by
  simp [le_of_lt R.t0_lt_t1]

end RightHalfPaddedRectangle

/-- Finite padding of the existing right-half support by a strictly internal closed rectangle. -/
theorem exists_rightHalfPaddedRectangle {T : ℝ} (hT : 0 < T) :
    Nonempty (RightHalfPaddedRectangle T) := by
  classical
  let Z := rightHalfPositiveZerosFinset T
  let Sre : Finset ℝ := Z.image fun ρ : ℂ => ρ.re
  let Sim : Finset ℝ := Z.image fun ρ : ℂ => ρ.im
  have hre_bounds : ∀ x ∈ Sre, (1 / 2 : ℝ) < x ∧ x < 1 := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨ρ, hρ, rfl⟩
    have hρrect : ρ ∈ rightHalfPositiveZeros T := by
      simpa [Z, rightHalfPositiveZerosFinset] using
        (Set.Finite.mem_toFinset (rightHalfPositiveZeros_finite T) (a := ρ)).mp hρ
    exact hρrect.1
  have him_bounds : ∀ y ∈ Sim, 0 < y ∧ y < T := by
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨ρ, hρ, rfl⟩
    have hρrect : ρ ∈ rightHalfPositiveZeros T := by
      simpa [Z, rightHalfPositiveZerosFinset] using
        (Set.Finite.mem_toFinset (rightHalfPositiveZeros_finite T) (a := ρ)).mp hρ
    exact hρrect.2.1
  obtain ⟨sigmaL, sigmaR, hsigmaL, hsigmaLR, hsigmaR, hsigma_all⟩ :=
    finite_real_finset_enclosed_in_Ioo (s := Sre) (a := (1 / 2 : ℝ)) (b := 1)
      (by norm_num) hre_bounds
  obtain ⟨t0, t1, ht0, ht01, ht1, ht_all⟩ :=
    finite_real_finset_enclosed_in_Ioo (s := Sim) (a := 0) (b := T) hT him_bounds
  refine ⟨RightHalfPaddedRectangle.mk sigmaL sigmaR t0 t1 hsigmaL hsigmaLR hsigmaR
    ht0 ht01 ht1 ?_ ?_⟩
  · intro ρ hρ
    have hρfin : ρ ∈ Z := by
      simpa [Z, rightHalfPositiveZerosFinset] using
        (Set.Finite.mem_toFinset (rightHalfPositiveZeros_finite T) (a := ρ)).mpr hρ
    have hre_mem : ρ.re ∈ Sre := by
      exact Finset.mem_image.mpr ⟨ρ, hρfin, rfl⟩
    have him_mem : ρ.im ∈ Sim := by
      exact Finset.mem_image.mpr ⟨ρ, hρfin, rfl⟩
    exact ⟨(hsigma_all ρ.re hre_mem).1, (hsigma_all ρ.re hre_mem).2,
      (ht_all ρ.im him_mem).1, (ht_all ρ.im him_mem).2⟩
  · intro ρ hσL hσR ht0' ht1' hζ
    exact ⟨⟨lt_of_lt_of_le hsigmaL hσL, lt_of_le_of_lt hσR hsigmaR⟩,
      ⟨lt_of_lt_of_le ht0 ht0', lt_of_le_of_lt ht1' ht1⟩, hζ⟩

private lemma rightHalf_zero_nontrivial {T : ℝ} {ρ : ℂ}
    (hρ : ρ ∈ rightHalfPositiveZeros T) :
    IsNontrivialZetaZero ρ := by
  have hstrip : ρ.re ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨by linarith [hρ.1.1], hρ.1.2⟩
  exact (canonicalNontrivialZeroEquivKadiri.symm
    ⟨ρ, hstrip, Set.mem_univ _, hρ.2.2⟩).property

lemma rightHalfPaddedRectangle_support_not_boundary {T : ℝ}
    (R : RightHalfPaddedRectangle T) {ρ : ℂ}
    (hρ : ρ ∈ rightHalfPositiveZeros T) :
    ρ ∉ RectangleBorder R.lowerLeft R.upperRight := by
  intro hb
  have hstrict := R.support_strict ρ hρ
  simp [RectangleBorder, RightHalfPaddedRectangle.lowerLeft,
    RightHalfPaddedRectangle.upperRight] at hb
  rcases hb with (((hbot | hleft) | htop) | hright)
  · have him : ρ.im = R.t0 := by simpa using hbot.2
    linarith
  · have hre : ρ.re = R.sigmaL := by simpa using hleft.1
    linarith
  · have him : ρ.im = R.t1 := by simpa using htop.2
    linarith
  · have hre : ρ.re = R.sigmaR := by simpa using hright.1
    linarith

def rightHalfRectanglePoleSet {T : ℝ} (R : RightHalfPaddedRectangle T) : Set ℂ :=
  R.lowerLeft.Rectangle R.upperRight ∩ {s | meromorphicOrderAt negLogDerivRiemannZeta s < 0}

lemma rightHalfPaddedRectangle_negLogDeriv_poleSet_eq {T : ℝ}
    (R : RightHalfPaddedRectangle T) :
    rightHalfRectanglePoleSet R = rightHalfPositiveZeros T := by
  ext s
  constructor
  · intro hs
    have hsrect := (mem_Rect R.re_le R.im_le s).mp hs.1
    by_cases hs1 : s = 1
    · subst hs1
      simp at hsrect
      linarith [R.t0_pos, hsrect.2.2.1]
    by_cases hζ : riemannZeta s = 0
    · exact R.rect_zero_mem_support s (by simpa using hsrect.1)
        (by simpa using hsrect.2.1) (by simpa using hsrect.2.2.1)
        (by simpa using hsrect.2.2.2) hζ
    · have hana : AnalyticAt ℂ negLogDerivRiemannZeta s :=
        (analyticAt_logDeriv_riemannZeta hs1 hζ).neg
      exfalso
      exact (not_lt_of_ge hana.meromorphicOrderAt_nonneg) hs.2
  · intro hs
    have hstrict := R.support_strict s hs
    have hsrect : s ∈ R.lowerLeft.Rectangle R.upperRight := by
      rw [mem_Rect R.re_le R.im_le]
      simp [hstrict.1.le, hstrict.2.1.le, hstrict.2.2.1.le, hstrict.2.2.2.le]
    have hpole : meromorphicOrderAt negLogDerivRiemannZeta s < 0 := by
      rw [meromorphicOrderAt_neg_logDeriv_riemannZeta_zero hs.2.2]
      exact_mod_cast (by norm_num : (-1 : ℤ) < 0)
    exact ⟨hsrect, hpole⟩

theorem rightHalfPaddedRectangle_no_negLogDeriv_poles_on_boundary {T : ℝ}
    (R : RightHalfPaddedRectangle T) :
    Disjoint (RectangleBorder R.lowerLeft R.upperRight)
      {s | meromorphicOrderAt negLogDerivRiemannZeta s < 0} := by
  rw [Set.disjoint_left]
  intro s hsborder hspole
  have hsrect : s ∈ R.lowerLeft.Rectangle R.upperRight :=
    rectangleBorder_subset_rectangle R.lowerLeft R.upperRight hsborder
  have hmem : s ∈ rightHalfPositiveZeros T := by
    rw [← rightHalfPaddedRectangle_negLogDeriv_poleSet_eq R]
    exact ⟨hsrect, hspole⟩
  exact rightHalfPaddedRectangle_support_not_boundary R hmem hsborder

private lemma sumResiduesIn_negLogDeriv_rightHalf_eq_neg_nprime (T : ℝ) :
    sumResiduesIn negLogDerivRiemannZeta (rightHalfPositiveZeros T) =
      -(riemannZeta.N' (1 / 2) T : ℂ) := by
  classical
  haveI : Finite (rightHalfPositiveZeros T) :=
    Set.finite_coe_iff.mpr (rightHalfPositiveZeros_finite T)
  letI : Fintype (rightHalfPositiveZeros T) := Fintype.ofFinite (rightHalfPositiveZeros T)
  have hsum :
      sumResiduesIn negLogDerivRiemannZeta (rightHalfPositiveZeros T) =
        ∑ ρ ∈ rightHalfPositiveZerosFinset T, residue negLogDerivRiemannZeta ρ := by
    unfold sumResiduesIn rightHalfPositiveZerosFinset
    rw [tsum_fintype]
    trans ∑ ρ ∈ (rightHalfPositiveZeros T).toFinset, residue negLogDerivRiemannZeta ρ
    · exact Finset.sum_set_coe (rightHalfPositiveZeros T)
        (f := fun ρ => residue negLogDerivRiemannZeta ρ)
    · rw [Set.Finite.toFinset_eq_toFinset]
  rw [hsum, nprime_half_eq_finite_order_sum]
  have hterms :
      (∑ ρ ∈ rightHalfPositiveZerosFinset T, residue negLogDerivRiemannZeta ρ)
        = ∑ ρ ∈ rightHalfPositiveZerosFinset T,
            -(((riemannZeta.order ρ : ℤ) : ℝ) : ℂ) := by
    apply Finset.sum_congr rfl
    intro ρ hρ
    have hρrect : ρ ∈ rightHalfPositiveZeros T := by
      simpa [rightHalfPositiveZerosFinset] using
        (Set.Finite.mem_toFinset (rightHalfPositiveZeros_finite T) (a := ρ)).mp hρ
    have hnon := rightHalf_zero_nontrivial hρrect
    have horder := riemannZeta_order_eq_zetaZeroMultiplicity hnon
    rw [residue_neg_logDeriv_riemannZeta_zero hρrect.2.2]
    rw [horder]
    norm_num
  have hsum_neg :
      (∑ ρ ∈ rightHalfPositiveZerosFinset T,
          -(((riemannZeta.order ρ : ℤ) : ℝ) : ℂ))
        =
      -∑ ρ ∈ rightHalfPositiveZerosFinset T,
          (((riemannZeta.order ρ : ℤ) : ℝ) : ℂ) := by
    rw [Finset.sum_neg_distrib]
  simpa using hterms.trans hsum_neg

/-- Exact right-half argument-principle identity for the existing `N'(1/2,T)` support. -/
theorem rightHalf_rectangle_argument_principle_identity {T : ℝ}
    (R : RightHalfPaddedRectangle T) :
    RectangleIntegral' negLogDerivRiemannZeta R.lowerLeft R.upperRight =
      -(riemannZeta.N' (1 / 2) T : ℂ) := by
  have hresidue :
      RectangleIntegral' negLogDerivRiemannZeta R.lowerLeft R.upperRight =
        sumResiduesIn negLogDerivRiemannZeta (rightHalfRectanglePoleSet R) := by
    simpa [rightHalfRectanglePoleSet] using
      RectangleIntegral'_eq_sumResiduesIn
        (z := R.lowerLeft) (w := R.upperRight) (f := negLogDerivRiemannZeta)
        R.re_le R.im_le
        (by intro s _; exact meromorphicAt_neg_logDeriv_riemannZeta s)
        (rightHalfPaddedRectangle_no_negLogDeriv_poles_on_boundary R)
        (by
          have hfin : (rightHalfRectanglePoleSet R).Finite := by
            rw [rightHalfPaddedRectangle_negLogDeriv_poleSet_eq R]
            exact rightHalfPositiveZeros_finite T
          simpa [rightHalfRectanglePoleSet] using hfin)
        ((hasSimplePolesOn_neg_logDeriv_riemannZeta_univ).mono (Set.subset_univ _))
  rw [hresidue, rightHalfPaddedRectangle_negLogDeriv_poleSet_eq R]
  exact sumResiduesIn_negLogDeriv_rightHalf_eq_neg_nprime T

private lemma weighted_order_eq_negLogDeriv_order_of_half_lt_re {s : ℂ}
    (hsre : (1 / 2 : ℝ) < s.re) :
    meromorphicOrderAt weightedRightHalfNegLogDeriv s =
      meromorphicOrderAt negLogDerivRiemannZeta s := by
  let L : ℂ → ℂ := fun z => z - (1 / 2 : ℂ)
  have hL_ana : AnalyticAt ℂ L s := analyticAt_id.sub analyticAt_const
  have hL_ne : L s ≠ 0 := by
    intro h
    have hre : s.re - (1 / 2 : ℝ) = 0 := by
      have := congrArg Complex.re h
      simpa [L] using this
    linarith
  have hL_ord : meromorphicOrderAt L s = (0 : WithTop ℤ) := by
    rw [hL_ana.meromorphicOrderAt_eq, hL_ana.analyticOrderAt_eq_zero.mpr hL_ne]
    simp
  have hmul := meromorphicOrderAt_mul hL_ana.meromorphicAt
    (meromorphicAt_neg_logDeriv_riemannZeta s)
  change meromorphicOrderAt (L * negLogDerivRiemannZeta) s =
    meromorphicOrderAt negLogDerivRiemannZeta s
  rw [hmul, hL_ord, zero_add]

def rightHalfWeightedRectanglePoleSet {T : ℝ} (R : RightHalfPaddedRectangle T) : Set ℂ :=
  R.lowerLeft.Rectangle R.upperRight ∩
    {s | meromorphicOrderAt weightedRightHalfNegLogDeriv s < 0}

lemma rightHalfPaddedRectangle_weighted_poleSet_eq {T : ℝ}
    (R : RightHalfPaddedRectangle T) :
    rightHalfWeightedRectanglePoleSet R = rightHalfPositiveZeros T := by
  ext s
  constructor
  · intro hs
    have hsrect := (mem_Rect R.re_le R.im_le s).mp hs.1
    have hsre : (1 / 2 : ℝ) < s.re := by
      exact lt_of_lt_of_le R.sigmaL_gt_half (by simpa using hsrect.1)
    have hord := weighted_order_eq_negLogDeriv_order_of_half_lt_re hsre
    have hpole : meromorphicOrderAt negLogDerivRiemannZeta s < 0 := by
      rw [← hord]
      exact hs.2
    rw [← rightHalfPaddedRectangle_negLogDeriv_poleSet_eq R]
    exact ⟨hs.1, hpole⟩
  · intro hs
    have hstrict := R.support_strict s hs
    have hsrect : s ∈ R.lowerLeft.Rectangle R.upperRight := by
      rw [mem_Rect R.re_le R.im_le]
      simp [hstrict.1.le, hstrict.2.1.le, hstrict.2.2.1.le, hstrict.2.2.2.le]
    have hpole : meromorphicOrderAt negLogDerivRiemannZeta s < 0 := by
      rw [meromorphicOrderAt_neg_logDeriv_riemannZeta_zero hs.2.2]
      exact_mod_cast (by norm_num : (-1 : ℤ) < 0)
    have hord := weighted_order_eq_negLogDeriv_order_of_half_lt_re
      (lt_trans R.sigmaL_gt_half hstrict.1)
    have hwpole : meromorphicOrderAt weightedRightHalfNegLogDeriv s < 0 := by
      rw [hord]
      exact hpole
    exact ⟨hsrect, hwpole⟩

theorem rightHalfPaddedRectangle_no_weighted_poles_on_boundary {T : ℝ}
    (R : RightHalfPaddedRectangle T) :
    Disjoint (RectangleBorder R.lowerLeft R.upperRight)
      {s | meromorphicOrderAt weightedRightHalfNegLogDeriv s < 0} := by
  rw [Set.disjoint_left]
  intro s hsborder hspole
  have hsrect : s ∈ R.lowerLeft.Rectangle R.upperRight :=
    rectangleBorder_subset_rectangle R.lowerLeft R.upperRight hsborder
  have hmem : s ∈ rightHalfPositiveZeros T := by
    rw [← rightHalfPaddedRectangle_weighted_poleSet_eq R]
    exact ⟨hsrect, hspole⟩
  exact rightHalfPaddedRectangle_support_not_boundary R hmem hsborder

private lemma weighted_hasSimplePolesOn_rectangle {T : ℝ}
    (R : RightHalfPaddedRectangle T) :
    HasSimplePolesOn weightedRightHalfNegLogDeriv (R.lowerLeft.Rectangle R.upperRight) := by
  intro s hsrect
  have hsrect' := (mem_Rect R.re_le R.im_le s).mp hsrect
  have hsre : (1 / 2 : ℝ) < s.re :=
    lt_of_lt_of_le R.sigmaL_gt_half (by simpa using hsrect'.1)
  rw [weighted_order_eq_negLogDeriv_order_of_half_lt_re hsre]
  exact hasSimplePolesOn_neg_logDeriv_riemannZeta_univ s (Set.mem_univ s)

theorem residue_weightedRightHalfNegLogDeriv_zero {ρ : ℂ}
    (hρ : riemannZeta ρ = 0) :
    residue weightedRightHalfNegLogDeriv ρ =
      -(zetaZeroMultiplicity ρ : ℂ) * (ρ - (1 / 2 : ℂ)) := by
  apply residue_eq_of_tendsto
  have hzero := tendsto_mul_neg_logDeriv_riemannZeta_zero hρ
  have hfactor :
      Tendsto (fun w : ℂ => w - (1 / 2 : ℂ)) (𝓝[≠] ρ)
        (𝓝 (ρ - (1 / 2 : ℂ))) :=
    ((continuous_id.sub continuous_const).continuousAt.tendsto).mono_left nhdsWithin_le_nhds
  have hprod := hfactor.mul hzero
  have hprod' :
      Tendsto (fun z : ℂ => (z - ρ) * weightedRightHalfNegLogDeriv z) (𝓝[≠] ρ)
        (𝓝 ((ρ - (1 / 2 : ℂ)) * (-(zetaZeroMultiplicity ρ : ℂ)))) := by
    refine hprod.congr' ?_
    filter_upwards with w
    ring_nf
  convert hprod' using 1
  ring_nf

private lemma sumResiduesIn_weighted_rightHalf_eq {T : ℝ} :
    sumResiduesIn weightedRightHalfNegLogDeriv (rightHalfPositiveZeros T) =
      -∑ ρ ∈ rightHalfPositiveZerosFinset T,
        (((riemannZeta.order ρ : ℤ) : ℝ) : ℂ) * (ρ - (1 / 2 : ℂ)) := by
  classical
  haveI : Finite (rightHalfPositiveZeros T) :=
    Set.finite_coe_iff.mpr (rightHalfPositiveZeros_finite T)
  letI : Fintype (rightHalfPositiveZeros T) := Fintype.ofFinite (rightHalfPositiveZeros T)
  have hsum :
      sumResiduesIn weightedRightHalfNegLogDeriv (rightHalfPositiveZeros T) =
        ∑ ρ ∈ rightHalfPositiveZerosFinset T,
          residue weightedRightHalfNegLogDeriv ρ := by
    unfold sumResiduesIn rightHalfPositiveZerosFinset
    rw [tsum_fintype]
    trans ∑ ρ ∈ (rightHalfPositiveZeros T).toFinset, residue weightedRightHalfNegLogDeriv ρ
    · exact Finset.sum_set_coe (rightHalfPositiveZeros T)
        (f := fun ρ => residue weightedRightHalfNegLogDeriv ρ)
    · rw [Set.Finite.toFinset_eq_toFinset]
  rw [hsum]
  have hterms :
      (∑ ρ ∈ rightHalfPositiveZerosFinset T, residue weightedRightHalfNegLogDeriv ρ)
        =
      ∑ ρ ∈ rightHalfPositiveZerosFinset T,
        (-(((riemannZeta.order ρ : ℤ) : ℝ) : ℂ)) * (ρ - (1 / 2 : ℂ)) := by
    apply Finset.sum_congr rfl
    intro ρ hρ
    have hρrect : ρ ∈ rightHalfPositiveZeros T := by
      simpa [rightHalfPositiveZerosFinset] using
        (Set.Finite.mem_toFinset (rightHalfPositiveZeros_finite T) (a := ρ)).mp hρ
    have hnon := rightHalf_zero_nontrivial hρrect
    have horder := riemannZeta_order_eq_zetaZeroMultiplicity hnon
    rw [residue_weightedRightHalfNegLogDeriv_zero hρrect.2.2]
    rw [horder]
    rfl
  have hneg :
      (∑ ρ ∈ rightHalfPositiveZerosFinset T,
        (-(((riemannZeta.order ρ : ℤ) : ℝ) : ℂ)) * (ρ - (1 / 2 : ℂ)))
      =
      -∑ ρ ∈ rightHalfPositiveZerosFinset T,
        (((riemannZeta.order ρ : ℤ) : ℝ) : ℂ) * (ρ - (1 / 2 : ℂ)) := by
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro ρ hρ
    ring_nf
  exact hterms.trans hneg

theorem rightHalf_weighted_rectangle_complex_identity {T : ℝ}
    (R : RightHalfPaddedRectangle T) :
    RectangleIntegral' weightedRightHalfNegLogDeriv R.lowerLeft R.upperRight =
      -∑ ρ ∈ rightHalfPositiveZerosFinset T,
        (((riemannZeta.order ρ : ℤ) : ℝ) : ℂ) * (ρ - (1 / 2 : ℂ)) := by
  have hresidue :
      RectangleIntegral' weightedRightHalfNegLogDeriv R.lowerLeft R.upperRight =
        sumResiduesIn weightedRightHalfNegLogDeriv (rightHalfWeightedRectanglePoleSet R) := by
    simpa [rightHalfWeightedRectanglePoleSet] using
      RectangleIntegral'_eq_sumResiduesIn
        (z := R.lowerLeft) (w := R.upperRight) (f := weightedRightHalfNegLogDeriv)
        R.re_le R.im_le
        (by
          intro s _
          exact (analyticAt_id.sub analyticAt_const).meromorphicAt.mul
            (meromorphicAt_neg_logDeriv_riemannZeta s))
        (rightHalfPaddedRectangle_no_weighted_poles_on_boundary R)
        (by
          have hfin : (rightHalfWeightedRectanglePoleSet R).Finite := by
            rw [rightHalfPaddedRectangle_weighted_poleSet_eq R]
            exact rightHalfPositiveZeros_finite T
          simpa [rightHalfWeightedRectanglePoleSet] using hfin)
        (weighted_hasSimplePolesOn_rectangle R)
  rw [hresidue, rightHalfPaddedRectangle_weighted_poleSet_eq R]
  exact sumResiduesIn_weighted_rightHalf_eq

theorem rightHalf_weighted_zeroes_sum_eq_finite_sum (T : ℝ) :
    riemannZeta.zeroes_sum (Set.Ioo (1 / 2 : ℝ) 1) (Set.Ioo 0 T)
        (fun ρ : ℂ => ρ.re - (1 / 2 : ℝ)) =
      ∑ ρ ∈ rightHalfPositiveZerosFinset T,
        (ρ.re - (1 / 2 : ℝ)) * (riemannZeta.order ρ : ℝ) := by
  classical
  haveI : Finite (rightHalfPositiveZeros T) :=
    Set.finite_coe_iff.mpr (rightHalfPositiveZeros_finite T)
  letI : Fintype (rightHalfPositiveZeros T) := Fintype.ofFinite (rightHalfPositiveZeros T)
  unfold riemannZeta.zeroes_sum rightHalfPositiveZerosFinset rightHalfPositiveZeros
  rw [tsum_fintype]
  trans ∑ ρ ∈ (riemannZeta.zeroes_rect (Set.Ioo (1 / 2 : ℝ) 1) (Set.Ioo 0 T)).toFinset,
      (ρ.re - (1 / 2 : ℝ)) * (riemannZeta.order ρ : ℝ)
  · exact Finset.sum_set_coe
      (riemannZeta.zeroes_rect (Set.Ioo (1 / 2 : ℝ) 1) (Set.Ioo 0 T))
      (f := fun ρ => (ρ.re - (1 / 2 : ℝ)) * (riemannZeta.order ρ : ℝ))
  · rw [Set.Finite.toFinset_eq_toFinset]

theorem rightHalf_weighted_rectangle_real_identity {T : ℝ}
    (R : RightHalfPaddedRectangle T) :
    -((RectangleIntegral' weightedRightHalfNegLogDeriv R.lowerLeft R.upperRight).re) =
      riemannZeta.zeroes_sum (Set.Ioo (1 / 2 : ℝ) 1) (Set.Ioo 0 T)
        (fun ρ : ℂ => ρ.re - (1 / 2 : ℝ)) := by
  rw [rightHalf_weighted_rectangle_complex_identity R,
    rightHalf_weighted_zeroes_sum_eq_finite_sum]
  simp [Complex.mul_re, sub_re]
  apply Finset.sum_congr rfl
  intro ρ hρ
  ring_nf

theorem rightHalf_weighted_defect_nonneg (T : ℝ) :
    0 ≤ riemannZeta.zeroes_sum (Set.Ioo (1 / 2 : ℝ) 1) (Set.Ioo 0 T)
      (fun ρ : ℂ => ρ.re - (1 / 2 : ℝ)) := by
  classical
  rw [rightHalf_weighted_zeroes_sum_eq_finite_sum]
  apply Finset.sum_nonneg
  intro ρ hρ
  have hρrect : ρ ∈ rightHalfPositiveZeros T := by
    simpa [rightHalfPositiveZerosFinset] using
      (Set.Finite.mem_toFinset (rightHalfPositiveZeros_finite T) (a := ρ)).mp hρ
  have horder : 0 ≤ (riemannZeta.order ρ : ℝ) :=
    by exact_mod_cast le_of_lt (rightHalfPositiveZero_order_pos ⟨ρ, hρrect⟩)
  have hre : 0 ≤ ρ.re - (1 / 2 : ℝ) := by linarith [hρrect.1.1]
  exact mul_nonneg hre horder

/-- TARGET-STRENGTH: the weighted right-half sum vanishes exactly when the existing right-half
support is empty.  This is a logical gate, not a boundary vanishing theorem. -/
theorem rightHalf_weighted_defect_eq_zero_iff_isEmpty (T : ℝ) :
    riemannZeta.zeroes_sum (Set.Ioo (1 / 2 : ℝ) 1) (Set.Ioo 0 T)
        (fun ρ : ℂ => ρ.re - (1 / 2 : ℝ)) = 0
      ↔ IsEmpty (rightHalfPositiveZeros T) := by
  classical
  rw [rightHalf_weighted_zeroes_sum_eq_finite_sum]
  constructor
  · intro hzero
    refine ⟨?_⟩
    intro ρ
    have hsum_pos :
        0 < ∑ η ∈ rightHalfPositiveZerosFinset T,
          (η.re - (1 / 2 : ℝ)) * (riemannZeta.order η : ℝ) := by
      apply Finset.sum_pos
      · intro η hη
        have hηrect : η ∈ rightHalfPositiveZeros T := by
          simpa [rightHalfPositiveZerosFinset] using
            (Set.Finite.mem_toFinset (rightHalfPositiveZeros_finite T) (a := η)).mp hη
        have hre : 0 < η.re - (1 / 2 : ℝ) := by linarith [hηrect.1.1]
        have hord : 0 < (riemannZeta.order η : ℝ) := by
          exact_mod_cast rightHalfPositiveZero_order_pos ⟨η, hηrect⟩
        exact mul_pos hre hord
      · exact ⟨(ρ : ℂ), by
          change (ρ : ℂ) ∈ (rightHalfPositiveZeros_finite T).toFinset
          exact (Set.Finite.mem_toFinset (rightHalfPositiveZeros_finite T)
            (a := (ρ : ℂ))).mpr ρ.property⟩
    linarith
  · intro hempty
    haveI : IsEmpty (rightHalfPositiveZeros T) := hempty
    apply Finset.sum_eq_zero
    intro ρ hρ
    have hρrect : ρ ∈ rightHalfPositiveZeros T := by
      simpa [rightHalfPositiveZerosFinset] using
        (Set.Finite.mem_toFinset (rightHalfPositiveZeros_finite T) (a := ρ)).mp hρ
    exfalso
    exact isEmptyElim (⟨ρ, hρrect⟩ : rightHalfPositiveZeros T)

end RhGap
