/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Complex.ReImTopology
import Mathlib.NumberTheory.LSeries.ZetaZeros
import RHV2Fresh.Prelude

/-!
# RHV2 Fresh: analytic domain of non-trivial zeta zeros

This module defines genuine zeros of the Riemann zeta function in the open
critical strip.  Analytic multiplicity is an attribute of the complex support;
it never duplicates a zero member.  The module also establishes the analytic
and local-finiteness facts needed by the later finite-fiber construction.
-/

namespace RHV2Fresh

open Filter Set

/-- A genuine zero of `riemannZeta` in the open critical strip. -/
def PIsNonTrivialZetaZero (cPoint : ℂ) : Prop :=
  riemannZeta cPoint = 0 ∧ 0 < cPoint.re ∧ cPoint.re < 1

/-- A distinct non-trivial zeta-zero point, with its analytic provenance. -/
def TNonTrivialZetaZero := {cPoint : ℂ // PIsNonTrivialZetaZero cPoint}

/-- The upper branch consists of non-trivial zeta zeros of positive height. -/
def TUpperNonTrivialZetaZero := {zZero : TNonTrivialZetaZero // 0 < zZero.1.im}

/-- Complex support of a typed non-trivial zeta zero. -/
def cNonTrivialZetaZero (zZero : TNonTrivialZetaZero) : ℂ := zZero.1

/-- Radial coordinate (real part) of a non-trivial zeta zero. -/
def rZeroRadialPosition (zZero : TNonTrivialZetaZero) : ℝ :=
  (cNonTrivialZetaZero zZero).re

/-- Height (imaginary part) of a non-trivial zeta zero. -/
def rZeroHeight (zZero : TNonTrivialZetaZero) : ℝ :=
  (cNonTrivialZetaZero zZero).im

/-- The set of distinct complex supports of RHV2 non-trivial zeta zeros. -/
def sNonTrivialZetaZeroPoints : Set ℂ :=
  {cPoint | PIsNonTrivialZetaZero cPoint}

/-- Distinct non-trivial zeta-zero points in a bounded ordinate window. -/
def sNonTrivialZetaZerosInOrdinateWindow
    (rLowerHeight rUpperHeight : ℝ) : Set ℂ :=
  {cPoint |
    PIsNonTrivialZetaZero cPoint ∧
      rLowerHeight < cPoint.im ∧ cPoint.im ≤ rUpperHeight}

/-- Analytic multiplicity of the same zero point, converted to `ℕ`. -/
noncomputable def nZetaZeroMultiplicity (zZero : TNonTrivialZetaZero) : ℕ :=
  analyticOrderNatAt riemannZeta (cNonTrivialZetaZero zZero)

lemma lem_nonTrivialZetaZero_hasZeroValue (zZero : TNonTrivialZetaZero) :
    riemannZeta (cNonTrivialZetaZero zZero) = 0 :=
  zZero.2.1

lemma lem_nonTrivialZetaZero_realPartPositive (zZero : TNonTrivialZetaZero) :
    0 < rZeroRadialPosition zZero :=
  zZero.2.2.1

lemma lem_nonTrivialZetaZero_realPartLessThanOne (zZero : TNonTrivialZetaZero) :
    rZeroRadialPosition zZero < 1 :=
  zZero.2.2.2

lemma lem_upperNonTrivialZetaZero_heightPositive
    (zUpperZero : TUpperNonTrivialZetaZero) :
    0 < rZeroHeight zUpperZero.1 :=
  zUpperZero.2

lemma lem_nonTrivialZetaZero_notPole (zZero : TNonTrivialZetaZero) :
    cNonTrivialZetaZero zZero ≠ 1 := by
  intro hPointIsPole
  have hRealPartLessThanOne : (cNonTrivialZetaZero zZero).re < 1 :=
    zZero.2.2.2
  have hRealPartIsOne := congrArg Complex.re hPointIsPole
  norm_num at hRealPartIsOne
  linarith

/-- Riemann zeta is analytic throughout the complement of its pole. -/
theorem thm_riemannZeta_analyticAwayFromPole :
    AnalyticOnNhd ℂ riemannZeta ({1} : Set ℂ)ᶜ :=
  analyticOn_riemannZeta

/-- The analytic domain `ℂ \ {1}` is connected. -/
theorem thm_riemannZetaDomain_connected :
    IsConnected (({1} : Set ℂ)ᶜ) :=
  isConnected_compl_singleton_of_one_lt_rank (by simp) 1

lemma lem_riemannZeta_analyticAtNonTrivialZero (zZero : TNonTrivialZetaZero) :
    AnalyticAt ℂ riemannZeta (cNonTrivialZetaZero zZero) :=
  thm_riemannZeta_analyticAwayFromPole _ (by
    simpa using lem_nonTrivialZetaZero_notPole zZero)

/-- The analytic order of zeta is finite at every point away from its pole. -/
theorem thm_riemannZeta_analyticOrderFiniteAwayFromPole
    (cPoint : ℂ) (hPointNotPole : cPoint ≠ 1) :
    analyticOrderAt riemannZeta cPoint ≠ ⊤ := by
  have hZetaNonzeroAtTwo : riemannZeta (2 : ℂ) ≠ 0 :=
    riemannZeta_ne_zero_of_one_le_re (by norm_num)
  have hOrderFiniteAtTwo : analyticOrderAt riemannZeta (2 : ℂ) ≠ ⊤ := by
    rw [analyticOrderAt_eq_zero.mpr (Or.inr hZetaNonzeroAtTwo)]
    exact ENat.zero_ne_top
  exact thm_riemannZeta_analyticAwayFromPole.analyticOrderAt_ne_top_of_isPreconnected
    thm_riemannZetaDomain_connected.isPreconnected (by norm_num)
    (by simpa using hPointNotPole) hOrderFiniteAtTwo

/-- Every genuine non-trivial zeta zero has positive analytic multiplicity. -/
theorem thm_nonTrivialZetaZero_multiplicityPositive
    (zZero : TNonTrivialZetaZero) :
    1 ≤ nZetaZeroMultiplicity zZero := by
  rw [Nat.one_le_iff_ne_zero]
  intro hMultiplicityZero
  have hOrderFinite := thm_riemannZeta_analyticOrderFiniteAwayFromPole
    (cNonTrivialZetaZero zZero) (lem_nonTrivialZetaZero_notPole zZero)
  have hOrderZero : analyticOrderAt riemannZeta (cNonTrivialZetaZero zZero) = 0 := by
    rw [← Nat.cast_analyticOrderNatAt hOrderFinite]
    exact_mod_cast hMultiplicityZero
  exact (analyticOrderAt_ne_zero.mpr
    ⟨lem_riemannZeta_analyticAtNonTrivialZero zZero,
      lem_nonTrivialZetaZero_hasZeroValue zZero⟩) hOrderZero

/-- Multiplicity is determined by the complex support, not by member duplication. -/
lemma lem_zetaZeroMultiplicity_isPointAttribute
    {zLeftZero zRightZero : TNonTrivialZetaZero}
    (hSameComplexSupport :
      cNonTrivialZetaZero zLeftZero = cNonTrivialZetaZero zRightZero) :
    nZetaZeroMultiplicity zLeftZero = nZetaZeroMultiplicity zRightZero := by
  simp only [nZetaZeroMultiplicity, hSameComplexSupport]

/-- Near the pole, zeta is nonzero; the pole therefore contributes no zero accumulation. -/
lemma lem_riemannZeta_nonzeroInNeighborhoodOfPole :
    ∀ᶠ cPoint in nhds (1 : ℂ), riemannZeta cPoint ≠ 0 :=
  riemannZeta_eventually_ne_zero_nhds_one

/-- The zeta-zero set is locally finite, including at the pole's neighborhood. -/
theorem thm_riemannZetaZeros_locallyFinite :
    ∀ cCenter : ℂ, ∃ sNeighborhood : Set ℂ,
      sNeighborhood ∈ nhds cCenter ∧
        (sNeighborhood ∩ riemannZetaZeros).Finite := by
  intro cCenter
  refine ⟨Metric.ball cCenter 1,
    Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self zero_lt_one), ?_⟩
  refine ((isCompact_closedBall cCenter 1).inter_riemannZetaZeros_finite).subset ?_
  intro cPoint hPoint
  exact ⟨Metric.mem_closedBall.mpr (le_of_lt (Metric.mem_ball.mp hPoint.1)), hPoint.2⟩

/-- Every bounded ordinate window contains finitely many distinct strip-zero points. -/
theorem thm_nonTrivialZetaZerosInOrdinateWindow_finite
    (rLowerHeight rUpperHeight : ℝ) :
    (sNonTrivialZetaZerosInOrdinateWindow
      rLowerHeight rUpperHeight).Finite := by
  let sClosedWindow : Set ℂ :=
    Set.Icc (0 : ℝ) 1 ×ℂ Set.Icc rLowerHeight rUpperHeight
  have hClosedWindowCompact : IsCompact sClosedWindow := by
    exact isCompact_Icc.reProdIm isCompact_Icc
  have hWindowZerosFinite :
      (sClosedWindow ∩ riemannZetaZeros).Finite :=
    hClosedWindowCompact.inter_riemannZetaZeros_finite
  refine hWindowZerosFinite.subset ?_
  intro cPoint hPointInWindow
  rcases hPointInWindow with
    ⟨⟨hZetaZero, hRealPartPositive, hRealPartLessThanOne⟩,
      hLowerHeight, hUpperHeight⟩
  refine ⟨?_, mem_riemannZetaZeros.mpr hZetaZero⟩
  rw [show sClosedWindow =
    Set.Icc (0 : ℝ) 1 ×ℂ Set.Icc rLowerHeight rUpperHeight from rfl,
    Complex.mem_reProdIm]
  exact ⟨⟨le_of_lt hRealPartPositive, le_of_lt hRealPartLessThanOne⟩,
    ⟨le_of_lt hLowerHeight, hUpperHeight⟩⟩

/-- Typed zero members are extensionally determined by their complex support. -/
lemma lem_sameComplexSupport_sameNonTrivialZetaZero
    {zLeftZero zRightZero : TNonTrivialZetaZero}
    (hSameComplexSupport :
      cNonTrivialZetaZero zLeftZero = cNonTrivialZetaZero zRightZero) :
    zLeftZero = zRightZero := by
  exact Subtype.ext hSameComplexSupport

end RHV2Fresh
