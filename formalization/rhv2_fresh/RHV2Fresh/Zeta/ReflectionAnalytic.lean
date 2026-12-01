/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.NumberTheory.Harmonic.ZetaAsymp
import RHV2Fresh.Prelude
import RHV2Fresh.Zeta.ZeroDomain

/-!
# RHV2 Fresh: analytic reflection of Riemann zeta

This module proves the two independent symmetries used by the concrete zero
system: Schwarz conjugation and the functional reflection `s ↦ 1 - s`.
The multiplicative factor in the functional equation is treated explicitly as
an analytic unit on the open critical strip.  No critical-line hypothesis is
used.
-/

namespace RHV2Fresh

open Complex Filter Set Topology
open scoped ComplexConjugate

noncomputable section

/-- Functional reflection across the critical line, on raw complex points. -/
def fnCriticalMirror (cPoint : ℂ) : ℂ :=
  1 - conj cPoint

/-- Coordinate centered at `1 / 2` in which functional reflection is conjugation. -/
def fnCenteredZeroOrdinate (cPoint : ℂ) : ℂ :=
  (cPoint - 1 / 2) / Complex.I

@[simp]
theorem thm_criticalMirror_realPart (cPoint : ℂ) :
    (fnCriticalMirror cPoint).re = 1 - cPoint.re := by
  simp [fnCriticalMirror]

@[simp]
theorem thm_criticalMirror_imaginaryPart (cPoint : ℂ) :
    (fnCriticalMirror cPoint).im = cPoint.im := by
  simp [fnCriticalMirror]

@[simp]
theorem thm_criticalMirror_involutive (cPoint : ℂ) :
    fnCriticalMirror (fnCriticalMirror cPoint) = cPoint := by
  simp [fnCriticalMirror]

theorem thm_criticalMirror_fixed_iff_realPart_half (cPoint : ℂ) :
    fnCriticalMirror cPoint = cPoint ↔ cPoint.re = 1 / 2 := by
  constructor
  · intro hFixed
    have hReal := congrArg Complex.re hFixed
    simp only [thm_criticalMirror_realPart] at hReal
    linarith
  · intro hReal
    apply Complex.ext
    · simp only [thm_criticalMirror_realPart]
      linarith
    · exact thm_criticalMirror_imaginaryPart cPoint

@[simp]
theorem thm_centeredZeroOrdinate_realPart_eq_height (cPoint : ℂ) :
    (fnCenteredZeroOrdinate cPoint).re = cPoint.im := by
  simp [fnCenteredZeroOrdinate]

@[simp]
theorem thm_centeredZeroOrdinate_imaginaryPart_eq_half_sub_realPart (cPoint : ℂ) :
    (fnCenteredZeroOrdinate cPoint).im = 1 / 2 - cPoint.re := by
  simp [fnCenteredZeroOrdinate]

theorem thm_centeredZeroOrdinate_isReal_iff_criticalLine (cPoint : ℂ) :
    (fnCenteredZeroOrdinate cPoint).im = 0 ↔ cPoint.re = 1 / 2 := by
  rw [thm_centeredZeroOrdinate_imaginaryPart_eq_half_sub_realPart]
  constructor <;> intro h <;> linarith

@[simp]
theorem thm_centeredZeroOrdinate_criticalMirror_eq_conjugate (cPoint : ℂ) :
    fnCenteredZeroOrdinate (fnCriticalMirror cPoint) =
      conj (fnCenteredZeroOrdinate cPoint) := by
  apply Complex.ext
  · simp
  · simp
    ring

/-- Schwarz reflection for zeta, supplied by Mathlib with its Dirichlet-series
proof and analytic continuation across the connected complement of the pole. -/
theorem thm_riemannZeta_schwarzReflection (cPoint : ℂ) :
    riemannZeta (conj cPoint) = conj (riemannZeta cPoint) :=
  riemannZeta_conj cPoint

private lemma lem_eventually_nhds_after_conjugation
    {cPoint : ℂ} {P : ℂ → Prop} (hP : ∀ᶠ cNear in 𝓝 cPoint, P cNear) :
    ∀ᶠ cNear in 𝓝 (conj cPoint), P (conj cNear) := by
  have hConjTends : Tendsto conj (𝓝 (conj cPoint)) (𝓝 cPoint) := by
    simpa only [ContinuousAt, Complex.conj_conj] using
      (Complex.continuous_conj.continuousAt :
        Tendsto conj (𝓝 (conj cPoint)) (𝓝 (conj (conj cPoint))))
  exact hConjTends.eventually hP

private lemma lem_analyticAt_conjugateArgumentAndValue
    {fnValue : ℂ → ℂ} {cPoint : ℂ}
    (hAnalytic : AnalyticAt ℂ fnValue cPoint) :
    AnalyticAt ℂ (fun cNear ↦ conj (fnValue (conj cNear))) (conj cPoint) := by
  rw [Complex.analyticAt_iff_eventually_differentiableAt] at hAnalytic ⊢
  filter_upwards [lem_eventually_nhds_after_conjugation hAnalytic] with cNear hNear
  change DifferentiableAt ℂ (conj ∘ fnValue ∘ conj) cNear
  simpa only [Complex.conj_conj] using hNear.conj_conj

/-- General transport of analytic vanishing order under simultaneous
conjugation of the argument and value. -/
theorem thm_analyticOrderAt_conjugateArgumentAndValue
    (fnValue : ℂ → ℂ) (cPoint : ℂ) :
    analyticOrderAt (fun cNear ↦ conj (fnValue (conj cNear))) (conj cPoint) =
      analyticOrderAt fnValue cPoint := by
  let fnConjugated : ℂ → ℂ := fun cNear ↦ conj (fnValue (conj cNear))
  have hInvolution :
      (fun cNear ↦ conj (fnConjugated (conj cNear))) = fnValue := by
    funext cNear
    simp [fnConjugated]
  by_cases hAnalytic : AnalyticAt ℂ fnValue cPoint
  · have hConjugatedAnalytic : AnalyticAt ℂ fnConjugated (conj cPoint) :=
      lem_analyticAt_conjugateArgumentAndValue hAnalytic
    rcases eq_or_ne (analyticOrderAt fnValue cPoint) ⊤ with hTop | hFinite
    · have hEventuallyZero : ∀ᶠ cNear in 𝓝 cPoint, fnValue cNear = 0 :=
        analyticOrderAt_eq_top.mp hTop
      have hConjugatedEventuallyZero :
          ∀ᶠ cNear in 𝓝 (conj cPoint), fnConjugated cNear = 0 := by
        filter_upwards [lem_eventually_nhds_after_conjugation hEventuallyZero] with cNear hNear
        simp [fnConjugated, hNear]
      rw [analyticOrderAt_eq_top.mpr hConjugatedEventuallyZero, hTop]
    · obtain ⟨nOrder, hOrder⟩ := ENat.ne_top_iff_exists.mp hFinite
      rw [← hOrder]
      rw [hConjugatedAnalytic.analyticOrderAt_eq_natCast]
      obtain ⟨fnUnit, hUnitAnalytic, hUnitNonzero, hFactorization⟩ :=
        hAnalytic.analyticOrderAt_eq_natCast.mp hOrder.symm
      refine ⟨(fun cNear ↦ conj (fnUnit (conj cNear))),
        lem_analyticAt_conjugateArgumentAndValue hUnitAnalytic, ?_, ?_⟩
      · intro hConjugateZero
        apply hUnitNonzero
        have hRecoveredZero := congrArg conj hConjugateZero
        simpa using hRecoveredZero
      · filter_upwards [lem_eventually_nhds_after_conjugation hFactorization] with cNear hNear
        simpa [fnConjugated] using congrArg conj hNear
  · have hConjugatedNotAnalytic : ¬ AnalyticAt ℂ fnConjugated (conj cPoint) := by
      intro hConjugatedAnalytic
      have hRecoveredAnalytic :=
        lem_analyticAt_conjugateArgumentAndValue hConjugatedAnalytic
      rw [hInvolution, Complex.conj_conj] at hRecoveredAnalytic
      exact hAnalytic hRecoveredAnalytic
    rw [analyticOrderAt_of_not_analyticAt hConjugatedNotAnalytic,
      analyticOrderAt_of_not_analyticAt hAnalytic]

/-- Analytic vanishing order of zeta is invariant under conjugation. -/
theorem thm_riemannZeta_analyticOrder_conjugationInvariant (cPoint : ℂ) :
    analyticOrderAt riemannZeta (conj cPoint) =
      analyticOrderAt riemannZeta cPoint := by
  have hOrder := thm_analyticOrderAt_conjugateArgumentAndValue riemannZeta cPoint
  simpa only [thm_riemannZeta_schwarzReflection, Complex.conj_conj] using hOrder

private def fnRiemannZetaFunctionalPrefactor (cPoint : ℂ) : ℂ :=
  2 * (2 * (Real.pi : ℂ)) ^ (-cPoint) * Complex.Gamma cPoint *
    Complex.cos ((Real.pi : ℂ) * cPoint / 2)

private lemma lem_positiveRealPart_ne_negativeNatural
    {cPoint : ℂ} (hRealPositive : 0 < cPoint.re) (nIndex : ℕ) :
    cPoint ≠ -(nIndex : ℂ) := by
  intro hPoint
  have hReal := congrArg Complex.re hPoint
  simp at hReal
  linarith

private lemma lem_openStrip_ne_one
    {cPoint : ℂ} (hRealLessThanOne : cPoint.re < 1) : cPoint ≠ 1 := by
  intro hPoint
  have hReal := congrArg Complex.re hPoint
  norm_num at hReal
  linarith

/-- The explicit functional-equation prefactor is analytic at every point of
the open critical strip. -/
theorem thm_riemannZetaFunctionalPrefactor_analyticAt
    (cPoint : ℂ) (hRealPositive : 0 < cPoint.re) :
    AnalyticAt ℂ
      (fun cNear ↦
        2 * (2 * (Real.pi : ℂ)) ^ (-cNear) * Complex.Gamma cNear *
          Complex.cos ((Real.pi : ℂ) * cNear / 2)) cPoint := by
  have hPowerAnalytic :
      AnalyticAt ℂ (fun cNear : ℂ ↦ (2 * (Real.pi : ℂ)) ^ (-cNear)) cPoint := by
    rw [Complex.analyticAt_iff_eventually_differentiableAt]
    filter_upwards [] with cNear
    exact differentiableAt_id.neg.const_cpow
      (Or.inl (mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero)))
  have hGammaAnalytic : AnalyticAt ℂ Complex.Gamma cPoint := by
    rw [Complex.analyticAt_iff_eventually_differentiableAt]
    have hPositiveHalfPlane : IsOpen {cNear : ℂ | 0 < cNear.re} :=
      isOpen_lt continuous_const Complex.continuous_re
    filter_upwards [hPositiveHalfPlane.mem_nhds hRealPositive] with cNear hNear
    exact Complex.differentiableAt_Gamma cNear
      (lem_positiveRealPart_ne_negativeNatural hNear)
  exact ((analyticAt_const.mul hPowerAnalytic).mul hGammaAnalytic).mul (by fun_prop)

private lemma lem_cosineFactor_ne_zero_in_openStrip
    {cPoint : ℂ} (hRealPositive : 0 < cPoint.re)
    (hRealLessThanOne : cPoint.re < 1) :
    Complex.cos ((Real.pi : ℂ) * cPoint / 2) ≠ 0 := by
  rw [Complex.cos_ne_zero_iff]
  intro nIndex hCosineArgument
  have hReal : Real.pi * cPoint.re / 2 =
      (2 * (nIndex : ℝ) + 1) * Real.pi / 2 := by
    simpa [Complex.div_re, Complex.mul_re] using
      congrArg Complex.re hCosineArgument
  have hPiPositive : (0 : ℝ) < Real.pi := Real.pi_pos
  have hRadialEqualsOddInteger : cPoint.re = 2 * (nIndex : ℝ) + 1 := by
    have hMul : Real.pi * cPoint.re =
        Real.pi * (2 * (nIndex : ℝ) + 1) := by
      linarith
    exact mul_left_cancel₀ Real.pi_ne_zero hMul
  have hIntegerBounds : (0 : ℝ) < 2 * (nIndex : ℝ) + 1 ∧
      2 * (nIndex : ℝ) + 1 < 1 := by
    rw [← hRadialEqualsOddInteger]
    exact ⟨hRealPositive, hRealLessThanOne⟩
  have hIntegerPositive : (0 : ℤ) < 2 * nIndex + 1 := by
    exact_mod_cast hIntegerBounds.1
  have hIntegerLessThanOne : (2 * nIndex + 1 : ℤ) < 1 := by
    exact_mod_cast hIntegerBounds.2
  omega

/-- The explicit Gamma/power/cosine prefactor is nonzero throughout the open
critical strip. -/
theorem thm_riemannZetaFunctionalPrefactor_ne_zero_in_openStrip
    (cPoint : ℂ) (hRealPositive : 0 < cPoint.re)
    (hRealLessThanOne : cPoint.re < 1) :
    2 * (2 * (Real.pi : ℂ)) ^ (-cPoint) * Complex.Gamma cPoint *
        Complex.cos ((Real.pi : ℂ) * cPoint / 2) ≠ 0 := by
  refine mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) ?_) ?_) ?_
  · exact (Complex.cpow_ne_zero_iff.mpr
      (Or.inl (mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero))))
  · exact Complex.Gamma_ne_zero
      (lem_positiveRealPart_ne_negativeNatural hRealPositive)
  · exact lem_cosineFactor_ne_zero_in_openStrip hRealPositive hRealLessThanOne

private theorem lem_riemannZeta_functionalEquation_in_openStrip
    (cPoint : ℂ) (hRealPositive : 0 < cPoint.re)
    (hRealLessThanOne : cPoint.re < 1) :
    riemannZeta (1 - cPoint) =
      fnRiemannZetaFunctionalPrefactor cPoint * riemannZeta cPoint := by
  simpa [fnRiemannZetaFunctionalPrefactor] using
    riemannZeta_one_sub
      (lem_positiveRealPart_ne_negativeNatural hRealPositive)
      (lem_openStrip_ne_one hRealLessThanOne)

/-- Analytic vanishing order of zeta is invariant under `s ↦ 1 - s` in
the open critical strip. -/
theorem thm_riemannZeta_analyticOrder_oneSubInvariant
    (cPoint : ℂ) (hRealPositive : 0 < cPoint.re)
    (hRealLessThanOne : cPoint.re < 1) :
    analyticOrderAt riemannZeta (1 - cPoint) =
      analyticOrderAt riemannZeta cPoint := by
  have hAffineAnalytic : AnalyticAt ℂ (fun cNear : ℂ ↦ 1 - cNear) cPoint := by
    fun_prop
  have hAffineDerivative : deriv (fun cNear : ℂ ↦ 1 - cNear) cPoint ≠ 0 := by
    rw [deriv_const_sub]
    norm_num
  have hPrefactorAnalytic : AnalyticAt ℂ fnRiemannZetaFunctionalPrefactor cPoint := by
    change AnalyticAt ℂ
      (fun cNear ↦
        2 * (2 * (Real.pi : ℂ)) ^ (-cNear) * Complex.Gamma cNear *
          Complex.cos ((Real.pi : ℂ) * cNear / 2)) cPoint
    exact thm_riemannZetaFunctionalPrefactor_analyticAt cPoint hRealPositive
  have hPrefactorNonzero : fnRiemannZetaFunctionalPrefactor cPoint ≠ 0 := by
    simpa only [fnRiemannZetaFunctionalPrefactor] using
      thm_riemannZetaFunctionalPrefactor_ne_zero_in_openStrip cPoint
        hRealPositive hRealLessThanOne
  have hZetaAnalytic : AnalyticAt ℂ riemannZeta cPoint :=
    thm_riemannZeta_analyticAwayFromPole cPoint (by
      simpa using lem_openStrip_ne_one hRealLessThanOne)
  have hFunctionalEquationEventually :
      (riemannZeta ∘ fun cNear : ℂ ↦ 1 - cNear) =ᶠ[𝓝 cPoint]
        fnRiemannZetaFunctionalPrefactor * riemannZeta := by
    have hOpenStrip : IsOpen {cNear : ℂ | 0 < cNear.re ∧ cNear.re < 1} :=
      (isOpen_lt continuous_const Complex.continuous_re).inter
        (isOpen_lt Complex.continuous_re continuous_const)
    filter_upwards [hOpenStrip.mem_nhds ⟨hRealPositive, hRealLessThanOne⟩] with cNear hNear
    exact lem_riemannZeta_functionalEquation_in_openStrip cNear hNear.1 hNear.2
  calc
    analyticOrderAt riemannZeta (1 - cPoint) =
        analyticOrderAt (riemannZeta ∘ fun cNear : ℂ ↦ 1 - cNear) cPoint := by
      rw [analyticOrderAt_comp_of_deriv_ne_zero hAffineAnalytic hAffineDerivative]
    _ = analyticOrderAt (fnRiemannZetaFunctionalPrefactor * riemannZeta) cPoint :=
      analyticOrderAt_congr hFunctionalEquationEventually
    _ = analyticOrderAt fnRiemannZetaFunctionalPrefactor cPoint +
        analyticOrderAt riemannZeta cPoint :=
      analyticOrderAt_mul hPrefactorAnalytic hZetaAnalytic
    _ = analyticOrderAt riemannZeta cPoint := by
      rw [hPrefactorAnalytic.analyticOrderAt_eq_zero.mpr hPrefactorNonzero, zero_add]

/-- **The trivial zeros of the Riemann zeta function are simple.**

This is the exact missing coefficient fact for the unsmoothed Perron residues.
It is proved from the functional equation at the reflected positive odd
integer: all factors except the cosine are analytic units there, while the
cosine has a simple zero.  No RH input is used. -/
theorem thm_riemannZeta_trivialZero_analyticOrderNat_eq_one
    (n : ℕ) :
    analyticOrderNatAt riemannZeta (-2 * (n + 1) : ℂ) = 1 := by
  let a : ℂ := 2 * ((n : ℂ) + 1) + 1
  let U : ℂ → ℂ := fun s =>
    2 * (2 * (Real.pi : ℂ)) ^ (-s) * Complex.Gamma s *
      riemannZeta s
  let C : ℂ → ℂ := fun s =>
    Complex.cos ((Real.pi : ℂ) * s / 2)

  have haCast : a = ((2 * n + 3 : ℕ) : ℂ) := by
    dsimp [a]; push_cast; ring

  have haRe : a.re = ((2 * n + 3 : ℕ) : ℝ) := by
    rw [haCast]; exact Complex.natCast_re _

  have hARe : 1 < a.re := by
    rw [haRe]
    have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    push_cast
    linarith

  have hANegNat : ∀ k : ℕ, a ≠ -(k : ℂ) := by
    intro k hEq
    have hRe := congrArg Complex.re hEq
    rw [Complex.neg_re, Complex.natCast_re] at hRe
    have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    linarith [hARe, hRe]

  have hAOne : a ≠ 1 := by
    intro hEq
    have hRe := congrArg Complex.re hEq
    rw [hEq] at hARe
    simp at hARe

  have hPowerAnalytic :
      AnalyticAt ℂ (fun s : ℂ => (2 * (Real.pi : ℂ)) ^ (-s)) a := by
    rw [Complex.analyticAt_iff_eventually_differentiableAt]
    filter_upwards [] with s
    exact differentiableAt_id.neg.const_cpow
      (Or.inl (mul_ne_zero (by norm_num)
        (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)))

  have hGammaAnalytic : AnalyticAt ℂ Complex.Gamma a := by
    rw [Complex.analyticAt_iff_eventually_differentiableAt]
    have hPositive : IsOpen {s : ℂ | 0 < s.re} :=
      isOpen_lt continuous_const Complex.continuous_re
    have hA0 : 0 < a.re := lt_trans zero_lt_one hARe
    filter_upwards [hPositive.mem_nhds hA0] with s hs
    exact Complex.differentiableAt_Gamma s
      (lem_positiveRealPart_ne_negativeNatural hs)

  have hZetaAnalytic : AnalyticAt ℂ riemannZeta a :=
    thm_riemannZeta_analyticAwayFromPole a (by simpa using hAOne)

  have hUAnalytic : AnalyticAt ℂ U a := by
    dsimp [U]
    exact ((analyticAt_const.mul hPowerAnalytic).mul hGammaAnalytic).mul
      hZetaAnalytic

  have hPowerNe :
      (2 * (Real.pi : ℂ)) ^ (-a) ≠ 0 :=
    Complex.cpow_ne_zero_iff.mpr
      (Or.inl (mul_ne_zero (by norm_num)
        (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)))

  have hZetaNe : riemannZeta a ≠ 0 := by
    apply riemannZeta_ne_zero_of_one_le_re
    exact le_of_lt hARe

  have hUNe : U a ≠ 0 := by
    dsimp [U]
    exact mul_ne_zero
      (mul_ne_zero
        (mul_ne_zero (by norm_num) hPowerNe)
        (Complex.Gamma_ne_zero hANegNat))
      hZetaNe

  have hCosZero : C a = 0 := by
    dsimp [C]
    rw [Complex.cos_eq_zero_iff]
    refine ⟨((n : ℤ) + 1), ?_⟩
    dsimp [a]
    push_cast
    ring

  have hSinNe :
      Complex.sin ((Real.pi : ℂ) * a / 2) ≠ 0 := by
    intro hSin
    have hTrig :=
      Complex.sin_sq_add_cos_sq ((Real.pi : ℂ) * a / 2)
    dsimp [C] at hCosZero
    rw [hSin, hCosZero] at hTrig
    norm_num at hTrig

  have hInner :
      HasDerivAt
        (fun s : ℂ => (Real.pi : ℂ) * s / 2)
        ((Real.pi : ℂ) / 2) a := by
    simpa using (((hasDerivAt_id a).const_mul (Real.pi : ℂ)).div_const 2)

  have hCDeriv :
      HasDerivAt C
        (-Complex.sin ((Real.pi : ℂ) * a / 2) *
          ((Real.pi : ℂ) / 2)) a := by
    dsimp [C]
    exact
      (Complex.hasDerivAt_cos ((Real.pi : ℂ) * a / 2)).comp a hInner

  have hCDerivNe : deriv C a ≠ 0 := by
    rw [hCDeriv.deriv]
    exact mul_ne_zero
      (neg_ne_zero.mpr hSinNe)
      (div_ne_zero
        (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
        (by norm_num))

  have hCAnalytic : AnalyticAt ℂ C a := by
    dsimp [C]
    fun_prop

  have hCOrder : analyticOrderAt C a = 1 :=
    hCAnalytic.analyticOrderAt_eq_one_of_zero_deriv_ne_zero
      hCosZero hCDerivNe

  have hFunctional :
      (riemannZeta ∘ fun s : ℂ => 1 - s) =ᶠ[𝓝 a] U * C := by
    have hRight : IsOpen {s : ℂ | 1 < s.re} :=
      isOpen_lt continuous_const Complex.continuous_re
    filter_upwards [hRight.mem_nhds hARe] with s hs
    have hsNeg : ∀ k : ℕ, s ≠ -(k : ℂ) := by
      intro k hEq
      have hRe := congrArg Complex.re hEq
      have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      simp at hRe
      linarith
    have hsOne : s ≠ 1 := by
      intro hEq
      rw [hEq] at hs
      simp at hs
    have hFE := riemannZeta_one_sub hsNeg hsOne
    simpa [U, C, Function.comp_apply, mul_assoc, mul_left_comm, mul_comm] using hFE

  have hAffineAnalytic :
      AnalyticAt ℂ (fun s : ℂ => 1 - s) a := by
    fun_prop
  have hAffineDerivative :
      deriv (fun s : ℂ => 1 - s) a ≠ 0 := by
    rw [deriv_const_sub]
    norm_num

  have hOrderAtReflected :
      analyticOrderAt riemannZeta (1 - a) = 1 := by
    calc
      analyticOrderAt riemannZeta (1 - a) =
          analyticOrderAt (riemannZeta ∘ fun s : ℂ => 1 - s) a := by
        rw [analyticOrderAt_comp_of_deriv_ne_zero
          hAffineAnalytic hAffineDerivative]
      _ = analyticOrderAt (U * C) a :=
        analyticOrderAt_congr hFunctional
      _ = analyticOrderAt U a + analyticOrderAt C a :=
        analyticOrderAt_mul hUAnalytic hCAnalytic
      _ = 1 := by
        rw [hUAnalytic.analyticOrderAt_eq_zero.mpr hUNe, hCOrder]
        simp

  have hPoint :
      (1 : ℂ) - a = (-2 * (n + 1) : ℂ) := by
    dsimp [a]
    push_cast
    ring

  have hOrder :
      analyticOrderAt riemannZeta (-2 * (n + 1) : ℂ) = 1 := by
    rw [← hPoint]
    exact hOrderAtReflected

  unfold analyticOrderNatAt
  rw [hOrder]
  simp

/-- Complex conjugation maps a genuine strip zero to a genuine strip zero. -/
noncomputable def fnConjugateNonTrivialZetaZero
    (zZero : TNonTrivialZetaZero) : TNonTrivialZetaZero :=
  ⟨conj (cNonTrivialZetaZero zZero), by
    have hRealPositive : 0 < (cNonTrivialZetaZero zZero).re := by
      simpa [rZeroRadialPosition] using
        lem_nonTrivialZetaZero_realPartPositive zZero
    have hRealLessThanOne : (cNonTrivialZetaZero zZero).re < 1 := by
      simpa [rZeroRadialPosition] using
        lem_nonTrivialZetaZero_realPartLessThanOne zZero
    refine ⟨?_, ?_, ?_⟩
    · rw [thm_riemannZeta_schwarzReflection,
        lem_nonTrivialZetaZero_hasZeroValue, map_zero]
    · simpa using hRealPositive
    · simpa using hRealLessThanOne⟩

/-- Functional reflection maps a genuine strip zero to a genuine strip zero. -/
noncomputable def fnMirrorNonTrivialZetaZero
    (zZero : TNonTrivialZetaZero) : TNonTrivialZetaZero :=
  ⟨fnCriticalMirror (cNonTrivialZetaZero zZero), by
    have hRealPositive := lem_nonTrivialZetaZero_realPartPositive zZero
    have hRealLessThanOne := lem_nonTrivialZetaZero_realPartLessThanOne zZero
    have hRealPositive' : 0 < (cNonTrivialZetaZero zZero).re := by
      simpa [rZeroRadialPosition] using hRealPositive
    have hRealLessThanOne' : (cNonTrivialZetaZero zZero).re < 1 := by
      simpa [rZeroRadialPosition] using hRealLessThanOne
    refine ⟨?_, ?_, ?_⟩
    · rw [fnCriticalMirror,
        lem_riemannZeta_functionalEquation_in_openStrip _ (by simpa) (by simpa),
        thm_riemannZeta_schwarzReflection,
        lem_nonTrivialZetaZero_hasZeroValue, map_zero, mul_zero]
    · rw [thm_criticalMirror_realPart]
      linarith
    · rw [thm_criticalMirror_realPart]
      linarith⟩

lemma lem_conjugateNonTrivialZetaZero_complexSupport
    (zZero : TNonTrivialZetaZero) :
    cNonTrivialZetaZero (fnConjugateNonTrivialZetaZero zZero) =
      conj (cNonTrivialZetaZero zZero) :=
  rfl

lemma lem_mirrorNonTrivialZetaZero_complexSupport
    (zZero : TNonTrivialZetaZero) :
    cNonTrivialZetaZero (fnMirrorNonTrivialZetaZero zZero) =
      fnCriticalMirror (cNonTrivialZetaZero zZero) :=
  rfl

/-- Schwarz conjugation preserves the complete F01 predicate: zeta vanishes
and both strict strip inequalities remain true. -/
theorem thm_complexConjugate_preservesNonTrivialZetaZero
    (zZero : TNonTrivialZetaZero) :
    PIsNonTrivialZetaZero (conj (cNonTrivialZetaZero zZero)) :=
  (fnConjugateNonTrivialZetaZero zZero).2

/-- Functional reflection preserves the complete F01 predicate: zeta
vanishes and the reflected real part remains in the open strip. -/
theorem thm_criticalMirror_preservesNonTrivialZetaZero
    (zZero : TNonTrivialZetaZero) :
    PIsNonTrivialZetaZero
      (fnCriticalMirror (cNonTrivialZetaZero zZero)) :=
  (fnMirrorNonTrivialZetaZero zZero).2

theorem thm_complexConjugate_preservesZetaZeroMultiplicity
    (zZero : TNonTrivialZetaZero) :
    nZetaZeroMultiplicity (fnConjugateNonTrivialZetaZero zZero) =
      nZetaZeroMultiplicity zZero := by
  unfold nZetaZeroMultiplicity analyticOrderNatAt
  change (analyticOrderAt riemannZeta (conj (cNonTrivialZetaZero zZero))).toNat = _
  exact congrArg ENat.toNat
    (thm_riemannZeta_analyticOrder_conjugationInvariant
      (cNonTrivialZetaZero zZero))

theorem thm_criticalMirror_preservesZetaZeroMultiplicity
    (zZero : TNonTrivialZetaZero) :
    nZetaZeroMultiplicity (fnMirrorNonTrivialZetaZero zZero) =
      nZetaZeroMultiplicity zZero := by
  unfold nZetaZeroMultiplicity analyticOrderNatAt
  change (analyticOrderAt riemannZeta
    (1 - conj (cNonTrivialZetaZero zZero))).toNat = _
  rw [thm_riemannZeta_analyticOrder_oneSubInvariant]
  · exact congrArg ENat.toNat
      (thm_riemannZeta_analyticOrder_conjugationInvariant
        (cNonTrivialZetaZero zZero))
  · simpa [rZeroRadialPosition] using
      lem_nonTrivialZetaZero_realPartPositive zZero
  · simpa [rZeroRadialPosition] using
      lem_nonTrivialZetaZero_realPartLessThanOne zZero

end

end RHV2Fresh
