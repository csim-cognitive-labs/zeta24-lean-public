/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

import RHV2Fresh.Prime.ExplicitFormula.PerronBoundaryAssembly
import RHV2Fresh.Prime.ExplicitFormula.PerronSideIntegrals

/-!
# RHV2 Fresh — the safe Perron remaining boundary, reduced to P4a

ACTIVE_ROUTE — M9a (master joint #3), contract §4.3 G of the V3 Lean master.

This module consumes the two already-CLOSED sides of the safe Perron rectangle —
P4b (`thm_safeFarLeftHorizontal_tendsto_zero`, far-left horizontal) and P5
(`thm_safeLeftVertical_tendsto_zero`, left vertical) — together with the pole
completeness of the safe rectangle (`thm_safePerronIntegrand_analyticAt`), to
reduce `cSafePerronRemainingBoundary` to the single still-open side P4a: the
two central horizontal segments `Re s ∈ [-1, 2]` at height `± rSafeContourHeight R`.

No `sorry`, no `admit`, no new `axiom`.  No zero-free premise beyond what is
already produced upstream.  No new hypothesis is introduced beyond the named
P4a residual `PSafeCentralHorizontalVanishes`.
-/

noncomputable section

namespace RHV2Fresh

open Complex Filter Set Topology MeasureTheory

/-! ## The missing continuity input: the central horizontal segment

`thm_unsmoothedZetaPerronIntegrand_continuousOn_safeHorizontal_left` only covers
`Re s ≤ -1`.  The central segment `Re s ∈ [-1, 2]` is off every pole of the safe
rectangle for a different reason: its height is exactly `± rSafeContourHeight R`,
which is never a genuine zero ordinate, and its real part is bounded away from
`0` and `1` in absolute value only through the *global* pole-completeness /
holomorphy-off-finset facts already produced for the whole safe rectangle. -/

private theorem thm_unsmoothedZetaPerronIntegrand_continuousOn_safeCentralHorizontal
    {R : ℝ} (hR : 2 < R) {x : ℝ} (hx : 0 < x) {h : ℝ}
    (hh : h = rSafeContourHeight R ∨ h = -(rSafeContourHeight R)) :
    ContinuousOn
      (fun sigma : ℝ => cUnsmoothedZetaPerronIntegrand x
        ((sigma : ℂ) + (h : ℂ) * Complex.I))
      (Set.Icc (-1 : ℝ) 2) := by
  intro sigma hsigma
  have hHeight : R < rSafeContourHeight R := thm_safeContourHeight_gt R
  have hLeft : rSafeContourHeight R < rSafeLeftAbscissa R :=
    thm_safeLeftAbscissa_gt_safeContourHeight R
  have hHpos : 0 < rSafeContourHeight R := by linarith
  set s : ℂ := (sigma : ℂ) + (h : ℂ) * Complex.I with hsdef
  have hsre : s.re = sigma := by simp [hsdef]
  have hsim : s.im = h := by simp [hsdef]
  have hsimne : s.im ≠ 0 := by
    rw [hsim]
    rcases hh with rfl | rfl <;> linarith
  have hMem : s ∈ Rectangle (cSafePerronLowerCorner R) (cSafePerronUpperCorner R) := by
    rw [Rectangle, mem_reProdIm, Set.uIcc_of_le (thm_safePerronRectangle_re_le hR),
      Set.uIcc_of_le (thm_safePerronRectangle_im_le hR),
      thm_safePerronLowerCorner_re, thm_safePerronUpperCorner_re,
      thm_safePerronLowerCorner_im, thm_safePerronUpperCorner_im, hsre, hsim]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · linarith [hsigma.1]
    · linarith [hsigma.2]
    · rcases hh with rfl | rfl
      · exact ⟨by linarith, le_refl _⟩
      · exact ⟨le_refl _, by linarith⟩
  have hNot : s ∉ finsetSafePerronPoles R := by
    intro hMemPoles
    rw [thm_mem_finsetSafePerronPoles] at hMemPoles
    rcases hMemPoles with h1 | h1 | ⟨hGenuine, -⟩ | ⟨n, -, h1⟩
    · exact hsimne (by rw [h1]; simp)
    · exact hsimne (by rw [h1]; simp)
    · refine thm_safeContourHeight_ne_zeroOrdinate R hGenuine ?_
      rw [hsim]
      rcases hh with rfl | rfl
      · exact abs_of_nonneg hHpos.le
      · rw [abs_neg]; exact abs_of_nonneg hHpos.le
    · exact hsimne (by rw [h1, thm_cTrivialZeroPoint_im])
  have hdiff : DifferentiableAt ℂ (cUnsmoothedZetaPerronIntegrand x) s :=
    (thm_safePerronIntegrand_analyticAt hR hx hMem hNot).differentiableAt
  have hmap : ContinuousAt (fun u : ℝ => (u : ℂ) + (h : ℂ) * Complex.I) sigma := by fun_prop
  exact (ContinuousAt.comp (x := sigma) hdiff.continuousAt hmap).continuousWithinAt

/-! ## P4a — the still-open side, named exactly and with nothing else assumed -/

/-- P4a — the only still-open side of the safe Perron rectangle: the two
central horizontal segments `Re s ∈ [-1, 2]` at heights `± rSafeContourHeight R`. -/
def PSafeCentralHorizontalVanishes (x : ℝ) : Prop :=
  Filter.Tendsto
    (fun R : ℝ =>
      ‖∫ sigma in (-1 : ℝ)..2, cUnsmoothedZetaPerronIntegrand x
          ((sigma : ℂ) + ((rSafeContourHeight R : ℝ) : ℂ) * Complex.I)‖ +
      ‖∫ sigma in (-1 : ℝ)..2, cUnsmoothedZetaPerronIntegrand x
          ((sigma : ℂ) + ((-(rSafeContourHeight R) : ℝ) : ℂ) * Complex.I)‖)
    Filter.atTop (nhds 0)

/-! ## Splitting each safe horizontal side into far-left + central -/

private theorem thm_safeHorizontal_split
    {R : ℝ} (hR : 2 < R) {x : ℝ} (hx : 0 < x) {h : ℝ}
    (hh : h = rSafeContourHeight R ∨ h = -(rSafeContourHeight R)) :
    (∫ sigma in (-(rSafeLeftAbscissa R))..(-1 : ℝ),
        cUnsmoothedZetaPerronIntegrand x ((sigma : ℂ) + (h : ℂ) * Complex.I)) +
      (∫ sigma in (-1 : ℝ)..2,
        cUnsmoothedZetaPerronIntegrand x ((sigma : ℂ) + (h : ℂ) * Complex.I)) =
      ∫ sigma in (-(rSafeLeftAbscissa R))..2,
        cUnsmoothedZetaPerronIntegrand x ((sigma : ℂ) + (h : ℂ) * Complex.I) := by
  have hHeight : R < rSafeContourHeight R := thm_safeContourHeight_gt R
  have hLeft : rSafeContourHeight R < rSafeLeftAbscissa R :=
    thm_safeLeftAbscissa_gt_safeContourHeight R
  have hLe : -(rSafeLeftAbscissa R) ≤ (-1 : ℝ) := by linarith
  have hhabs : 1 ≤ |h| := by
    rcases hh with rfl | rfl
    · rw [abs_of_nonneg (by linarith : (0:ℝ) ≤ rSafeContourHeight R)]; linarith
    · rw [abs_neg, abs_of_nonneg (by linarith : (0:ℝ) ≤ rSafeContourHeight R)]; linarith
  have hfarcont : ContinuousOn
      (fun sigma : ℝ => cUnsmoothedZetaPerronIntegrand x
        ((sigma : ℂ) + (h : ℂ) * Complex.I)) (Set.Icc (-(rSafeLeftAbscissa R)) (-1)) :=
    (thm_unsmoothedZetaPerronIntegrand_continuousOn_safeHorizontal_left x R h hx hhabs).mono
      (fun u hu => hu.2)
  have hfarint : IntervalIntegrable
      (fun sigma : ℝ => cUnsmoothedZetaPerronIntegrand x
        ((sigma : ℂ) + (h : ℂ) * Complex.I)) volume (-(rSafeLeftAbscissa R)) (-1) :=
    hfarcont.intervalIntegrable_of_Icc hLe
  have hcentralcont :=
    thm_unsmoothedZetaPerronIntegrand_continuousOn_safeCentralHorizontal hR hx hh
  have hcentralint : IntervalIntegrable
      (fun sigma : ℝ => cUnsmoothedZetaPerronIntegrand x
        ((sigma : ℂ) + (h : ℂ) * Complex.I)) volume (-1) 2 := by
    have hcentralcont' : ContinuousOn
        (fun sigma : ℝ => cUnsmoothedZetaPerronIntegrand x
          ((sigma : ℂ) + (h : ℂ) * Complex.I)) (Set.uIcc (-1 : ℝ) 2) := by
      rwa [Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 2)]
    exact hcentralcont'.intervalIntegrable
  exact intervalIntegral.integral_add_adjacent_intervals hfarint hcentralint

/-! ## The assembly theorem -/

theorem thm_safePerronRemainingBoundary_tendsto_zero
    (x : ℝ) (hx : 1 < x) (hCentral : PSafeCentralHorizontalVanishes x) :
    Filter.Tendsto (fun R : ℝ => (cSafePerronRemainingBoundary x R).re)
      Filter.atTop (nhds 0) := by
  have hx0 : 0 < x := lt_trans zero_lt_one hx
  -- The four already-closed pieces, all tending to zero, renormalized to the
  -- exact heights `± rSafeContourHeight R` used by `cSafePerronRemainingBoundary`.
  have hAfar : Filter.Tendsto (fun R : ℝ => ‖∫ sigma in (-(rSafeLeftAbscissa R))..(-1 : ℝ),
      cUnsmoothedZetaPerronIntegrand x
        ((sigma : ℂ) + ((-(rSafeContourHeight R) : ℝ) : ℂ) * Complex.I)‖)
      Filter.atTop (nhds 0) := by
    simpa [neg_one_mul] using thm_safeFarLeftHorizontal_tendsto_zero x hx (-1) (Or.inr rfl)
  have hBfar : Filter.Tendsto (fun R : ℝ => ‖∫ sigma in (-(rSafeLeftAbscissa R))..(-1 : ℝ),
      cUnsmoothedZetaPerronIntegrand x
        ((sigma : ℂ) + ((rSafeContourHeight R : ℝ) : ℂ) * Complex.I)‖)
      Filter.atTop (nhds 0) := by
    simpa [one_mul] using thm_safeFarLeftHorizontal_tendsto_zero x hx 1 (Or.inl rfl)
  have hVert := thm_safeLeftVertical_tendsto_zero x hx
  have hMajor : Filter.Tendsto
      (fun R : ℝ =>
        (1 / (2 * Real.pi)) *
          ((‖∫ sigma in (-(rSafeLeftAbscissa R))..(-1 : ℝ),
                cUnsmoothedZetaPerronIntegrand x
                  ((sigma : ℂ) + ((-(rSafeContourHeight R) : ℝ) : ℂ) * Complex.I)‖ +
              ‖∫ sigma in (-(rSafeLeftAbscissa R))..(-1 : ℝ),
                cUnsmoothedZetaPerronIntegrand x
                  ((sigma : ℂ) + ((rSafeContourHeight R : ℝ) : ℂ) * Complex.I)‖) +
            (‖∫ sigma in (-1 : ℝ)..2, cUnsmoothedZetaPerronIntegrand x
                  ((sigma : ℂ) + ((rSafeContourHeight R : ℝ) : ℂ) * Complex.I)‖ +
              ‖∫ sigma in (-1 : ℝ)..2, cUnsmoothedZetaPerronIntegrand x
                  ((sigma : ℂ) + ((-(rSafeContourHeight R) : ℝ) : ℂ) * Complex.I)‖) +
            ‖cFreshVIntegral (cUnsmoothedZetaPerronIntegrand x)
                (-(rSafeLeftAbscissa R)) (-(rSafeContourHeight R)) (rSafeContourHeight R)‖))
      Filter.atTop (nhds 0) := by
    have hsum := ((hAfar.add hBfar).add hCentral).add hVert
    have hsum0 : (0 : ℝ) + 0 + 0 + 0 = 0 := by ring
    rw [hsum0] at hsum
    have := hsum.const_mul (1 / (2 * Real.pi))
    simpa [mul_zero] using this
  have hbound : ∀ᶠ R : ℝ in Filter.atTop,
      ‖cSafePerronRemainingBoundary x R‖ ≤
        (1 / (2 * Real.pi)) *
          ((‖∫ sigma in (-(rSafeLeftAbscissa R))..(-1 : ℝ),
                cUnsmoothedZetaPerronIntegrand x
                  ((sigma : ℂ) + ((-(rSafeContourHeight R) : ℝ) : ℂ) * Complex.I)‖ +
              ‖∫ sigma in (-(rSafeLeftAbscissa R))..(-1 : ℝ),
                cUnsmoothedZetaPerronIntegrand x
                  ((sigma : ℂ) + ((rSafeContourHeight R : ℝ) : ℂ) * Complex.I)‖) +
            (‖∫ sigma in (-1 : ℝ)..2, cUnsmoothedZetaPerronIntegrand x
                  ((sigma : ℂ) + ((rSafeContourHeight R : ℝ) : ℂ) * Complex.I)‖ +
              ‖∫ sigma in (-1 : ℝ)..2, cUnsmoothedZetaPerronIntegrand x
                  ((sigma : ℂ) + ((-(rSafeContourHeight R) : ℝ) : ℂ) * Complex.I)‖) +
            ‖cFreshVIntegral (cUnsmoothedZetaPerronIntegrand x)
                (-(rSafeLeftAbscissa R)) (-(rSafeContourHeight R)) (rSafeContourHeight R)‖) := by
    filter_upwards [Filter.eventually_gt_atTop (2 : ℝ)] with R hR
    have hAeq := thm_safeHorizontal_split hR hx0 (h := -(rSafeContourHeight R)) (Or.inr rfl)
    have hBeq := thm_safeHorizontal_split hR hx0 (h := rSafeContourHeight R) (Or.inl rfl)
    unfold cSafePerronRemainingBoundary cFreshHIntegral
    rw [← hAeq, ← hBeq]
    set A1 := ∫ sigma in (-(rSafeLeftAbscissa R))..(-1 : ℝ), cUnsmoothedZetaPerronIntegrand x
        ((sigma : ℂ) + ((-(rSafeContourHeight R) : ℝ) : ℂ) * Complex.I) with hA1def
    set A2 := ∫ sigma in (-1 : ℝ)..2, cUnsmoothedZetaPerronIntegrand x
        ((sigma : ℂ) + ((-(rSafeContourHeight R) : ℝ) : ℂ) * Complex.I) with hA2def
    set B1 := ∫ sigma in (-(rSafeLeftAbscissa R))..(-1 : ℝ), cUnsmoothedZetaPerronIntegrand x
        ((sigma : ℂ) + ((rSafeContourHeight R : ℝ) : ℂ) * Complex.I) with hB1def
    set B2 := ∫ sigma in (-1 : ℝ)..2, cUnsmoothedZetaPerronIntegrand x
        ((sigma : ℂ) + ((rSafeContourHeight R : ℝ) : ℂ) * Complex.I) with hB2def
    set Cint := cFreshVIntegral (cUnsmoothedZetaPerronIntegrand x)
        (-(rSafeLeftAbscissa R)) (-(rSafeContourHeight R)) (rSafeContourHeight R) with hCdef
    have hnormfactor : ‖(1 / (2 * (Real.pi : ℂ) * Complex.I) : ℂ)‖ = 1 / (2 * Real.pi) := by
      rw [norm_div, norm_one, norm_mul, norm_mul, Complex.norm_I, mul_one,
        Complex.norm_two, Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos]
    rw [norm_mul, hnormfactor]
    have hsplit : A1 + A2 - (B1 + B2) - Cint = (A1 - B1) + (A2 - B2) + (-Cint) := by ring
    rw [hsplit]
    have h1 : ‖(A1 - B1) + (A2 - B2) + (-Cint)‖ ≤
        ‖(A1 - B1) + (A2 - B2)‖ + ‖(-Cint : ℂ)‖ := norm_add_le _ _
    have h2 : ‖(A1 - B1) + (A2 - B2)‖ ≤ ‖A1 - B1‖ + ‖A2 - B2‖ := norm_add_le _ _
    have h3 : ‖A1 - B1‖ ≤ ‖A1‖ + ‖B1‖ := norm_sub_le _ _
    have h4 : ‖A2 - B2‖ ≤ ‖A2‖ + ‖B2‖ := norm_sub_le _ _
    have h5 : ‖(-Cint : ℂ)‖ = ‖Cint‖ := norm_neg _
    have hgoal : ‖(A1 - B1) + (A2 - B2) + (-Cint)‖ ≤
        (‖A1‖ + ‖B1‖) + (‖B2‖ + ‖A2‖) + ‖Cint‖ := by
      nlinarith [h1, h2, h3, h4, h5]
    have hpos : (0 : ℝ) ≤ 1 / (2 * Real.pi) := by positivity
    exact mul_le_mul_of_nonneg_left hgoal hpos
  have hsqueeze : Filter.Tendsto (cSafePerronRemainingBoundary x) Filter.atTop (nhds 0) :=
    squeeze_zero_norm' hbound hMajor
  have hcont : Filter.Tendsto (fun R : ℝ => (cSafePerronRemainingBoundary x R).re)
      Filter.atTop (nhds ((0 : ℂ).re)) :=
    (Complex.continuous_re.tendsto 0).comp hsqueeze
  simpa using hcont

end RHV2Fresh

