/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

import RHV2Fresh.Zeta.LocalZeroDensity
import RHV2Fresh.Zeta.FixedBandZeroCount
import RHV2Fresh.Prime.ExplicitFormula.ContourHeight

/-!
# RHV2 Fresh — the unit-band zero contribution vanishes

Authority: `docs/RHV2_STRATEGIE_MATHEMATIQUE.md` §70, mission §16 (M9a).

The symmetric truncated zero sum `cSymmetricZeroSum x R` is compared, at the safe
contour height `rSafeContourHeight R`, with the truncation at level `R` itself.
The two differ only by the finitely many genuine zeros of the *unit band*
`R < |Im rho| <= rSafeContourHeight R < R + 1`.

This module proves that the resulting discrepancy in the real part of the
truncated sum vanishes as `R -> infinity`. The proof is a multiplicity-weighted
four-fold folding of the unit band into the fixed-radius Jensen disc
`closedBall (2 + (R + 1 / 2) I) 1.6`, using:

* Schwarz conjugation and the functional reflection `s -> 1 - s`, which
  preserve analytic multiplicity (`RHV2Fresh.Zeta.ReflectionAnalytic`);
* the unconditional local zero density `O(log T)` on that disc
  (`RHV2Fresh.Zeta.LocalZeroDensity`);
* the elementary pointwise estimate `|x^rho / rho| <= x / R` on the band.

No `sorry`, no `admit`, no new `axiom`.
-/

namespace RHV2Fresh

open Complex Filter Set Topology Metric
open scoped ComplexConjugate

noncomputable section

/-! ## Step A — the unit zero band and the sum difference -/

open Classical in
/-- The genuine zeros lying in the unit band between the truncation level `R`
and the safe contour height `rSafeContourHeight R`. -/
def finsetUnitZeroBand (R : ℝ) : Finset ℂ :=
  finsetSymmetricZeroWindow (rSafeContourHeight R) \ finsetSymmetricZeroWindow R

/-- Membership in the unit zero band: a genuine zero whose height lies strictly
above `R` and at most at the safe contour height. -/
theorem thm_mem_finsetUnitZeroBand {R : ℝ} {p : ℂ} :
    p ∈ finsetUnitZeroBand R ↔
      PIsNonTrivialZetaZero p ∧ R < |p.im| ∧ |p.im| ≤ rSafeContourHeight R := by
  unfold finsetUnitZeroBand
  rw [Finset.mem_sdiff, thm_mem_finsetSymmetricZeroWindow, thm_mem_finsetSymmetricZeroWindow]
  constructor
  · rintro ⟨⟨hGenuine, hHigh⟩, hNotLow⟩
    refine ⟨hGenuine, ?_, hHigh⟩
    by_contra hLe
    exact hNotLow ⟨hGenuine, not_lt.mp hLe⟩
  · rintro ⟨hGenuine, hGt, hHigh⟩
    exact ⟨⟨hGenuine, hHigh⟩, fun hLow => absurd hLow.2 (not_le.mpr hGt)⟩

/-- The truncated sum difference at safe height `H R` versus `R` is exactly the
sum of the labelled zero contributions over the unit band. -/
theorem thm_symmetricZeroSum_sub_eq_bandSum (x R : ℝ) :
    cSymmetricZeroSum x (rSafeContourHeight R) - cSymmetricZeroSum x R
      = ∑ p ∈ finsetUnitZeroBand R, cZeroContribution x p := by
  have hSub : finsetSymmetricZeroWindow R ⊆ finsetSymmetricZeroWindow (rSafeContourHeight R) :=
    thm_symmetricZeroWindow_mono (le_of_lt (thm_safeContourHeight_gt R))
  have hSd :
      ∑ p ∈ finsetUnitZeroBand R, cZeroContribution x p +
          ∑ p ∈ finsetSymmetricZeroWindow R, cZeroContribution x p
        = ∑ p ∈ finsetSymmetricZeroWindow (rSafeContourHeight R), cZeroContribution x p := by
    unfold finsetUnitZeroBand
    exact Finset.sum_sdiff hSub
  unfold cSymmetricZeroSum
  rw [← hSd]
  ring

/-! ## Step D — the four-fold multiplicity-weighted folding of the unit band -/

-- The point-level multiplicity symmetries (`thm_nZeroPointMultiplicity_conj`,
-- `_mirror`, `_oneSub`), the Finset form of the Jensen disc bound
-- (`lem_divisor_eq_multiplicity`, `thm_discFinsetMultiplicity_le_log`) and the
-- generic quadrant-folding lemmas (`lem_transform_in_band_disc`,
-- `lem_fold_sum_le_log`) now live in `RHV2Fresh.Zeta.FixedBandZeroCount`,
-- strictly below `ContourHeight` in the import graph, since they are
-- contour-free and are shared with the fixed-band zero count used to make
-- `rSafeContourHeight` a quantitatively separated height.

set_option maxHeartbeats 1000000 in
-- The four-quadrant fold below chains many `Finset.filter`/`Finset.sum` rewrites
-- over the same underlying band, which pushes elaboration past the default limit.
/-- **The multiplicity-weighted sum over the unit band is `O(log R)`.**
Obtained by folding the band's four sign/side quadrants into the fixed-radius
Jensen disc via the identity, `1 - conj ·`, `conj ·` and `1 - ·` respectively. -/
theorem thm_bandMultiplicity_le_log :
    ∃ K : ℝ, 0 < K ∧ ∀ R : ℝ, 4 ≤ R →
      ∑ p ∈ finsetUnitZeroBand R, (nZeroPointMultiplicity p : ℝ) ≤ 4 * K * Real.log R := by
  obtain ⟨K, hKpos, hBound⟩ := thm_discFinsetMultiplicity_le_log
  refine ⟨K, hKpos, fun R hR => ?_⟩
  have hR0 : (0:ℝ) < R := by linarith
  set band := finsetUnitZeroBand R with hband_def
  have hExtract : ∀ {p : ℂ}, p ∈ band →
      (0 < p.re ∧ p.re < 1) ∧ R < |p.im| ∧ |p.im| ≤ rSafeContourHeight R := by
    intro p hp
    obtain ⟨hGen, hGt, hLe⟩ := thm_mem_finsetUnitZeroBand.mp hp
    exact ⟨⟨hGen.2.1, hGen.2.2⟩, hGt, hLe⟩
  have hHR1 : rSafeContourHeight R < R + 1 := thm_safeContourHeight_lt R
  have hNegIm : ∀ {p : ℂ}, p ∈ band → ¬ (0 < p.im) → p.im < 0 := by
    intro p hp hNotPos
    obtain ⟨_, hGt, _⟩ := hExtract hp
    have hAbsPos : (0:ℝ) < |p.im| := lt_trans hR0 hGt
    have hNe : p.im ≠ 0 := abs_pos.mp hAbsPos
    exact lt_of_le_of_ne (not_lt.mp hNotPos) hNe
  -- Quadrant 1: im > 0, re ≥ 1 / 2, transported by the identity.
  have hT1 : ∀ p ∈ (band.filter (fun p => 0 < p.im)).filter (fun p => 1 / 2 ≤ p.re),
      nZeroPointMultiplicity (id p) = nZeroPointMultiplicity p ∧
        1 / 2 ≤ (id p : ℂ).re ∧ (id p : ℂ).re < 1 ∧ R < (id p : ℂ).im ∧ (id p : ℂ).im < R + 1 := by
    intro p hp
    rw [Finset.mem_filter, Finset.mem_filter] at hp
    obtain ⟨⟨hBand, hIm⟩, hRe⟩ := hp
    obtain ⟨⟨_, hReLt1⟩, hGt, hLe⟩ := hExtract hBand
    have habs : |p.im| = p.im := abs_of_pos hIm
    refine ⟨rfl, hRe, hReLt1, ?_, ?_⟩
    · rw [habs] at hGt; exact hGt
    · have hlt : p.im < R + 1 := by
        have h' := hLe.trans_lt hHR1
        rwa [habs] at h'
      exact hlt
  have hQ1 : ∑ p ∈ (band.filter (fun p => 0 < p.im)).filter (fun p => 1 / 2 ≤ p.re),
      (nZeroPointMultiplicity p : ℝ) ≤ K * Real.log R :=
    lem_fold_sum_le_log hR hBound (f := id) (fun _ _ h => h) hT1
  -- Quadrant 2: im > 0, re < 1 / 2, transported by `1 - conj ·`.
  have hT2 : ∀ p ∈ (band.filter (fun p => 0 < p.im)).filter (fun p => ¬ (1 / 2 ≤ p.re)),
      nZeroPointMultiplicity (1 - (starRingEnd ℂ) p) = nZeroPointMultiplicity p ∧
        1 / 2 ≤ (1 - (starRingEnd ℂ) p).re ∧ (1 - (starRingEnd ℂ) p).re < 1 ∧
          R < (1 - (starRingEnd ℂ) p).im ∧ (1 - (starRingEnd ℂ) p).im < R + 1 := by
    intro p hp
    rw [Finset.mem_filter, Finset.mem_filter] at hp
    obtain ⟨⟨hBand, hIm⟩, hRe⟩ := hp
    obtain ⟨⟨hRePos, hReLt1⟩, hGt, hLe⟩ := hExtract hBand
    have hReLtHalf : p.re < 1 / 2 := not_le.mp hRe
    have habs : |p.im| = p.im := abs_of_pos hIm
    have hqRe : (1 - (starRingEnd ℂ) p).re = 1 - p.re := by simp
    have hqIm : (1 - (starRingEnd ℂ) p).im = p.im := by simp
    refine ⟨thm_nZeroPointMultiplicity_mirror hRePos hReLt1, ?_, ?_, ?_, ?_⟩
    · rw [hqRe]; linarith
    · rw [hqRe]; linarith
    · rw [hqIm, ← habs]; exact hGt
    · rw [hqIm]
      have h' := hLe.trans_lt hHR1
      rwa [habs] at h'
  have hQ2 : ∑ p ∈ (band.filter (fun p => 0 < p.im)).filter (fun p => ¬ (1 / 2 ≤ p.re)),
      (nZeroPointMultiplicity p : ℝ) ≤ K * Real.log R :=
    lem_fold_sum_le_log hR hBound
      (f := fun p => 1 - (starRingEnd ℂ) p)
      (by
        intro a b hab
        have : (starRingEnd ℂ) a = (starRingEnd ℂ) b := sub_right_injective hab
        exact (starRingEnd ℂ).injective this)
      hT2
  -- Quadrant 3: im ≤ 0, re ≥ 1 / 2, transported by `conj ·`.
  have hT3 : ∀ p ∈ (band.filter (fun p => ¬ (0 < p.im))).filter (fun p => 1 / 2 ≤ p.re),
      nZeroPointMultiplicity ((starRingEnd ℂ) p) = nZeroPointMultiplicity p ∧
        1 / 2 ≤ ((starRingEnd ℂ) p).re ∧ ((starRingEnd ℂ) p).re < 1 ∧
          R < ((starRingEnd ℂ) p).im ∧ ((starRingEnd ℂ) p).im < R + 1 := by
    intro p hp
    rw [Finset.mem_filter, Finset.mem_filter] at hp
    obtain ⟨⟨hBand, hNotIm⟩, hRe⟩ := hp
    obtain ⟨⟨_, hReLt1⟩, hGt, hLe⟩ := hExtract hBand
    have hImNeg : p.im < 0 := hNegIm hBand hNotIm
    have habs : |p.im| = -p.im := abs_of_neg hImNeg
    have hqRe : ((starRingEnd ℂ) p).re = p.re := Complex.conj_re p
    have hqIm : ((starRingEnd ℂ) p).im = -p.im := Complex.conj_im p
    refine ⟨thm_nZeroPointMultiplicity_conj p, ?_, ?_, ?_, ?_⟩
    · rw [hqRe]; exact hRe
    · rw [hqRe]; exact hReLt1
    · rw [hqIm, ← habs]; exact hGt
    · rw [hqIm]
      have h' := hLe.trans_lt hHR1
      rwa [habs] at h'
  have hQ3 : ∑ p ∈ (band.filter (fun p => ¬ (0 < p.im))).filter (fun p => 1 / 2 ≤ p.re),
      (nZeroPointMultiplicity p : ℝ) ≤ K * Real.log R :=
    lem_fold_sum_le_log hR hBound (f := starRingEnd ℂ) (starRingEnd ℂ).injective hT3
  -- Quadrant 4: im ≤ 0, re < 1 / 2, transported by `1 - ·`.
  have hT4 : ∀ p ∈ (band.filter (fun p => ¬ (0 < p.im))).filter (fun p => ¬ (1 / 2 ≤ p.re)),
      nZeroPointMultiplicity (1 - p) = nZeroPointMultiplicity p ∧
        1 / 2 ≤ (1 - p).re ∧ (1 - p).re < 1 ∧ R < (1 - p).im ∧ (1 - p).im < R + 1 := by
    intro p hp
    rw [Finset.mem_filter, Finset.mem_filter] at hp
    obtain ⟨⟨hBand, hNotIm⟩, hRe⟩ := hp
    obtain ⟨⟨hRePos, hReLt1⟩, hGt, hLe⟩ := hExtract hBand
    have hReLtHalf : p.re < 1 / 2 := not_le.mp hRe
    have hImNeg : p.im < 0 := hNegIm hBand hNotIm
    have habs : |p.im| = -p.im := abs_of_neg hImNeg
    have hqRe : (1 - p).re = 1 - p.re := by simp
    have hqIm : (1 - p).im = -p.im := by simp
    refine ⟨thm_nZeroPointMultiplicity_oneSub hRePos hReLt1, ?_, ?_, ?_, ?_⟩
    · rw [hqRe]; linarith
    · rw [hqRe]; linarith
    · rw [hqIm, ← habs]; exact hGt
    · rw [hqIm]
      have h' := hLe.trans_lt hHR1
      rwa [habs] at h'
  have hQ4 : ∑ p ∈ (band.filter (fun p => ¬ (0 < p.im))).filter (fun p => ¬ (1 / 2 ≤ p.re)),
      (nZeroPointMultiplicity p : ℝ) ≤ K * Real.log R :=
    lem_fold_sum_le_log hR hBound (f := fun p => 1 - p) sub_right_injective hT4
  -- Assemble the four quadrants into the whole band.
  have hSplit1 :
      ∑ p ∈ (band.filter (fun p => 0 < p.im)).filter (fun p => 1 / 2 ≤ p.re),
          (nZeroPointMultiplicity p : ℝ) +
        ∑ p ∈ (band.filter (fun p => 0 < p.im)).filter (fun p => ¬ (1 / 2 ≤ p.re)),
          (nZeroPointMultiplicity p : ℝ)
      = ∑ p ∈ band.filter (fun p => 0 < p.im), (nZeroPointMultiplicity p : ℝ) :=
    Finset.sum_filter_add_sum_filter_not (band.filter (fun p => 0 < p.im))
      (fun p => 1 / 2 ≤ p.re) (fun p => (nZeroPointMultiplicity p : ℝ))
  have hSplit2 :
      ∑ p ∈ (band.filter (fun p => ¬ (0 < p.im))).filter (fun p => 1 / 2 ≤ p.re),
          (nZeroPointMultiplicity p : ℝ) +
        ∑ p ∈ (band.filter (fun p => ¬ (0 < p.im))).filter (fun p => ¬ (1 / 2 ≤ p.re)),
          (nZeroPointMultiplicity p : ℝ)
      = ∑ p ∈ band.filter (fun p => ¬ (0 < p.im)), (nZeroPointMultiplicity p : ℝ) :=
    Finset.sum_filter_add_sum_filter_not (band.filter (fun p => ¬ (0 < p.im)))
      (fun p => 1 / 2 ≤ p.re) (fun p => (nZeroPointMultiplicity p : ℝ))
  have hSplit3 :
      ∑ p ∈ band.filter (fun p => 0 < p.im), (nZeroPointMultiplicity p : ℝ) +
        ∑ p ∈ band.filter (fun p => ¬ (0 < p.im)), (nZeroPointMultiplicity p : ℝ)
      = ∑ p ∈ band, (nZeroPointMultiplicity p : ℝ) :=
    Finset.sum_filter_add_sum_filter_not band (fun p => 0 < p.im)
      (fun p => (nZeroPointMultiplicity p : ℝ))
  have hTotal : ∑ p ∈ band, (nZeroPointMultiplicity p : ℝ) =
      ∑ p ∈ (band.filter (fun p => 0 < p.im)).filter (fun p => 1 / 2 ≤ p.re),
          (nZeroPointMultiplicity p : ℝ) +
        ∑ p ∈ (band.filter (fun p => 0 < p.im)).filter (fun p => ¬ (1 / 2 ≤ p.re)),
          (nZeroPointMultiplicity p : ℝ) +
        ∑ p ∈ (band.filter (fun p => ¬ (0 < p.im))).filter (fun p => 1 / 2 ≤ p.re),
          (nZeroPointMultiplicity p : ℝ) +
        ∑ p ∈ (band.filter (fun p => ¬ (0 < p.im))).filter (fun p => ¬ (1 / 2 ≤ p.re)),
          (nZeroPointMultiplicity p : ℝ) := by
    rw [← hSplit3, ← hSplit1, ← hSplit2]; ring
  rw [hTotal]
  linarith [hQ1, hQ2, hQ3, hQ4]

/-! ## Step E — the termwise estimate -/

/-- Termwise bound on a labelled zero contribution over the unit band. -/
theorem thm_zeroContribution_norm_le {x R : ℝ} (hx : 1 < x) (hR : 0 < R)
    {p : ℂ} (hp : p ∈ finsetUnitZeroBand R) :
    ‖cZeroContribution x p‖ ≤ (nZeroPointMultiplicity p : ℝ) * (x / R) := by
  obtain ⟨hGenuine, hGt, _⟩ := thm_mem_finsetUnitZeroBand.mp hp
  obtain ⟨_, _, hReLt1⟩ := hGenuine
  have hxpos : 0 < x := lt_trans one_pos hx
  have hpNeZero : p ≠ 0 := by
    intro hEq
    rw [hEq] at hGt
    simp only [Complex.zero_im, abs_zero] at hGt
    linarith
  have hpNormPos : 0 < ‖p‖ := norm_pos_iff.mpr hpNeZero
  have hRleNorm : R ≤ ‖p‖ := le_trans (le_of_lt hGt) (Complex.abs_im_le_norm p)
  unfold cZeroContribution
  rw [norm_mul, norm_div, Complex.norm_natCast,
    Complex.norm_cpow_eq_rpow_re_of_pos hxpos]
  have hxRe_le : x ^ p.re ≤ x ^ (1:ℝ) := by
    apply Real.rpow_le_rpow_of_exponent_le hx.le
    linarith
  rw [Real.rpow_one] at hxRe_le
  have hxpow_pos : 0 < x ^ p.re := Real.rpow_pos_of_pos hxpos _
  have hdiv : x ^ p.re / ‖p‖ ≤ x / R := by
    rw [div_le_div_iff₀ hpNormPos hR]
    calc x ^ p.re * R ≤ x * R := mul_le_mul_of_nonneg_right hxRe_le hR.le
      _ ≤ x * ‖p‖ := mul_le_mul_of_nonneg_left hRleNorm hxpos.le
  exact mul_le_mul_of_nonneg_left hdiv (Nat.cast_nonneg _)

/-! ## Step F — assembly: the unit-band zero contribution vanishes -/

/-- **The unit-band zero contribution vanishes.** The discrepancy between the
symmetric truncated zero sum at the safe contour height and at the raw
truncation level `R` tends to `0` as `R -> infinity`. -/
theorem thm_unitBandZeroContribution_vanishes (x : ℝ) (hx : 1 < x) :
    Filter.Tendsto
      (fun R : ℝ =>
        (cSymmetricZeroSum x (rSafeContourHeight R)).re -
          (cSymmetricZeroSum x R).re)
      Filter.atTop (nhds 0) := by
  obtain ⟨K, hKpos, hBandBound⟩ := thm_bandMultiplicity_le_log
  have hxpos : 0 < x := lt_trans one_pos hx
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hbound : ∀ᶠ R : ℝ in Filter.atTop,
      ‖(cSymmetricZeroSum x (rSafeContourHeight R)).re - (cSymmetricZeroSum x R).re‖
        ≤ (4 * K * x) * (Real.log R / R) := by
    filter_upwards [Filter.eventually_ge_atTop (4:ℝ)] with R hR4
    have hR0 : (0:ℝ) < R := by linarith
    have hReq : (cSymmetricZeroSum x (rSafeContourHeight R)).re - (cSymmetricZeroSum x R).re
        = (cSymmetricZeroSum x (rSafeContourHeight R) - cSymmetricZeroSum x R).re := by
      rw [Complex.sub_re]
    have hnormbound :
        ‖cSymmetricZeroSum x (rSafeContourHeight R) - cSymmetricZeroSum x R‖
          ≤ 4 * K * x * (Real.log R / R) := by
      rw [thm_symmetricZeroSum_sub_eq_bandSum]
      calc ‖∑ p ∈ finsetUnitZeroBand R, cZeroContribution x p‖
          ≤ ∑ p ∈ finsetUnitZeroBand R, ‖cZeroContribution x p‖ := norm_sum_le _ _
        _ ≤ ∑ p ∈ finsetUnitZeroBand R, (nZeroPointMultiplicity p : ℝ) * (x / R) := by
              apply Finset.sum_le_sum
              intro p hp
              exact thm_zeroContribution_norm_le hx hR0 hp
        _ = (∑ p ∈ finsetUnitZeroBand R, (nZeroPointMultiplicity p : ℝ)) * (x / R) := by
              rw [Finset.sum_mul]
        _ ≤ (4 * K * Real.log R) * (x / R) := by
              apply mul_le_mul_of_nonneg_right (hBandBound R hR4)
              positivity
        _ = 4 * K * x * (Real.log R / R) := by ring
    rw [hReq]
    calc ‖(cSymmetricZeroSum x (rSafeContourHeight R) - cSymmetricZeroSum x R).re‖
        ≤ ‖cSymmetricZeroSum x (rSafeContourHeight R) - cSymmetricZeroSum x R‖ := by
          rw [Real.norm_eq_abs]
          exact Complex.abs_re_le_norm _
      _ ≤ 4 * K * x * (Real.log R / R) := hnormbound
  have hloglim : Filter.Tendsto (fun R : ℝ => Real.log R / R) Filter.atTop (nhds 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero
  have hlim : Filter.Tendsto (fun R : ℝ => (4 * K * x) * (Real.log R / R))
      Filter.atTop (nhds 0) := by
    have := hloglim.const_mul (4 * K * x)
    simpa using this
  exact squeeze_zero' (Filter.Eventually.of_forall (fun _ => norm_nonneg _)) hbound hlim

end

end RHV2Fresh
