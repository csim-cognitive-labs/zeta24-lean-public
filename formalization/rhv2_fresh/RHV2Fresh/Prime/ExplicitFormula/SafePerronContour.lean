/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

import RHV2Fresh.Prime.ExplicitFormula.ContourHeight
import RHV2Fresh.Prime.ExplicitFormula.PerronPrincipalParts
import RHV2Fresh.Prime.ExplicitFormula.FreshRectangleResidue
import RHV2Fresh.Zeta.CriticalStrip

/-!
# RHV2 Fresh — the doubly-safe Perron rectangle and pole completeness

Authority: `docs/RHV2_STRATEGIE_MATHEMATIQUE.md` §70.

The Perron rectangle previously used the *same* parameter `R` both for the
left abscissa (`Re = -R`) and for the half-height (`Im = ±R`).  The finite
trivial-zero pole finset, however, only keeps indices `n` with
`2*(n+1) < R`.  At `R = 2*(n+1)` exactly, the trivial zero `-2*(n+1)` sits on
the closed left side of the rectangle while being *absent* from the interior
pole finset: a geometric defect.

This module removes the defect by using the *safe* contour data already
built in `ContourHeight.lean`:

* `rSafeContourHeight R` for the half-height (never a zero ordinate);
* `rSafeLeftAbscissa R` for the left abscissa magnitude (an odd natural
  number plus the safe-height floor, hence never a trivial-zero abscissa
  magnitude, and always strictly larger than the safe height itself).

The main result, `thm_safePerronPoles_complete`, proves **pole
completeness**: every singularity of the unsmoothed Perron integrand lying
inside the doubly-safe rectangle belongs to the explicit finite pole finset
`finsetSafePerronPoles R`.  Holomorphy off that finset
(`thm_safePerronIntegrand_holomorphicOff`) and interiority of every pole
(`thm_safePerronPole_interior`) are then immediate corollaries, ready to feed
the rectangle residue theorem of `FreshRectangleResidue.lean`.

No `sorry`, no `admit`, no new `axiom`.
-/

namespace RHV2Fresh

open Complex Filter Set Topology Asymptotics

/-! ## Part 1 — the doubly-safe rectangle -/

/-- Lower-left corner of the doubly-safe Perron rectangle at truncation
level `R`. -/
noncomputable def cSafePerronLowerCorner (R : ℝ) : ℂ :=
  (-(rSafeLeftAbscissa R) : ℝ) + (-(rSafeContourHeight R) : ℝ) * Complex.I

/-- Upper-right corner of the doubly-safe Perron rectangle at truncation
level `R`. -/
noncomputable def cSafePerronUpperCorner (R : ℝ) : ℂ :=
  (2 : ℂ) + (rSafeContourHeight R : ℝ) * Complex.I

theorem thm_safePerronLowerCorner_re (R : ℝ) :
    (cSafePerronLowerCorner R).re = -(rSafeLeftAbscissa R) := by
  simp [cSafePerronLowerCorner]

theorem thm_safePerronLowerCorner_im (R : ℝ) :
    (cSafePerronLowerCorner R).im = -(rSafeContourHeight R) := by
  simp [cSafePerronLowerCorner]

theorem thm_safePerronUpperCorner_re (R : ℝ) :
    (cSafePerronUpperCorner R).re = 2 := by
  simp [cSafePerronUpperCorner]

theorem thm_safePerronUpperCorner_im (R : ℝ) :
    (cSafePerronUpperCorner R).im = rSafeContourHeight R := by
  simp [cSafePerronUpperCorner]

theorem thm_safePerronRectangle_re_le {R : ℝ} (hR : 2 < R) :
    (cSafePerronLowerCorner R).re ≤ (cSafePerronUpperCorner R).re := by
  rw [thm_safePerronLowerCorner_re, thm_safePerronUpperCorner_re]
  have h1 : R < rSafeContourHeight R := thm_safeContourHeight_gt R
  have h2 : rSafeContourHeight R < rSafeLeftAbscissa R :=
    thm_safeLeftAbscissa_gt_safeContourHeight R
  linarith

theorem thm_safePerronRectangle_im_le {R : ℝ} (hR : 2 < R) :
    (cSafePerronLowerCorner R).im ≤ (cSafePerronUpperCorner R).im := by
  rw [thm_safePerronLowerCorner_im, thm_safePerronUpperCorner_im]
  have h1 : R < rSafeContourHeight R := thm_safeContourHeight_gt R
  linarith

/-! ## Part 2 — the safe pole finset -/

/-- Indices of trivial zeros strictly inside the safe rectangle, at
truncation level `R`.  The strict `<` is mandatory: a pole on the border is
forbidden. -/
noncomputable def finsetSafeTrivialIndices (R : ℝ) : Finset ℕ :=
  (Finset.range (Nat.floor (rSafeLeftAbscissa R) + 1)).filter
    (fun n : ℕ => 2 * ((n : ℝ) + 1) < rSafeLeftAbscissa R)

/-- The `n`-th trivial zero of `riemannZeta`, as a complex point. -/
def cTrivialZeroPoint (n : ℕ) : ℂ := ((-(2 * ((n : ℝ) + 1)) : ℝ) : ℂ)

theorem thm_cTrivialZeroPoint_re (n : ℕ) :
    (cTrivialZeroPoint n).re = -(2 * ((n : ℝ) + 1)) := by
  simp [cTrivialZeroPoint]

theorem thm_cTrivialZeroPoint_im (n : ℕ) :
    (cTrivialZeroPoint n).im = 0 := by
  simp [cTrivialZeroPoint]

/-- Bridge to the CriticalStrip form `-2 * (n + 1)`. -/
theorem thm_cTrivialZeroPoint_eq (n : ℕ) :
    cTrivialZeroPoint n = (-2 * ((n : ℂ) + 1)) := by
  simp only [cTrivialZeroPoint]
  push_cast
  ring

-- The trivial poles strictly inside the safe rectangle.
open Classical in
noncomputable def finsetSafeTrivialPoles (R : ℝ) : Finset ℂ :=
  (finsetSafeTrivialIndices R).image cTrivialZeroPoint

/-- The genuine non-trivial zeros in the safe symmetric height window. -/
noncomputable def finsetSafeNontrivialPoles (R : ℝ) : Finset ℂ :=
  finsetSymmetricZeroWindow (rSafeContourHeight R)

-- The complete finite pole finset of the unsmoothed Perron integrand
-- inside the doubly-safe rectangle at truncation level `R`.
open Classical in
noncomputable def finsetSafePerronPoles (R : ℝ) : Finset ℂ :=
  ({(1 : ℂ), (0 : ℂ)} ∪ finsetSafeNontrivialPoles R) ∪ finsetSafeTrivialPoles R

theorem thm_mem_finsetSafePerronPoles {R : ℝ} {p : ℂ} :
    p ∈ finsetSafePerronPoles R ↔
      (p = 1 ∨ p = 0 ∨ (PIsNonTrivialZetaZero p ∧ |p.im| ≤ rSafeContourHeight R)
        ∨ ∃ n : ℕ, 2 * ((n : ℝ) + 1) < rSafeLeftAbscissa R ∧ p = cTrivialZeroPoint n) := by
  simp only [finsetSafePerronPoles, Finset.mem_union, Finset.mem_insert,
    Finset.mem_singleton, finsetSafeNontrivialPoles, thm_mem_finsetSymmetricZeroWindow,
    finsetSafeTrivialPoles, Finset.mem_image, finsetSafeTrivialIndices, Finset.mem_filter,
    Finset.mem_range]
  constructor
  · rintro (((h | h) | h) | ⟨n, ⟨_, hn⟩, heq⟩)
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr ⟨n, hn, heq.symm⟩))
  · rintro (h | h | h | ⟨n, hn, heq⟩)
    · exact Or.inl (Or.inl (Or.inl h))
    · exact Or.inl (Or.inl (Or.inr h))
    · exact Or.inl (Or.inr h)
    · refine Or.inr ⟨n, ⟨?_, hn⟩, heq.symm⟩
      have hcast : (n : ℝ) < rSafeLeftAbscissa R := by linarith
      have hfloor : n ≤ Nat.floor (rSafeLeftAbscissa R) := Nat.le_floor hcast.le
      omega

/-! ## Part 3 — pole completeness -/

theorem thm_safePerronPoles_complete
    {R : ℝ} (hR : 2 < R) {s : ℂ}
    (hMem : s ∈ Rectangle (cSafePerronLowerCorner R) (cSafePerronUpperCorner R))
    (hNot : s ∉ finsetSafePerronPoles R) :
    riemannZeta s ≠ 0 ∧ s ≠ 1 ∧ s ≠ 0 := by
  rw [Rectangle, mem_reProdIm] at hMem
  rw [Set.uIcc_of_le (thm_safePerronRectangle_re_le hR)] at hMem
  rw [Set.uIcc_of_le (thm_safePerronRectangle_im_le hR)] at hMem
  obtain ⟨hReMem, hImMem⟩ := hMem
  rw [thm_safePerronLowerCorner_re, thm_safePerronUpperCorner_re, Set.mem_Icc] at hReMem
  rw [thm_safePerronLowerCorner_im, thm_safePerronUpperCorner_im, Set.mem_Icc] at hImMem
  obtain ⟨hReLo, hReHi⟩ := hReMem
  obtain ⟨hImLo, hImHi⟩ := hImMem
  have hImAbs : |s.im| ≤ rSafeContourHeight R := abs_le.mpr ⟨hImLo, hImHi⟩
  have hNe1 : s ≠ 1 := by
    intro hEq
    exact hNot (thm_mem_finsetSafePerronPoles.mpr (Or.inl hEq))
  have hNe0 : s ≠ 0 := by
    intro hEq
    exact hNot (thm_mem_finsetSafePerronPoles.mpr (Or.inr (Or.inl hEq)))
  refine ⟨?_, hNe1, hNe0⟩
  intro hz
  rcases le_or_gt s.re 0 with hle | hgt
  · obtain ⟨n, hn⟩ := thm_exists_trivial_index_of_zeta_eq_zero_of_re_nonpos hz hle
    have hEqPoint : s = cTrivialZeroPoint n := hn.trans (thm_cTrivialZeroPoint_eq n).symm
    have hReEq : s.re = -(2 * ((n : ℝ) + 1)) := by
      rw [hEqPoint, thm_cTrivialZeroPoint_re]
    have hLe : 2 * ((n : ℝ) + 1) ≤ rSafeLeftAbscissa R := by
      rw [hReEq] at hReLo; linarith
    have hNe : 2 * ((n : ℝ) + 1) ≠ rSafeLeftAbscissa R :=
      fun h => thm_safeLeftAbscissa_ne_trivialZeroAbscissa R n h.symm
    have hLt : 2 * ((n : ℝ) + 1) < rSafeLeftAbscissa R := lt_of_le_of_ne hLe hNe
    exact hNot (thm_mem_finsetSafePerronPoles.mpr
      (Or.inr (Or.inr (Or.inr ⟨n, hLt, hEqPoint⟩))))
  · have hRe1 : s.re < 1 := thm_re_lt_one_of_zeta_eq_zero hz
    have hGenuine : PIsNonTrivialZetaZero s := ⟨hz, hgt, hRe1⟩
    exact hNot (thm_mem_finsetSafePerronPoles.mpr
      (Or.inr (Or.inr (Or.inl ⟨hGenuine, hImAbs⟩))))

/-! ## Part 4 — holomorphy off the pole finset -/

theorem thm_safePerronIntegrand_analyticAt
    {R : ℝ} (hR : 2 < R) {x : ℝ} (hx : 0 < x) {s : ℂ}
    (hMem : s ∈ Rectangle (cSafePerronLowerCorner R) (cSafePerronUpperCorner R))
    (hNot : s ∉ finsetSafePerronPoles R) :
    AnalyticAt ℂ (cUnsmoothedZetaPerronIntegrand x) s := by
  obtain ⟨hZeta0, hOne, hZero⟩ := thm_safePerronPoles_complete hR hMem hNot
  have hZeta : AnalyticAt ℂ riemannZeta s :=
    thm_riemannZeta_analyticAwayFromPole s (by simpa using hOne)
  have hNegLog : AnalyticAt ℂ (fun t : ℂ => -logDeriv riemannZeta t) s := by
    simp only [logDeriv_apply]
    exact ((hZeta.deriv).div hZeta hZeta0).neg
  have hKernel : AnalyticAt ℂ (cUnsmoothedPerronKernel x) s :=
    thm_M9a_unsmoothedPerronKernel_analyticAt_point hx hZero
  exact hNegLog.mul hKernel

theorem thm_safePerronIntegrand_holomorphicOff
    {R : ℝ} (hR : 2 < R) {x : ℝ} (hx : 0 < x) :
    PFreshHolomorphicOn (cUnsmoothedZetaPerronIntegrand x)
      (Rectangle (cSafePerronLowerCorner R) (cSafePerronUpperCorner R)
        \ (finsetSafePerronPoles R : Set ℂ)) := by
  intro s hs
  exact ((thm_safePerronIntegrand_analyticAt hR hx hs.1
    (by simpa using hs.2)).differentiableAt).differentiableWithinAt

/-! ## Part 5 — interiority of every safe pole -/

theorem thm_safePerronPole_interior
    {R : ℝ} (hR : 2 < R) {p : ℂ} (hp : p ∈ finsetSafePerronPoles R) :
    Rectangle (cSafePerronLowerCorner R) (cSafePerronUpperCorner R) ∈ 𝓝 p := by
  have hH : 0 < rSafeContourHeight R := by
    have := thm_safeContourHeight_gt R; linarith
  have hL : 2 < rSafeLeftAbscissa R := by
    have h1 := thm_safeContourHeight_gt R
    have h2 := thm_safeLeftAbscissa_gt_safeContourHeight R
    linarith
  rw [thm_mem_finsetSafePerronPoles] at hp
  rw [rectangle_mem_nhds_iff, mem_reProdIm,
    Set.uIoo_of_le (thm_safePerronRectangle_re_le hR),
    Set.uIoo_of_le (thm_safePerronRectangle_im_le hR), Set.mem_Ioo, Set.mem_Ioo,
    thm_safePerronLowerCorner_re, thm_safePerronUpperCorner_re,
    thm_safePerronLowerCorner_im, thm_safePerronUpperCorner_im]
  rcases hp with rfl | rfl | ⟨hGenuine, hBand⟩ | ⟨n, hn, rfl⟩
  · simp only [Complex.one_re, Complex.one_im]
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  · simp only [Complex.zero_re, Complex.zero_im]
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  · have hReLt1 : p.re < 1 := hGenuine.2.2
    have hRePos : 0 < p.re := hGenuine.2.1
    have hBandLt : |p.im| < rSafeContourHeight R :=
      (thm_safeContourHeight_band_eq R hGenuine).mp hBand
    have hAbs := abs_lt.mp hBandLt
    exact ⟨⟨by linarith, by linarith⟩, ⟨hAbs.1, hAbs.2⟩⟩
  · have hre : (cTrivialZeroPoint n).re = -(2 * ((n : ℝ) + 1)) := thm_cTrivialZeroPoint_re n
    have him : (cTrivialZeroPoint n).im = 0 := thm_cTrivialZeroPoint_im n
    have hnpos : (0 : ℝ) < 2 * ((n : ℝ) + 1) := by positivity
    rw [hre, him]
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

#check thm_safePerronPoles_complete
#check thm_safePerronIntegrand_holomorphicOff
#check thm_safePerronPole_interior

end RHV2Fresh
