/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

import RHV2Fresh.Zeta.CriticalStrip
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.NumberTheory.ZetaValues
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# RHV2 Fresh — basic ingredients for the local zero-density bound

This module supplies two independent, Mathlib-only ingredients toward the
unconditional local zero-density bound `N(T+1) - N(T) = O(log T)` for
`riemannZeta`, obtained by Jensen's inequality on a disc centred at
`2 + (T + 1/2) I`:

* `thm_zeta_norm_ge_third_on_re_two` : a uniform lower bound `1/3 ≤ ‖ζ(2+ti)‖`
  on the abscissa `Re = 2`, needed to control the Jensen-inequality constant
  term at the centre of the disc.

* the mirror symmetry `ρ ↦ 1 - conj ρ` and the conjugation symmetry
  `ρ ↦ conj ρ` on non-trivial zeta zeros, together with their exact
  coordinate actions and involutivity, needed to fold the four quadrants of
  the zero-counting problem (`Re ≷ 1/2`, `Im ≷ 0`) onto a single one.

No critical-line hypothesis is used anywhere in this file.
-/

namespace RHV2Fresh

open Complex Filter Set Topology Real
open scoped ComplexConjugate

noncomputable section

/-! ## Part A — lower bound on the abscissa `Re = 2` -/

/-- On the vertical line `Re s = 2`, the Riemann zeta function is bounded away
from zero: `‖ζ(2+ti)‖ ≥ 1/3` for every real `t`. This is the exact `1/3`
constant obtained from the Dirichlet series `ζ(s) = 1 + ∑_{n≥2} n^{-s}` and
the exact value `ζ(2) = π²/6`. -/
theorem thm_zeta_norm_ge_third_on_re_two (t : ℝ) :
    (1 : ℝ) / 3 ≤ ‖riemannZeta (2 + (t : ℂ) * Complex.I)‖ := by
  set s : ℂ := 2 + (t : ℂ) * Complex.I with hs_def
  have hre : s.re = 2 := by simp [hs_def]
  have hs1 : (1 : ℝ) < s.re := by rw [hre]; norm_num
  have hsne : s ≠ 0 := Complex.ne_zero_of_one_lt_re hs1
  -- Dirichlet series for `ζ` on `Re s > 1`.
  have hfsum : Summable (fun n : ℕ => 1 / (n : ℂ) ^ s) :=
    Complex.summable_one_div_nat_cpow.mpr hs1
  have hzeta : riemannZeta s = ∑' n : ℕ, 1 / (n : ℂ) ^ s :=
    zeta_eq_tsum_one_div_nat_cpow hs1
  -- Peel off the `n = 0` term (which is `0`).
  have hsplit0 := hfsum.tsum_eq_zero_add
  have hzero : (1 : ℂ) / ((0 : ℕ) : ℂ) ^ s = 0 := by
    simp [Complex.zero_cpow hsne]
  rw [hzero, zero_add] at hsplit0
  -- Peel off the `n = 1` term (which is `1`).
  have hgsum : Summable (fun n : ℕ => 1 / ((n + 1 : ℕ) : ℂ) ^ s) :=
    hfsum.comp_injective (add_left_injective 1)
  have hsplit1 := hgsum.tsum_eq_zero_add
  have hone : (1 : ℂ) / ((0 + 1 : ℕ) : ℂ) ^ s = 1 := by norm_num
  rw [hone] at hsplit1
  have hfinal : riemannZeta s = 1 + ∑' n : ℕ, 1 / ((n + 1 + 1 : ℕ) : ℂ) ^ s := by
    rw [hzeta, hsplit0, hsplit1]
  have htailsum : Summable (fun n : ℕ => 1 / ((n + 1 + 1 : ℕ) : ℂ) ^ s) :=
    hgsum.comp_injective (add_left_injective 1)
  -- The exact real tail value, from the exact Basel identity `ζ(2) = π²/6`.
  have hrfsum : Summable (fun n : ℕ => 1 / (n : ℝ) ^ 2) := hasSum_zeta_two.summable
  have hrtsum : ∑' n : ℕ, 1 / (n : ℝ) ^ 2 = π ^ 2 / 6 := hasSum_zeta_two.tsum_eq
  have hrsplit0 := hrfsum.tsum_eq_zero_add
  have hrzero : (1 : ℝ) / ((0 : ℕ) : ℝ) ^ 2 = 0 := by norm_num
  rw [hrzero, zero_add] at hrsplit0
  have hrgsum : Summable (fun n : ℕ => 1 / ((n + 1 : ℕ) : ℝ) ^ 2) :=
    hrfsum.comp_injective (add_left_injective 1)
  have hrsplit1 := hrgsum.tsum_eq_zero_add
  have hrone : (1 : ℝ) / ((0 + 1 : ℕ) : ℝ) ^ 2 = 1 := by norm_num
  rw [hrone] at hrsplit1
  have hrtail : ∑' n : ℕ, 1 / ((n + 1 + 1 : ℕ) : ℝ) ^ 2 = π ^ 2 / 6 - 1 := by
    rw [← hrtsum, hrsplit0, hrsplit1]; ring
  -- Compare the complex tail termwise with the real tail.
  have hnormterm : ∀ n : ℕ,
      ‖(1 : ℂ) / ((n + 1 + 1 : ℕ) : ℂ) ^ s‖ = 1 / ((n + 1 + 1 : ℕ) : ℝ) ^ 2 := by
    intro n
    rw [norm_div, norm_one, Complex.norm_natCast_cpow_of_pos (by positivity), hre]
    norm_cast
  have hnormtail :
      ∑' n : ℕ, ‖(1 : ℂ) / ((n + 1 + 1 : ℕ) : ℂ) ^ s‖ = π ^ 2 / 6 - 1 := by
    rw [tsum_congr hnormterm, hrtail]
  have hbound : ‖riemannZeta s - 1‖ ≤ π ^ 2 / 6 - 1 := by
    have hzetaeq : riemannZeta s - 1 = ∑' n : ℕ, 1 / ((n + 1 + 1 : ℕ) : ℂ) ^ s := by
      rw [hfinal]; ring
    rw [hzetaeq]
    calc ‖∑' n : ℕ, 1 / ((n + 1 + 1 : ℕ) : ℂ) ^ s‖
        ≤ ∑' n : ℕ, ‖(1 : ℂ) / ((n + 1 + 1 : ℕ) : ℂ) ^ s‖ :=
          norm_tsum_le_tsum_norm htailsum.norm
      _ = π ^ 2 / 6 - 1 := hnormtail
  have hpi : π < 3.15 := Real.pi_lt_d2
  have hpi2 : π ^ 2 < 3.15 ^ 2 := by nlinarith [Real.pi_pos]
  have hB : π ^ 2 / 6 - 1 < 2 / 3 := by nlinarith
  have hrevtri := norm_sub_norm_le (1 : ℂ) (riemannZeta s)
  rw [norm_one] at hrevtri
  have hrev : ‖(1 : ℂ) - riemannZeta s‖ = ‖riemannZeta s - 1‖ := norm_sub_rev 1 (riemannZeta s)
  rw [hrev] at hrevtri
  linarith

/-! ## Part B — the mirror and conjugation symmetries on the zero set -/

/-- `ρ ↦ 1 - conj ρ` sends non-trivial zeros to non-trivial zeros. This
raw-point restatement of `thm_criticalMirror_preservesNonTrivialZetaZero`
(from `RHV2Fresh.Zeta.ReflectionAnalytic`) is the exact functional-reflection
symmetry that folds `Re < 1/2` onto `Re ≥ 1/2`. -/
theorem thm_mirrorZero_isNonTrivialZetaZero {rho : ℂ} (h : PIsNonTrivialZetaZero rho) :
    PIsNonTrivialZetaZero (1 - (starRingEnd ℂ) rho) := by
  have hpres :=
    thm_criticalMirror_preservesNonTrivialZetaZero (⟨rho, h⟩ : TNonTrivialZetaZero)
  simpa [fnCriticalMirror, cNonTrivialZetaZero] using hpres

/-- The mirror preserves the imaginary part exactly. -/
theorem thm_mirrorZero_im (rho : ℂ) : (1 - (starRingEnd ℂ) rho).im = rho.im := by
  simpa [fnCriticalMirror] using thm_criticalMirror_imaginaryPart rho

/-- The mirror reflects the real part about `1/2`. -/
theorem thm_mirrorZero_re (rho : ℂ) : (1 - (starRingEnd ℂ) rho).re = 1 - rho.re := by
  simpa [fnCriticalMirror] using thm_criticalMirror_realPart rho

/-- The mirror is an involution. -/
theorem thm_mirrorZero_involutive (rho : ℂ) :
    1 - (starRingEnd ℂ) (1 - (starRingEnd ℂ) rho) = rho := by
  simpa [fnCriticalMirror] using thm_criticalMirror_involutive rho

/-- Complex conjugation sends non-trivial zeros to non-trivial zeros. Unlike
the mirror, conjugation preserves `Re` but flips the sign of `Im`; together
with the mirror it folds all four quadrants `Re ≷ 1/2`, `Im ≷ 0` onto one. -/
theorem thm_conjZero_isNonTrivialZetaZero {rho : ℂ} (h : PIsNonTrivialZetaZero rho) :
    PIsNonTrivialZetaZero ((starRingEnd ℂ) rho) := by
  obtain ⟨hzero, hlo, hhi⟩ := h
  refine ⟨?_, ?_, ?_⟩
  · rw [riemannZeta_conj, hzero, map_zero]
  · simpa [Complex.conj_re] using hlo
  · simpa [Complex.conj_re] using hhi

/-- Conjugation flips the sign of the imaginary part. -/
theorem thm_conjZero_im (rho : ℂ) : ((starRingEnd ℂ) rho).im = -rho.im :=
  Complex.conj_im rho

/-- Conjugation preserves the real part. -/
theorem thm_conjZero_re (rho : ℂ) : ((starRingEnd ℂ) rho).re = rho.re :=
  Complex.conj_re rho

/-- Conjugation is an involution. -/
theorem thm_conjZero_involutive (rho : ℂ) :
    (starRingEnd ℂ) ((starRingEnd ℂ) rho) = rho :=
  Complex.conj_conj rho

end

end RHV2Fresh
