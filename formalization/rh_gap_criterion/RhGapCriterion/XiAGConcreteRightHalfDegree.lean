/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

/-
Copyright (c) 2026 csim-cognitive-labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: csim-cognitive-labs, OpenAI
-/
import RhGapCriterion.Round26CNRightHalfRectangleIdentity
import RhGapCriterion.XiAGBudgetAndDensityBridge
import RhGapCriterion.XiAGPrimeDensityDecay

/-!
# Concrete right-half degree for the Xi/E44 terminal socket

This file corrects the previous abstract `boundaryDegree` interface by reusing the concrete,
already-certified zeta object `rightHalfMultiplicityNat` from Round26CM.

No new zero counter is introduced.

The key facts already available in the repository are:

* `rightHalfMultiplicityNat T` is a natural-valued multiplicity count of zeta zeros with
  `1/2 < re < 1` and `0 < im < T`;
* its real cast equals `riemannZeta.N' (1/2) T`;
* it is monotone in `T`;
* it vanishes iff every positive-height nontrivial zero below `T` is critical;
* the corresponding rectangle integral of `-zeta'/zeta` equals the negative of that count.

Consequently the TDD socket must bound THIS RAW INTEGER COUNTER.  A decaying coordinate Jacobian,
a normalized Riemann--von Mangoldt remainder, or a prime-density factor does not by itself shrink
topological degree.
-/

noncomputable section

namespace RhGap

/-- The concrete integer boundary degree/count.  This is only an alias of the existing object. -/
abbrev concreteRightHalfDegree (T : ℝ) : ℕ := rightHalfMultiplicityNat T

/-- The concrete degree is exactly the existing analytic right-half counter. -/
theorem concreteRightHalfDegree_cast_eq_nprime (T : ℝ) :
    (concreteRightHalfDegree T : ℝ) = riemannZeta.N' (1 / 2) T := by
  exact rightHalfMultiplicityNat_cast_eq_nprime_half T

/-- The concrete degree is monotone with the height cutoff. -/
theorem concreteRightHalfDegree_mono {T U : ℝ} (hTU : T ≤ U) :
    concreteRightHalfDegree T ≤ concreteRightHalfDegree U := by
  exact rightHalfMultiplicityNat_mono hTU

/-- The concrete degree is exactly the real argument-principle count on every padded rectangle. -/
theorem concreteRightHalfDegree_eq_neg_rectangle_re {T : ℝ}
    (R : RightHalfPaddedRectangle T) :
    (concreteRightHalfDegree T : ℝ) =
      -((RectangleIntegral' negLogDerivRiemannZeta R.lowerLeft R.upperRight).re) := by
  calc
    (concreteRightHalfDegree T : ℝ) = riemannZeta.N' (1 / 2) T :=
      concreteRightHalfDegree_cast_eq_nprime T
    _ = -((RectangleIntegral' negLogDerivRiemannZeta R.lowerLeft R.upperRight).re) := by
      rw [rightHalf_rectangle_argument_principle_identity R]
      simp

/-- Zero concrete degree is exactly the bounded positive-height critical-line statement. -/
theorem concreteRightHalfDegree_eq_zero_iff_bounded_critical_line (T : ℝ) :
    concreteRightHalfDegree T = 0 ↔
      ∀ ρ : ℂ, IsNontrivialZetaZero ρ →
        0 < ρ.im → ρ.im < T → ρ.re = 1 / 2 := by
  constructor
  · intro hzero
    have hcast : (concreteRightHalfDegree T : ℝ) = 0 := by simp [hzero]
    have hnprime : riemannZeta.N' (1 / 2) T = 0 := by
      rw [← concreteRightHalfDegree_cast_eq_nprime T]
      exact hcast
    exact (nprime_half_eq_zero_iff_bounded_critical_line T).mp hnprime
  · intro hcrit
    have hnprime : riemannZeta.N' (1 / 2) T = 0 :=
      (nprime_half_eq_zero_iff_bounded_critical_line T).mpr hcrit
    have hcast : (concreteRightHalfDegree T : ℝ) = 0 := by
      rw [concreteRightHalfDegree_cast_eq_nprime T, hnprime]
    exact_mod_cast hcast

/-- If the concrete degree vanishes eventually, monotonicity forces it to have been zero at every
finite height already.  No separate finite-prefix certification is needed. -/
theorem concreteRightHalfDegree_all_zero_of_eventually_zero
    (hTail : ∃ X : ℝ, ∀ T : ℝ, X ≤ T → concreteRightHalfDegree T = 0) :
    ∀ T : ℝ, concreteRightHalfDegree T = 0 := by
  rcases hTail with ⟨X, hX⟩
  intro T
  let U : ℝ := max X T
  have hTU : T ≤ U := le_max_right X T
  have hXU : X ≤ U := le_max_left X T
  have hmono : concreteRightHalfDegree T ≤ concreteRightHalfDegree U :=
    concreteRightHalfDegree_mono hTU
  have hUzero : concreteRightHalfDegree U = 0 := hX U hXU
  omega

/-- Concrete instantiation of the quantized-decay interface.  The only nontrivial premise is the
raw bound `degree <= C * remainder`; the remainder must itself tend to zero. -/
theorem concreteRightHalfDegree_all_zero_of_decay_bound
    (remainder : ℝ → ℝ) (C : ℝ)
    (hC : 0 < C)
    (hdecay : DecaysToZeroAtInfinity remainder)
    (hbound : ∀ T : ℝ,
      (concreteRightHalfDegree T : ℝ) ≤ C * remainder T) :
    ∀ T : ℝ, concreteRightHalfDegree T = 0 := by
  have hEventually :
      ∃ X : ℝ, ∀ T : ℝ, X ≤ T → concreteRightHalfDegree T = 0 :=
    eventually_zero_of_degree_density_control
      concreteRightHalfDegree remainder C hC hdecay hbound
  exact concreteRightHalfDegree_all_zero_of_eventually_zero hEventually

/-- Exact positive-height closure socket.  Once a raw decaying bound for the concrete right-half
count is proved, every genuine positive-height nontrivial zero is forced onto the critical line. -/
theorem positive_height_nontrivial_critical_of_concrete_decay_bound
    (remainder : ℝ → ℝ) (C : ℝ)
    (hC : 0 < C)
    (hdecay : DecaysToZeroAtInfinity remainder)
    (hbound : ∀ T : ℝ,
      (concreteRightHalfDegree T : ℝ) ≤ C * remainder T) :
    ∀ ρ : ℂ, IsNontrivialZetaZero ρ → 0 < ρ.im → ρ.re = 1 / 2 := by
  have hall := concreteRightHalfDegree_all_zero_of_decay_bound remainder C hC hdecay hbound
  intro ρ hρ hIm
  let T : ℝ := ρ.im + 1
  have hTzero : concreteRightHalfDegree T = 0 := hall T
  have hbounded :=
    (concreteRightHalfDegree_eq_zero_iff_bounded_critical_line T).mp hTzero
  exact hbounded ρ hρ hIm (by dsimp [T]; linarith)

/-- Prime density can instantiate the decay half, but this theorem deliberately exposes the
remaining raw-count bridge.  It does NOT assert that prime density controls the right-half count. -/
theorem positive_height_nontrivial_critical_of_primeDensity_raw_bound
    (C : ℝ) (hC : 0 < C)
    (hbound : ∀ T : ℝ,
      (concreteRightHalfDegree T : ℝ) ≤ C * primeDensity T) :
    ∀ ρ : ℂ, IsNontrivialZetaZero ρ → 0 < ρ.im → ρ.re = 1 / 2 := by
  exact positive_height_nontrivial_critical_of_concrete_decay_bound
    primeDensity C hC primeDensity_decaysToZeroAtInfinity hbound

#print axioms RhGap.concreteRightHalfDegree_cast_eq_nprime
#print axioms RhGap.concreteRightHalfDegree_eq_neg_rectangle_re
#print axioms RhGap.concreteRightHalfDegree_eq_zero_iff_bounded_critical_line
#print axioms RhGap.concreteRightHalfDegree_all_zero_of_decay_bound
#print axioms RhGap.positive_height_nontrivial_critical_of_concrete_decay_bound
#print axioms RhGap.positive_height_nontrivial_critical_of_primeDensity_raw_bound

end RhGap
