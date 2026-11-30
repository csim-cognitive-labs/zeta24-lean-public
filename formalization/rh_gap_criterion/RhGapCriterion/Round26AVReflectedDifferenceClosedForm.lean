/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

/-
Copyright (c) 2026 csim-cognitive-labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: csim-cognitive-labs
-/
import RhGapCriterion.Round26AUReflectedDefectEventuality

/-!
# Tour 10AV — exact closed form of the reflected difference, and its eventual strictness

Tour 10AU reduced the terminal interface `DefectColumnMeetsChangeFamily` to one analytic
candidate, `ReflectedDifferenceEventuallyStrictOnPrimes`, and left it explicitly undecided.
This file decides it, unconditionally and with no new hypothesis.

The whole content is one exact identity.  Write `ρ = β + iγ` and
`σ = reflectConjZero ρ = 1 - conj ρ`.  The Perron row term is exactly
`reflectedRowCoeff ρ * x ^ ρ`, so

`Dρ(x) = reflectedRowCoeff ρ * x ^ ρ - reflectedRowCoeff σ * x ^ σ`.

The two rows have *the same height*, which in this formalisation is not used through `im` at
all: it appears as the purely algebraic identity `ρ + conj σ = 1`.  Hence

`x ^ ρ * conj (x ^ σ) = x ^ (ρ + conj σ) = x`,

which is precisely the cancellation of the common phase factor `exp (i γ log x)`.  Expanding
`‖u - v‖²` therefore gives, for `x > 0`, the closed form

`‖Dρ(x)‖² = Aρ * x ^ (2 Re ρ) + Bρ * x ^ (2 (1 - Re ρ)) + 2 Cρ * x`

with canonical coefficients built from `ρ` alone and `Aρ > 0`, `Bρ > 0`.

Off the critical line one of the two exponents `2 Re ρ`, `2 (1 - Re ρ)` exceeds `1`, so the
dominant power eventually beats the constant slope of the linear term `2 Cρ x`, whatever the
sign of `Cρ`.  That yields eventual strict monotonicity, hence a *cofinite* tail of row
defects, hence `DefectColumnMeetsChangeFamily`.

**Scope.** This closes the Tour 10AT interface `DefectColumnMeetsChangeFamily` and the Tour
10AU candidate.  It does **not** prove RH: by `reflectedChangeFamilyCompatibility_iff_RH_of_
eventualStrict`, the remaining prime-side compatibility boundary is now provably RH-strength
and is therefore a diagnostic, never a usable premise.
-/

noncomputable section

open Complex Finset

namespace RhGap

/-! ## AV-A — the canonical row amplitude -/

/-- Canonical complex amplitude carried by the row `ρ`.  It is built from `ρ` alone: no free
coefficient is introduced anywhere in this file. -/
noncomputable def reflectedRowCoeff (ρ : {ρ : ℂ // IsNontrivialZetaZero ρ}) : ℂ :=
  -(zetaZeroMultiplicity (ρ : ℂ) : ℂ) / ((ρ : ℂ) * ((ρ : ℂ) + 1))

/-- The already compiled Perron row term is exactly `amplitude * x ^ ρ`. -/
theorem nontrivialZeroResidueTerm_eq_coeff_mul_cpow
    (x : ℝ) (ρ : {ρ : ℂ // IsNontrivialZetaZero ρ}) :
    nontrivialZeroResidueTerm x ρ = reflectedRowCoeff ρ * (x : ℂ) ^ (ρ : ℂ) := by
  unfold nontrivialZeroResidueTerm reflectedRowCoeff
  simp only [Perron.f]
  ring

/-- A nontrivial zero is nonzero: its real part lies in `(0,1)`. -/
theorem nontrivialZero_ne_zero (ρ : {ρ : ℂ // IsNontrivialZetaZero ρ}) : (ρ : ℂ) ≠ 0 := by
  intro h
  have := (isNontrivialZetaZero_re_mem_Ioo ρ.property).1
  rw [h] at this
  simp at this

/-- `ρ + 1` is nonzero: its real part exceeds `1`. -/
theorem nontrivialZero_add_one_ne_zero (ρ : {ρ : ℂ // IsNontrivialZetaZero ρ}) :
    (ρ : ℂ) + 1 ≠ 0 := by
  intro h
  have hre : ((ρ : ℂ) + 1).re = 0 := by rw [h]; simp
  have hlo := (isNontrivialZetaZero_re_mem_Ioo ρ.property).1
  simp only [Complex.add_re, Complex.one_re] at hre
  linarith

/-- The canonical amplitude never vanishes: the multiplicity is positive and both poles of the
Perron kernel are away from the critical strip. -/
theorem reflectedRowCoeff_ne_zero (ρ : {ρ : ℂ // IsNontrivialZetaZero ρ}) :
    reflectedRowCoeff ρ ≠ 0 := by
  unfold reflectedRowCoeff
  have hm : 0 < zetaZeroMultiplicity (ρ : ℂ) := zetaZeroMultiplicity_pos ρ.property.1
  have hmne : ((zetaZeroMultiplicity (ρ : ℂ) : ℕ) : ℂ) ≠ 0 := by
    exact_mod_cast Nat.cast_ne_zero.mpr hm.ne'
  exact div_ne_zero (neg_ne_zero.mpr hmne)
    (mul_ne_zero (nontrivialZero_ne_zero ρ) (nontrivialZero_add_one_ne_zero ρ))

/-! ## AV-B — the exact phase cancellation -/

/-- Conjugation passes through a real-positive base complex power. -/
theorem conj_cpow_ofReal_pos {x : ℝ} (hx : 0 < x) (s : ℂ) :
    (starRingEnd ℂ) ((x : ℂ) ^ s) = (x : ℂ) ^ ((starRingEnd ℂ) s) := by
  have hx0 : (x : ℂ) ≠ 0 := by exact_mod_cast hx.ne'
  rw [Complex.cpow_def_of_ne_zero hx0, Complex.cpow_def_of_ne_zero hx0, ← Complex.exp_conj,
    map_mul, ← Complex.ofReal_log hx.le, Complex.conj_ofReal]

/-- **The common phase factor cancels exactly.**

This is the formal content of "the two reflected rows sit at the same height".  It is used
here in its purely algebraic form `ρ + conj (reflectConjZero ρ) = 1`, which follows from
`reflectConjZero ρ = 1 - conj ρ` with no reference to `im`.  Consequently the modulus-one
factor `exp (i γ log x)` disappears from every squared norm below. -/
theorem cpow_mul_conj_cpow_reflect {x : ℝ} (hx : 0 < x)
    (ρ : {ρ : ℂ // IsNontrivialZetaZero ρ}) :
    (x : ℂ) ^ (ρ : ℂ) *
        (starRingEnd ℂ)
          ((x : ℂ) ^ ((reflectConjZero ρ : {ρ : ℂ // IsNontrivialZetaZero ρ}) : ℂ))
      = (x : ℂ) := by
  have hx0 : (x : ℂ) ≠ 0 := by exact_mod_cast hx.ne'
  have hsum : (ρ : ℂ) + (starRingEnd ℂ)
      ((reflectConjZero ρ : {ρ : ℂ // IsNontrivialZetaZero ρ}) : ℂ) = 1 := by
    rw [reflectConjZero_coe, map_sub, map_one, Complex.conj_conj]
    ring
  rw [conj_cpow_ofReal_pos hx, ← Complex.cpow_add _ _ hx0, hsum, Complex.cpow_one]

/-! ## AV-C — the canonical coefficients and the exact closed form -/

/-- Canonical dominant coefficient `Aρ`, built from `ρ` alone. -/
noncomputable def reflectedCoeffA (ρ : {ρ : ℂ // IsNontrivialZetaZero ρ}) : ℝ :=
  ‖reflectedRowCoeff ρ‖ ^ 2

/-- Canonical reflected coefficient `Bρ`, built from `ρ` alone. -/
noncomputable def reflectedCoeffB (ρ : {ρ : ℂ // IsNontrivialZetaZero ρ}) : ℝ :=
  ‖reflectedRowCoeff (reflectConjZero ρ)‖ ^ 2

/-- Canonical cross coefficient `Cρ`, built from `ρ` alone.  Its sign is unconstrained. -/
noncomputable def reflectedCoeffC (ρ : {ρ : ℂ // IsNontrivialZetaZero ρ}) : ℝ :=
  -(reflectedRowCoeff ρ *
      (starRingEnd ℂ) (reflectedRowCoeff (reflectConjZero ρ))).re

theorem reflectedCoeffA_pos (ρ : {ρ : ℂ // IsNontrivialZetaZero ρ}) : 0 < reflectedCoeffA ρ :=
  pow_pos (norm_pos_iff.mpr (reflectedRowCoeff_ne_zero ρ)) 2

theorem reflectedCoeffB_pos (ρ : {ρ : ℂ // IsNontrivialZetaZero ρ}) : 0 < reflectedCoeffB ρ :=
  pow_pos (norm_pos_iff.mpr (reflectedRowCoeff_ne_zero (reflectConjZero ρ))) 2

/-- The exact squared-norm profile of the reflected difference, as a real function of the
scale. -/
noncomputable def reflectedNormSqProfile
    (ρ : {ρ : ℂ // IsNontrivialZetaZero ρ}) (x : ℝ) : ℝ :=
  reflectedCoeffA ρ * x ^ (2 * (ρ : ℂ).re)
    + reflectedCoeffB ρ * x ^ (2 * (1 - (ρ : ℂ).re))
    + 2 * reflectedCoeffC ρ * x

private theorem rpow_sq {x : ℝ} (hx : 0 < x) (r : ℝ) : (x ^ r) ^ 2 = x ^ (2 * r) := by
  rw [← Real.rpow_natCast (x ^ r) 2, ← Real.rpow_mul hx.le, mul_comm]
  norm_num

/-- **MISSION C — the exact closed form.**

For every `x > 0` and every nontrivial zero `ρ`, the squared norm of the exact reflected row
difference is a sum of two positive-coefficient real powers plus one linear term, with
coefficients canonically determined by `ρ`.  No free coefficient occurs. -/
theorem norm_reflectedResidueDifference_sq
    {x : ℝ} (hx : 0 < x) (ρ : {ρ : ℂ // IsNontrivialZetaZero ρ}) :
    ‖reflectedResidueDifference ρ x‖ ^ 2 = reflectedNormSqProfile ρ x := by
  have hrep : reflectedResidueDifference ρ x
      = reflectedRowCoeff ρ * (x : ℂ) ^ (ρ : ℂ)
        - reflectedRowCoeff (reflectConjZero ρ) *
            (x : ℂ) ^ ((reflectConjZero ρ : {ρ : ℂ // IsNontrivialZetaZero ρ}) : ℂ) := by
    unfold reflectedResidueDifference
    rw [nontrivialZeroResidueTerm_eq_coeff_mul_cpow,
      nontrivialZeroResidueTerm_eq_coeff_mul_cpow]
  -- The two squared amplitudes.
  have hsqA : Complex.normSq (reflectedRowCoeff ρ * (x : ℂ) ^ (ρ : ℂ))
      = reflectedCoeffA ρ * x ^ (2 * (ρ : ℂ).re) := by
    rw [← Complex.sq_norm, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hx, mul_pow,
      rpow_sq hx]
    rfl
  have hsqB : Complex.normSq (reflectedRowCoeff (reflectConjZero ρ) *
        (x : ℂ) ^ ((reflectConjZero ρ : {ρ : ℂ // IsNontrivialZetaZero ρ}) : ℂ))
      = reflectedCoeffB ρ * x ^ (2 * (1 - (ρ : ℂ).re)) := by
    rw [← Complex.sq_norm, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hx, mul_pow,
      rpow_sq hx, reflectConjZero_re]
    rfl
  -- The cross term, where the common phase cancels exactly.
  have hcross : ((reflectedRowCoeff ρ * (x : ℂ) ^ (ρ : ℂ)) *
      (starRingEnd ℂ) (reflectedRowCoeff (reflectConjZero ρ) *
        (x : ℂ) ^ ((reflectConjZero ρ : {ρ : ℂ // IsNontrivialZetaZero ρ}) : ℂ))).re
      = -(reflectedCoeffC ρ) * x := by
    have hfactor : (reflectedRowCoeff ρ * (x : ℂ) ^ (ρ : ℂ)) *
        (starRingEnd ℂ) (reflectedRowCoeff (reflectConjZero ρ) *
          (x : ℂ) ^ ((reflectConjZero ρ : {ρ : ℂ // IsNontrivialZetaZero ρ}) : ℂ))
        = (reflectedRowCoeff ρ *
            (starRingEnd ℂ) (reflectedRowCoeff (reflectConjZero ρ))) * (x : ℂ) := by
      rw [map_mul]
      calc reflectedRowCoeff ρ * (x : ℂ) ^ (ρ : ℂ) *
              ((starRingEnd ℂ) (reflectedRowCoeff (reflectConjZero ρ)) *
                (starRingEnd ℂ)
                  ((x : ℂ) ^
                    ((reflectConjZero ρ : {ρ : ℂ // IsNontrivialZetaZero ρ}) : ℂ)))
          = (reflectedRowCoeff ρ *
              (starRingEnd ℂ) (reflectedRowCoeff (reflectConjZero ρ))) *
                ((x : ℂ) ^ (ρ : ℂ) *
                  (starRingEnd ℂ)
                    ((x : ℂ) ^
                      ((reflectConjZero ρ : {ρ : ℂ // IsNontrivialZetaZero ρ}) : ℂ))) := by
            ring
        _ = (reflectedRowCoeff ρ *
              (starRingEnd ℂ) (reflectedRowCoeff (reflectConjZero ρ))) * (x : ℂ) := by
            rw [cpow_mul_conj_cpow_reflect hx ρ]
    rw [hfactor, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, reflectedCoeffC]
    ring
  rw [hrep, Complex.sq_norm, Complex.normSq_sub, hsqA, hsqB, hcross, reflectedNormSqProfile]
  ring

/-! ## AV-D — eventual strict monotonicity -/

/-- Generic real-calculus fact, stated with no reference to zeta.

A sum of two real powers with positive coefficients, one of exponent `> 1` and one of positive
exponent, plus an arbitrary linear term, is eventually strictly increasing.  The dominant power
has unbounded derivative, so it eventually beats the constant slope `2C` regardless of the
sign of `C`. -/
theorem exists_strictMonoOn_rpow_pair_add_linear
    {A B C e f : ℝ} (hA : 0 < A) (hB : 0 < B) (he : 1 < e) (hf : 0 < f) :
    ∃ X : ℝ, 1 ≤ X ∧
      StrictMonoOn (fun x : ℝ => A * x ^ e + B * x ^ f + 2 * C * x) (Set.Ici X) := by
  have he1 : 0 < e - 1 := by linarith
  have hAe : 0 < A * e := by nlinarith
  have hev : ∀ᶠ y : ℝ in Filter.atTop, (-(2 * C)) / (A * e) < y ^ (e - 1) :=
    (tendsto_rpow_atTop he1).eventually_gt_atTop _
  obtain ⟨X₀, hX₀⟩ := Filter.eventually_atTop.mp hev
  refine ⟨max 1 X₀, le_max_left _ _, ?_⟩
  have hX1 : (1 : ℝ) ≤ max 1 X₀ := le_max_left _ _
  apply strictMonoOn_of_deriv_pos (convex_Ici _)
  · intro y hy
    have hy0 : y ≠ 0 := by
      have : (1 : ℝ) ≤ y := le_trans hX1 hy
      linarith
    exact ((((Real.continuousAt_rpow_const y e (Or.inl hy0)).const_mul A).add
      ((Real.continuousAt_rpow_const y f (Or.inl hy0)).const_mul B)).add
      ((continuousAt_id).const_mul (2 * C))).continuousWithinAt
  · intro y hy
    rw [interior_Ici] at hy
    have hyX : max 1 X₀ < y := Set.mem_Ioi.mp hy
    have hy1 : (1 : ℝ) < y := lt_of_le_of_lt hX1 hyX
    have hy0 : (0 : ℝ) < y := lt_trans one_pos hy1
    have hd : HasDerivAt (fun x : ℝ => A * x ^ e + B * x ^ f + 2 * C * x)
        (A * (e * y ^ (e - 1)) + B * (f * y ^ (f - 1)) + 2 * C) y := by
      have h1 : HasDerivAt (fun x : ℝ => x ^ e) (e * y ^ (e - 1)) y :=
        Real.hasDerivAt_rpow_const (Or.inl hy0.ne')
      have h2 : HasDerivAt (fun x : ℝ => x ^ f) (f * y ^ (f - 1)) y :=
        Real.hasDerivAt_rpow_const (Or.inl hy0.ne')
      have h3 : HasDerivAt (fun x : ℝ => 2 * C * x) (2 * C) y := by
        simpa using (hasDerivAt_id y).const_mul (2 * C)
      exact ((h1.const_mul A).add (h2.const_mul B)).add h3
    rw [hd.deriv]
    have hsub : 0 < B * (f * y ^ (f - 1)) := by positivity
    have hdom : 0 < A * (e * y ^ (e - 1)) + 2 * C := by
      have hle : X₀ ≤ y := le_trans (le_max_right 1 X₀) hyX.le
      have hgt := hX₀ y hle
      rw [div_lt_iff₀ hAe] at hgt
      have hEq : A * (e * y ^ (e - 1)) = y ^ (e - 1) * (A * e) := by ring
      rw [hEq]
      linarith
    linarith

/-- Off the critical line, the exact squared-norm profile is eventually strictly increasing.
The dominant exponent is `2 Re ρ` above the line and `2 (1 - Re ρ)` below it; in both cases it
exceeds `1`, while the subdominant exponent stays positive. -/
theorem exists_strictMonoOn_reflectedNormSqProfile
    (ρ : {ρ : ℂ // IsNontrivialZetaZero ρ}) (hoff : (ρ : ℂ).re ≠ 1 / 2) :
    ∃ X : ℝ, 1 ≤ X ∧ StrictMonoOn (reflectedNormSqProfile ρ) (Set.Ici X) := by
  obtain ⟨hlo, hhi⟩ := isNontrivialZetaZero_re_mem_Ioo ρ.property
  rcases lt_or_gt_of_ne hoff with hlt | hgt
  · -- `Re ρ < 1/2` : the reflected term `Bρ x ^ (2(1-Re ρ))` dominates.
    obtain ⟨X, hX1, hmono⟩ := exists_strictMonoOn_rpow_pair_add_linear
      (A := reflectedCoeffB ρ) (B := reflectedCoeffA ρ) (C := reflectedCoeffC ρ)
      (e := 2 * (1 - (ρ : ℂ).re)) (f := 2 * (ρ : ℂ).re)
      (reflectedCoeffB_pos ρ) (reflectedCoeffA_pos ρ) (by linarith) (by linarith)
    refine ⟨X, hX1, ?_⟩
    have hfun : reflectedNormSqProfile ρ
        = fun x : ℝ => reflectedCoeffB ρ * x ^ (2 * (1 - (ρ : ℂ).re))
            + reflectedCoeffA ρ * x ^ (2 * (ρ : ℂ).re) + 2 * reflectedCoeffC ρ * x := by
      funext y
      unfold reflectedNormSqProfile
      ring
    rw [hfun]
    exact hmono
  · -- `Re ρ > 1/2` : the own term `Aρ x ^ (2 Re ρ)` dominates.
    obtain ⟨X, hX1, hmono⟩ := exists_strictMonoOn_rpow_pair_add_linear
      (A := reflectedCoeffA ρ) (B := reflectedCoeffB ρ) (C := reflectedCoeffC ρ)
      (e := 2 * (ρ : ℂ).re) (f := 2 * (1 - (ρ : ℂ).re))
      (reflectedCoeffA_pos ρ) (reflectedCoeffB_pos ρ) (by linarith) (by linarith)
    exact ⟨X, hX1, hmono⟩

private theorem prime_scale_pos (k : ℕ) : (0 : ℝ) < (p k : ℝ) := by
  exact_mod_cast (p_prime k).pos

/-- **MISSION D — the Tour 10AU candidate is a theorem.**

Off the critical line, the norm of the exact reflected row difference is strictly increasing at
every sufficiently large consecutive prime scale.  No hypothesis is added: the threshold comes
from the closed form of AV-C and the divergence of the dominant power. -/
theorem reflectedDifferenceEventuallyStrictOnPrimes_proved :
    ReflectedDifferenceEventuallyStrictOnPrimes := by
  intro ρ hoff
  obtain ⟨X, hX1, hmono⟩ := exists_strictMonoOn_reflectedNormSqProfile ρ hoff
  obtain ⟨N, hN⟩ := exists_nat_ge X
  refine ⟨N, ?_⟩
  intro n hn
  have hNn : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hnp : (n : ℝ) ≤ (p n : ℝ) := by exact_mod_cast p_strictMono.le_apply
  have hXn : X ≤ (p n : ℝ) := by linarith
  have hstep : ((p n : ℕ) : ℝ) < ((p (n + 1) : ℕ) : ℝ) := by
    exact_mod_cast p_strictMono (Nat.lt_succ_self n)
  have hXn1 : X ≤ (p (n + 1) : ℝ) := le_trans hXn hstep.le
  have hQ := hmono (Set.mem_Ici.mpr hXn) (Set.mem_Ici.mpr hXn1) hstep
  have e0 : ‖reflectedResidueDifference ρ (p n : ℝ)‖ ^ 2
      = reflectedNormSqProfile ρ (p n : ℝ) :=
    norm_reflectedResidueDifference_sq (prime_scale_pos n) ρ
  have e1 : ‖reflectedResidueDifference ρ (p (n + 1) : ℝ)‖ ^ 2
      = reflectedNormSqProfile ρ (p (n + 1) : ℝ) :=
    norm_reflectedResidueDifference_sq (prime_scale_pos (n + 1)) ρ
  refine (sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [e0, e1]
  exact hQ

/-! ## AV-E — the Tour 10AT interface is closed -/

/-- **MISSION E — `DefectColumnMeetsChangeFamily` is now unconditional.**

This is the interface that Tour 10AT identified as the exact remaining lock and proved could
not be obtained from generic cofinality alone.  It is discharged here by the cofinite defect
tail of AV-D, not by any set-theoretic intersection argument. -/
theorem defectColumnMeetsChangeFamily_proved : DefectColumnMeetsChangeFamily :=
  defectColumnMeetsChangeFamily_of_reflectedDifferenceEventuallyStrict
    reflectedDifferenceEventuallyStrictOnPrimes_proved

/-- The strong AS4 branch, unconditionally, on a genuine `2/4` change-family column. -/
theorem strong_change_family_defect_proved
    {ρ : {ρ : ℂ // IsNontrivialZetaZero ρ}} (hoff : (ρ : ℂ).re ≠ 1 / 2) :
    ∃ n : ℕ, 2 ≤ n ∧ grammarWeight n 0 ≠ 0 ∧
      grammarVoiceStep ρ n 0 ≠ grammarVoiceStep (reflectConjZero ρ) n 0 :=
  strong_change_family_defect_of_reflectedDifferenceEventuallyStrict
    reflectedDifferenceEventuallyStrictOnPrimes_proved hoff

/-- Cofinite, not merely cofinal, defect tail: unconditional form. -/
theorem reflectedDefectTail_proved
    (ρ : {ρ : ℂ // IsNontrivialZetaZero ρ}) (hoff : (ρ : ℂ).re ≠ 1 / 2) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → RowContributionDefect ρ (reflectConjZero ρ) n 0 :=
  reflectedDifferenceEventuallyStrict_gives_defect_tail
    reflectedDifferenceEventuallyStrictOnPrimes_proved ρ hoff

/-! ## AV-F — the remaining boundary is now provably target-strength

With AV-D available, the Tour 10AU audit theorem applies unconditionally: the prime-side
compatibility statement is *equivalent to RH*.  It is therefore a diagnostic of the terminal
boundary and must never be used as a premise. -/

/-- **Anti-circularity certificate, now unconditional.**  `ReflectedChangeFamilyCompatibility`
is exactly RH-strength.  Nothing downstream may assume it. -/
theorem reflectedChangeFamilyCompatibility_iff_RH :
    ReflectedChangeFamilyCompatibility ↔ RH :=
  reflectedChangeFamilyCompatibility_iff_RH_of_eventualStrict
    reflectedDifferenceEventuallyStrictOnPrimes_proved

/-! ## AV-G — why the prime window laws cannot supply the terminal contradiction

Mission F asks whether a row-sensitive difference present at every sufficiently large `2/4`
change forces a window quantity that the prime boundary law fixes independently of the row.
The following identity answers that structurally, and negatively.

The window functional `grammarVoiceRow` is *linear* in the row, with coefficients
(`grammarWeight`, `grammarVariation`) that are functions of the prime sequence alone.  Hence
the reflected difference of two rows is exactly the *same* functional applied to `Dρ`.  Every
prime window law of the boundary block (`real_block_change_imbalance_boundary`,
`real_block_change_imbalance_le_one`, `real_block_change_skeleton_alternates`) constrains only
those coefficients.  Such laws can therefore bound `‖·‖` of this difference from above, but
they can never force it to vanish, because they never see which row was supplied. -/

/-- **The reflected window difference is the same prime-determined linear functional applied to
`Dρ`.**  The coefficients `grammarWeight` and `grammarVariation` do not depend on the row. -/
theorem grammarVoiceRow_reflected_difference
    (ρ : {ρ : ℂ // IsNontrivialZetaZero ρ}) (n K : ℕ) :
    grammarVoiceRow ρ n K - grammarVoiceRow (reflectConjZero ρ) n K
      = (grammarWeight n (K - 1) : ℂ) * reflectedResidueDifference ρ (p (n + K))
        - ∑ i ∈ Finset.range (K - 1),
            (grammarVariation n i : ℂ) * reflectedResidueDifference ρ (p (n + i + 1))
        - (grammarWeight n 0 : ℂ) * reflectedResidueDifference ρ (p n) := by
  rw [grammarVoiceRow_linear_form, grammarVoiceRow_linear_form]
  unfold reflectedResidueDifference
  simp only [mul_sub, Finset.sum_sub_distrib]
  ring

end RhGap

/-!
## Axiom audit targets
-/

#print axioms RhGap.norm_reflectedResidueDifference_sq
#print axioms RhGap.cpow_mul_conj_cpow_reflect
#print axioms RhGap.exists_strictMonoOn_rpow_pair_add_linear
#print axioms RhGap.exists_strictMonoOn_reflectedNormSqProfile
#print axioms RhGap.reflectedDifferenceEventuallyStrictOnPrimes_proved
#print axioms RhGap.defectColumnMeetsChangeFamily_proved
#print axioms RhGap.strong_change_family_defect_proved
#print axioms RhGap.reflectedChangeFamilyCompatibility_iff_RH
#print axioms RhGap.grammarVoiceRow_reflected_difference
