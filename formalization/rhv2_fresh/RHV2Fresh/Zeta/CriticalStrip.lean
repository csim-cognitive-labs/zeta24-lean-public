/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

import Mathlib.NumberTheory.LSeries.Nonvanishing
import RHV2Fresh.Zeta.ReflectionAnalytic
import RHV2Fresh.Zeta.RealSegmentNonvanishing

/-!
# RHV2 Fresh — critical-strip confinement and Mathlib bridge domain
-/

namespace RHV2Fresh

open Complex

/-- No zeta zero can have real part at least one. -/
theorem thm_re_lt_one_of_zeta_eq_zero {s : ℂ}
    (hs : riemannZeta s = 0) : s.re < 1 := by
  by_contra hc
  exact riemannZeta_ne_zero_of_one_le_re (not_lt.mp hc) hs

/-- A zeta zero of nonpositive real part is one of the trivial negative-even zeros. -/
theorem thm_exists_trivial_index_of_zeta_eq_zero_of_re_nonpos
    {s : ℂ} (hs : riemannZeta s = 0) (hre : s.re ≤ 0) :
    ∃ n : ℕ, s = -2 * (n + 1) := by
  have hone : (1 : ℂ) - s ≠ 1 := by
    intro hc
    have hs0 : s = 0 := by
      have := congrArg (fun z => (1 : ℂ) - z) hc
      simpa using this
    rw [hs0, riemannZeta_zero] at hs
    norm_num at hs
  have hnenat : ∀ n : ℕ, (1 : ℂ) - s ≠ -n := by
    intro n hc
    have : ((1 : ℂ) - s).re = 1 - s.re := by simp
    rw [hc] at this
    simp only [Complex.neg_re, Complex.natCast_re] at this
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith
  have hfe := riemannZeta_one_sub hnenat hone
  simp only [sub_sub_cancel] at hfe
  have hzne : riemannZeta ((1 : ℂ) - s) ≠ 0 := by
    refine riemannZeta_ne_zero_of_one_le_re ?_
    have : ((1 : ℂ) - s).re = 1 - s.re := by simp
    rw [this]
    linarith
  rw [hs] at hfe
  have hprod :
      2 * (2 * (Real.pi : ℂ)) ^ (-(1 - s)) * Complex.Gamma (1 - s) *
          Complex.cos ((Real.pi : ℂ) * (1 - s) / 2) = 0 := by
    rcases mul_eq_zero.mp hfe.symm with h | h
    · exact h
    · exact absurd h hzne
  have hcpow : (2 * (Real.pi : ℂ)) ^ (-(1 - s)) ≠ 0 := by
    rw [Complex.cpow_def_of_ne_zero (by
      simp only [ne_eq, mul_eq_zero, not_or]
      exact ⟨two_ne_zero,
        Complex.ofReal_ne_zero.mpr Real.pi_ne_zero⟩)]
    exact Complex.exp_ne_zero _
  have hGamma : Complex.Gamma ((1 : ℂ) - s) ≠ 0 :=
    Complex.Gamma_ne_zero hnenat
  have hcos : Complex.cos ((Real.pi : ℂ) * (1 - s) / 2) = 0 := by
    rcases mul_eq_zero.mp hprod with h | h
    · rcases mul_eq_zero.mp h with h' | h'
      · rcases mul_eq_zero.mp h' with h'' | h''
        · exact absurd h'' two_ne_zero
        · exact absurd h'' hcpow
      · exact absurd h' hGamma
    · exact h
  rw [Complex.cos_eq_zero_iff] at hcos
  obtain ⟨k, hk⟩ := hcos
  have hpi : ((Real.pi : ℂ)) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have h2 :
      (Real.pi : ℂ) * (1 - s) =
        (Real.pi : ℂ) * (2 * (k : ℂ) + 1) := by
    linear_combination (2 : ℂ) * hk
  have hsval : s = -(2 * (k : ℂ)) := by
    have h3 := mul_left_cancel₀ hpi h2
    linear_combination -h3
  have hkre : s.re = -(2 * (k : ℝ)) := by
    rw [hsval]
    push_cast
    simp
  have hkpos : 0 ≤ (k : ℝ) := by
    rw [hkre] at hre
    linarith
  have hkne : k ≠ 0 := by
    intro hc
    rw [hc] at hsval
    simp only [Int.cast_zero, mul_zero, neg_zero] at hsval
    rw [hsval, riemannZeta_zero] at hs
    norm_num at hs
  have hk1 : 1 ≤ k := by
    rcases lt_trichotomy k 0 with h | h | h
    · exact absurd (by exact_mod_cast hkpos : (0 : ℤ) ≤ k) (by omega)
    · exact absurd h hkne
    · omega
  obtain ⟨m, hm⟩ : ∃ m : ℕ, k = (m : ℤ) + 1 :=
    ⟨(k - 1).toNat, by omega⟩
  exact ⟨m, by rw [hsval, hm]; push_cast; ring⟩

/-- Mathlib's nontrivial-zero hypotheses place the point strictly in the open critical strip. -/
theorem thm_inStrip_of_mathlib
    {s : ℂ} (hs : riemannZeta s = 0)
    (htriv : ¬ ∃ n : ℕ, s = -2 * (n + 1)) :
    0 < s.re ∧ s.re < 1 := by
  refine ⟨?_, thm_re_lt_one_of_zeta_eq_zero hs⟩
  by_contra hc
  exact htriv
    (thm_exists_trivial_index_of_zeta_eq_zero_of_re_nonpos
      hs (not_lt.mp hc))

/-- The exact Fresh zero corresponding to a Mathlib nontrivial zeta-zero premise. -/
def tNonTrivialZetaZeroOfMathlib
    (s : ℂ) (hs : riemannZeta s = 0)
    (htriv : ¬ ∃ n : ℕ, s = -2 * (n + 1)) :
    TNonTrivialZetaZero :=
  ⟨s, hs, (thm_inStrip_of_mathlib hs htriv).1,
    (thm_inStrip_of_mathlib hs htriv).2⟩

@[simp]
theorem tNonTrivialZetaZeroOfMathlib_support
    (s : ℂ) (hs : riemannZeta s = 0)
    (htriv : ¬ ∃ n : ℕ, s = -2 * (n + 1)) :
    cNonTrivialZetaZero
      (tNonTrivialZetaZeroOfMathlib s hs htriv) = s :=
  rfl

end RHV2Fresh
