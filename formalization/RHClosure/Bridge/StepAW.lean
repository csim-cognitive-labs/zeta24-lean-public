import Bridge.StepAV

/-!
# E504 (AW) : deux lemmes d'appui du reste exact, par nos preuves

Pré-enregistrement : `RHV6Fresh/PREENREGISTREMENT_E504_LE_RESTE_EXACT_A_DEUX_ECHELLES_PAR_NOTRE_PREUVE_20261204.md`.
Les définitions `primeError`, `lambdaSum`, `lambdaClass`, `logDerivMean`, `entireL`, `quadTwist`,
`chowlaSelbergConst` sont de Levent Alpöge avec Claude (paquet externe GRH, Apache 2.0). Les énoncés sont ceux de
leurs lemmes `primeError_eq_sum` et `re_logDerivMean_one` ; ces deux lemmes ne sont pas appelés.
-/

open Finset

namespace RHClosure

/-- Partie positive réelle : valeur sur un argument positif. -/
lemma aw_posPart_of_nonneg {a : ℝ} (h : 0 ≤ a) : a⁺ = a := by
  first
  | exact (CFC.posPart_eq_self a).2 h
  | exact sup_eq_left.2 h
  | simp [h]

/-- Partie positive réelle : valeur sur un argument négatif. -/
lemma aw_posPart_of_nonpos {a : ℝ} (h : a ≤ 0) : a⁺ = 0 := by
  first
  | exact (CFC.posPart_eq_zero_iff a (IsSelfAdjoint.all a)).2 h
  | exact sup_eq_right.2 h
  | simp [h]

/-- `entireL` du caractère trivial de module 1 est `riemannZeta₁`. -/
lemma aw_entireL_one : entireL (1 : DirichletCharacter ℂ 1) = riemannZeta₁ := by
  funext s
  unfold entireL
  rw [if_pos (rfl : (1 : DirichletCharacter ℂ 1) = 1)]
  by_cases hs : s = 1
  · subst hs
    first
    | simp [riemannZeta₁_one]
    | (rw [Function.update_self]; simp)
  · first
    | rw [DirichletCharacter.LFunctionTrivChar₁, Function.update_of_ne hs]
    | (unfold DirichletCharacter.LFunctionTrivChar₁; rw [Function.update_of_ne hs])
    | simp only [DirichletCharacter.LFunctionTrivChar₁, Function.update_of_ne hs]
    show (s - 1) * (DirichletCharacter.LFunction (1 : DirichletCharacter ℂ 1) s) = riemannZeta₁ s
    have h1 : s - 1 ≠ 0 := sub_ne_zero.2 hs
    rw [DirichletCharacter.LFunction_modOne_eq, riemannZeta_eq_inv_sub_mul hs]
    first
    | rw [← mul_assoc, mul_inv_cancel₀ h1, one_mul]
    | field_simp

/-- **AW1.** -/
theorem own_primeError_eq_sum (d : ℕ) [Fact d.Prime] (M : ℕ) [NeZero M] (A : ℕ) {z : ℝ} (u : 0 < z)
    (h : z ≤ A) :
    primeError d M z = ∑ ν ∈ Finset.Icc 1 A, lambdaClass d M ν * (A / ν - A / z)⁺ / A -
      Real.log z / (Nat.totient M : ℝ) - (logDerivMean d M 1).re := by
  have hA : (0 : ℝ) < A := u.trans_le h
  have hfl : ⌊z⌋₊ ≤ A := Nat.floor_le_of_le h
  have hsub : Finset.Icc 1 ⌊z⌋₊ ⊆ Finset.Icc 1 A := Finset.Icc_subset_Icc le_rfl hfl
  have hzero : ∀ ν ∈ Finset.Icc 1 A, ν ∉ Finset.Icc 1 ⌊z⌋₊ →
      lambdaClass d M ν * (A / ν - A / z)⁺ / A = 0 := by
    intro ν hν hν'
    rw [Finset.mem_Icc] at hν hν'
    have hz : z < ν := by
      by_contra hc
      push_neg at hc
      exact hν' ⟨hν.1, Nat.le_floor hc⟩
    have hνpos : (0 : ℝ) < ν := Nat.cast_pos.2 (by omega)
    have hneg : (A : ℝ) / ν - A / z ≤ 0 := by
      rw [sub_nonpos, div_le_div_iff₀ hνpos u]
      exact mul_le_mul_of_nonneg_left hz.le hA.le
    rw [aw_posPart_of_nonpos hneg]
    simp
  have hin : ∀ ν ∈ Finset.Icc 1 ⌊z⌋₊,
      lambdaClass d M ν * (A / ν - A / z)⁺ / A = lambdaClass d M ν / ν - lambdaClass d M ν / z := by
    intro ν hν
    rw [Finset.mem_Icc] at hν
    have hνz : (ν : ℝ) ≤ z := (Nat.le_floor_iff u.le).1 hν.2
    have hνpos : (0 : ℝ) < ν := Nat.cast_pos.2 (by omega)
    have hpos : 0 ≤ (A : ℝ) / ν - A / z := by
      rw [sub_nonneg, div_le_div_iff₀ u hνpos]
      exact mul_le_mul_of_nonneg_left hνz hA.le
    rw [aw_posPart_of_nonneg hpos]
    have h1 : (ν : ℝ) ≠ 0 := hνpos.ne'
    have h2 : z ≠ 0 := u.ne'
    have h3 : (A : ℝ) ≠ 0 := hA.ne'
    first
    | (field_simp; ring)
    | field_simp
  have hS : ∑ ν ∈ Finset.Icc 1 A, lambdaClass d M ν * (A / ν - A / z)⁺ / A =
      ∑ ν ∈ Finset.Icc 1 ⌊z⌋₊, (lambdaClass d M ν / ν - lambdaClass d M ν / z) := by
    rw [← Finset.sum_subset hsub hzero]
    exact Finset.sum_congr rfl hin
  have key : ∑ k ∈ Finset.Icc 1 ⌊z⌋₊, (lambdaClass d M k / (k : ℝ) - lambdaClass d M k / z) =
      (∑ k ∈ Finset.Icc 1 ⌊z⌋₊, lambdaClass d M k / (k : ℝ) * (k : ℝ) ^ 0) / z ^ 0 -
      (∑ k ∈ Finset.Icc 1 ⌊z⌋₊, lambdaClass d M k / (k : ℝ) * (k : ℝ) ^ 1) / z ^ 1 := by
    simp only [pow_zero, pow_one, div_one, mul_one]
    rw [Finset.sum_div, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro k hk
    have hk1 := (Finset.mem_Icc.1 hk).1
    have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    have hz0 : z ≠ 0 := u.ne'
    first
    | (field_simp; ring)
    | field_simp
  simp only [primeError, lambdaSum]
  linarith [hS, key]

/-- **AW2.** -/
theorem own_re_logDerivMean_one (d : ℕ) [Fact d.Prime] :
    (logDerivMean d 1 1).re = -1 - chowlaSelbergConst d := by
  have hL : logDeriv (entireL (1 : DirichletCharacter ℂ 1)) 1 =
      ((Real.eulerMascheroniConstant : ℝ) : ℂ) := by
    rw [aw_entireL_one, logDeriv_apply, deriv_riemannZeta₁_one, riemannZeta₁_one, div_one]
  have hsum : ∀ (I : Fintype (DirichletCharacter ℂ 1)) (f : DirichletCharacter ℂ 1 → ℂ),
      (∑ ξ ∈ (@Finset.univ _ I), f ξ) = f 1 := fun I f =>
    Finset.sum_eq_single 1 (fun b _ hb => absurd (DirichletCharacter.level_one b) hb)
      (fun h => absurd (Finset.mem_univ _) h)
  have h1 : ((Nat.totient 1 : ℕ) : ℂ) = 1 := by simp
  unfold logDerivMean
  first
  | rw [hsum]
  | simp only [hsum]
  simp only [hL, h1, div_one, Complex.sub_re, Complex.ofReal_re, Complex.one_re, chowlaSelbergConst]
  ring

end RHClosure

assert_avoids RHClosure.own_primeError_eq_sum : primeError_eq_sum re_logDerivMean_one Data.remainder_eq isPolar_primeError New.grh riemannHypothesis eventually_primeError_le_rpow
assert_avoids RHClosure.own_re_logDerivMean_one : primeError_eq_sum re_logDerivMean_one Data.remainder_eq isPolar_primeError New.grh riemannHypothesis eventually_primeError_le_rpow

#print axioms RHClosure.own_primeError_eq_sum
#print axioms RHClosure.own_re_logDerivMean_one
