import Mathlib.Analysis.MellinInversion
import Bridge.StepT

/-!
# E493 (U) : transformée de Mellin de la tente prolongée par zéro

Pour `0 < a < p < b`, la tente `tentFull a p b` vaut `tentKernel a p b` sur `]a, b[` et `0` ailleurs.

* continuité de `tentFull a p b` (égalité avec `max 0 (min · ·)`), positivité, support dans `[a, b]` ;
* U1 : la transformée de Mellin s'écrit comme les deux intégrales de tente `(b−p)·∫_a^p (t−a)·t^{s−1}` et
  `(p−a)·∫_p^b (b−t)·t^{s−1}`, divisées par `b − a` ;
* U2 : `s(s+1)·K̂(s)` est l'écart de corde de `t ↦ t^{s+1}` (E492, S1). Les hypothèses `s ≠ 0`, `s ≠ −1`
  ne sont pas nécessaires.

Ni `New.grh` ni `riemannHypothesis` ne sont appelés.
-/

open DirichletCharacter Real Finset Filter Data Parameters ZMod Module RHV3Lean

namespace RHClosure

/-- La tente prolongée par `0` hors de `]a, b[`. -/
noncomputable def tentFull (a p b t : ℝ) : ℝ := if a < t ∧ t < b then tentKernel a p b t else 0

/-- Lemme auxiliaire : forme `max 0 (min · ·)` avec des coefficients abstraits. -/
theorem tentFull_aux {a p b t c1 c2 : ℝ} (hc1 : 0 < c1) (hc2 : 0 < c2) (hsum : c1 + c2 = 1)
    (hc2e : c2 * (b - a) = p - a) :
    (if a < t ∧ t < b then (if t ≤ p then (t - a) * c1 else (b - t) * c2) else 0) =
      max 0 (min ((t - a) * c1) ((b - t) * c2)) := by
  have hdiff : (t - a) * c1 = (b - t) * c2 + (t - p) := by
    linear_combination (t - a) * hsum - hc2e
  by_cases hin : a < t ∧ t < b
  · rw [if_pos hin]
    by_cases htp : t ≤ p
    · rw [if_pos htp]
      have h1 : (t - a) * c1 ≤ (b - t) * c2 := by linarith
      have h0 : 0 ≤ (t - a) * c1 := mul_nonneg (by linarith [hin.1]) hc1.le
      rw [min_eq_left h1, max_eq_right h0]
    · rw [if_neg htp]
      have h1 : (b - t) * c2 ≤ (t - a) * c1 := by linarith [not_le.1 htp]
      have h0 : 0 ≤ (b - t) * c2 := mul_nonneg (by linarith [hin.2]) hc2.le
      rw [min_eq_right h1, max_eq_right h0]
  · rw [if_neg hin]
    have hor : t ≤ a ∨ b ≤ t := by
      by_contra hc
      push_neg at hc
      exact hin hc
    symm
    apply max_eq_left
    rcases hor with h | h
    · apply min_le_of_left_le
      nlinarith [mul_nonneg (sub_nonneg.2 h) hc1.le]
    · apply min_le_of_right_le
      nlinarith [mul_nonneg (sub_nonneg.2 h) hc2.le]

/-- Forme `max 0 (min · ·)` de la tente prolongée. -/
theorem tentFull_eq_max {a p b : ℝ} (hap : a < p) (hpb : p < b) (t : ℝ) :
    tentFull a p b t =
      max 0 (min ((t - a) * ((b - p) / (b - a))) ((b - t) * ((p - a) / (b - a)))) := by
  have hD : 0 < b - a := by linarith
  have hc1 : 0 < (b - p) / (b - a) := div_pos (by linarith) hD
  have hc2 : 0 < (p - a) / (b - a) := div_pos (by linarith) hD
  have hsum : (b - p) / (b - a) + (p - a) / (b - a) = 1 := by
    rw [← add_div, div_eq_one_iff_eq hD.ne']
    ring
  have hc2e : (p - a) / (b - a) * (b - a) = p - a := div_mul_cancel₀ _ hD.ne'
  have e1 : ∀ u : ℝ, (u - a) * (b - p) / (b - a) = (u - a) * ((b - p) / (b - a)) := fun u => by ring
  have e2 : ∀ u : ℝ, (p - a) * (b - u) / (b - a) = (b - u) * ((p - a) / (b - a)) := fun u => by ring
  unfold tentFull tentKernel
  simp only [e1, e2]
  exact tentFull_aux hc1 hc2 hsum hc2e

/-- La tente prolongée est continue. -/
theorem tentFull_continuous {a p b : ℝ} (hap : a < p) (hpb : p < b) :
    Continuous (tentFull a p b) := by
  have h : tentFull a p b = fun t : ℝ =>
      max 0 (min ((t - a) * ((b - p) / (b - a))) ((b - t) * ((p - a) / (b - a)))) :=
    funext (tentFull_eq_max hap hpb)
  rw [h]
  exact continuous_const.max (Continuous.min (by fun_prop) (by fun_prop))

/-- La tente prolongée est positive ou nulle. -/
theorem tentFull_nonneg {a p b : ℝ} (hap : a < p) (hpb : p < b) (t : ℝ) :
    0 ≤ tentFull a p b t := by
  rw [tentFull_eq_max hap hpb t]
  exact le_max_left _ _

/-- La tente prolongée est nulle hors de `]a, b[`, donc son support est dans `[a, b]`. -/
theorem tentFull_eq_zero_of_not_mem {a p b t : ℝ} (h : ¬ (a < t ∧ t < b)) :
    tentFull a p b t = 0 := by
  unfold tentFull
  rw [if_neg h]

/-- Valeur sur `[a, p]`. -/
theorem tentFull_left {a p b t : ℝ} (hap : a < p) (hpb : p < b) (ht : t ∈ Set.Icc a p) :
    tentFull a p b t = (t - a) * (b - p) / (b - a) := by
  by_cases h : a < t
  · unfold tentFull
    rw [if_pos ⟨h, by linarith [ht.2]⟩]
    unfold tentKernel
    rw [if_pos ht.2]
  · have h' : t = a := le_antisymm (not_lt.1 h) ht.1
    rw [h']
    simp [tentFull]

/-- Valeur sur `[p, b]`. -/
theorem tentFull_right {a p b t : ℝ} (hap : a < p) (hpb : p < b) (ht : t ∈ Set.Icc p b) :
    tentFull a p b t = (p - a) * (b - t) / (b - a) := by
  by_cases h : t < b
  · unfold tentFull
    rw [if_pos ⟨by linarith [ht.1], h⟩]
    unfold tentKernel
    by_cases htp : t ≤ p
    · rw [if_pos htp]
      have h' : t = p := le_antisymm htp ht.1
      rw [h']
    · rw [if_neg htp]
  · have h' : t = b := le_antisymm ht.2 (not_lt.1 h)
    rw [h']
    simp [tentFull]

/-- **U1.** Transformée de Mellin de la tente prolongée, en intégrales de tente. -/
theorem mellin_tentFull_eq (s : ℂ) {a p b : ℝ} (ha : 0 < a) (hap : a < p) (hpb : p < b) :
    mellin (fun t : ℝ ↦ ((tentFull a p b t : ℝ) : ℂ)) s =
      (((b - p : ℝ) : ℂ) * (∫ t in a..p, ((t - a : ℝ) : ℂ) * (t : ℂ) ^ (s - 1)) +
        ((p - a : ℝ) : ℂ) * (∫ t in p..b, ((b - t : ℝ) : ℂ) * (t : ℂ) ^ (s - 1))) /
        ((b - a : ℝ) : ℂ) := by
  have hp0 : 0 < p := ha.trans hap
  have hab : a ≤ b := by linarith
  have hcont := tentFull_continuous hap hpb
  have hInt : ∀ u v : ℝ, 0 < u → u ≤ v →
      IntervalIntegrable (fun t : ℝ => (t : ℂ) ^ (s - 1) • ((tentFull a p b t : ℝ) : ℂ))
        MeasureTheory.volume u v := by
    intro u v hu huv
    apply ContinuousOn.intervalIntegrable
    intro t ht
    rw [Set.uIcc_of_le huv] at ht
    have ht0 : 0 < t := hu.trans_le ht.1
    exact ((chordgap_hasDerivAt_cpow (s - 1) ht0).continuousAt.smul
      (Complex.continuous_ofReal.comp hcont).continuousAt).continuousWithinAt
  have h1 : mellin (fun t : ℝ ↦ ((tentFull a p b t : ℝ) : ℂ)) s =
      ∫ t in Set.Ioc a b, (t : ℂ) ^ (s - 1) • ((tentFull a p b t : ℝ) : ℂ) := by
    unfold mellin
    refine MeasureTheory.setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi ?_ ?_
    · intro t ht
      exact ha.trans ht.1
    · intro t ht
      have h0 : tentFull a p b t = 0 :=
        tentFull_eq_zero_of_not_mem (fun h => ht.2 ⟨h.1, h.2.le⟩)
      simp [h0]
  have e1 : ∫ t in a..p, (t : ℂ) ^ (s - 1) • ((tentFull a p b t : ℝ) : ℂ) =
      (((b - p : ℝ) : ℂ) / ((b - a : ℝ) : ℂ)) *
        ∫ t in a..p, ((t - a : ℝ) : ℂ) * (t : ℂ) ^ (s - 1) := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro t ht
    rw [Set.uIcc_of_le hap.le] at ht
    dsimp only
    rw [tentFull_left hap hpb ht, smul_eq_mul]
    push_cast
    ring
  have e2 : ∫ t in p..b, (t : ℂ) ^ (s - 1) • ((tentFull a p b t : ℝ) : ℂ) =
      (((p - a : ℝ) : ℂ) / ((b - a : ℝ) : ℂ)) *
        ∫ t in p..b, ((b - t : ℝ) : ℂ) * (t : ℂ) ^ (s - 1) := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro t ht
    rw [Set.uIcc_of_le hpb.le] at ht
    dsimp only
    rw [tentFull_right hap hpb ht, smul_eq_mul]
    push_cast
    ring
  rw [h1, ← intervalIntegral.integral_of_le hab,
    ← intervalIntegral.integral_add_adjacent_intervals (hInt a p ha hap.le) (hInt p b hp0 hpb.le),
    e1, e2]
  ring

/-- **U2.** `s(s+1)·K̂(s)` est l'écart de corde de `t ↦ t^{s+1}`. -/
theorem mellin_tentFull_mul (s : ℂ) {a p b : ℝ} (ha : 0 < a) (hap : a < p) (hpb : p < b) :
    s * (s + 1) * mellin (fun t : ℝ ↦ ((tentFull a p b t : ℝ) : ℂ)) s =
      (((b - p : ℝ) : ℂ) * (a : ℂ) ^ (s + 1) + ((p - a : ℝ) : ℂ) * (b : ℂ) ^ (s + 1)) /
          ((b - a : ℝ) : ℂ) - (p : ℂ) ^ (s + 1) := by
  rw [mellin_tentFull_eq s ha hap hpb]
  have h := chord_gap_cpow_eq (s + 1) ha hap hpb
  have e : s + 1 - 2 = s - 1 := by ring
  rw [e] at h
  linear_combination (-1 : ℂ) * h

end RHClosure

assert_avoids RHClosure.mellin_tentFull_eq : New.grh riemannHypothesis RiemannHypothesis
assert_avoids RHClosure.mellin_tentFull_mul : New.grh riemannHypothesis RiemannHypothesis
assert_avoids RHClosure.mellin_tentFull_eq : RHClosure.classCeiling eventually_primeError_le_rpow entireL_ne_zero_of_primeError_le
assert_avoids RHClosure.mellin_tentFull_mul : RHClosure.classCeiling eventually_primeError_le_rpow entireL_ne_zero_of_primeError_le
#print axioms RHClosure.mellin_tentFull_eq
#print axioms RHClosure.mellin_tentFull_mul
