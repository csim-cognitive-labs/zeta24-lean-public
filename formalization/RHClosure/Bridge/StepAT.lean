import Mathlib
import Bridge.StepAS

/-!
# E502 (AT) : moments de `E` contre `v^k e^{−3v}` à partir de l'analyticité de la transformée sur un disque de rayon `> 3` autour de `4`

Pré-enregistrement : `RHV6Fresh/PREENREGISTREMENT_E502_LA_FENETRE_LOINTAINE_PAR_NOTRE_CHAINE_20261204.md`.
Méthode de Levent Alpöge avec Claude (`IsPolar.eventually_moment_le`, paquet externe GRH, Apache 2.0) ; aucun
fichier de leur paquet n'est importé. Analyse sur Mathlib seul.
-/

open MeasureTheory Set Filter Topology Metric

namespace RHClosure

/-- **AT1.** -/
theorem moments_of_analytic_transform {E : ℝ → ℝ} (hm : Measurable E) {C : ℝ}
    (hC : ∀ v : ℝ, 0 ≤ v → |E v| ≤ C * Real.exp v) {Ψ : ℂ → ℂ}
    (hΨ : AnalyticOnNhd ℂ Ψ (closedBall (4 : ℂ) 3))
    (hint : ∀ s : ℂ, 2 < s.re →
      Ψ s = ∫ v in Ioi (0 : ℝ), ((E v : ℝ) : ℂ) * Complex.exp ((1 - s) * (v : ℂ))) :
    ∃ R : ℝ, 3 < R ∧ R < 4 ∧ ∃ t₀ : ℝ, ∀ t : ℝ, t₀ ≤ t →
      (∀ v : ℝ, 0 ≤ v → |E v| ≤ t * Real.exp v) ∧
      ∀ k : ℕ, IntegrableOn (fun v : ℝ ↦ v ^ k * Real.exp (-3 * v) * E v) (Ioi 0) ∧
        |∫ v in Ioi (0 : ℝ), v ^ k * Real.exp (-3 * v) * E v| ≤ (k.factorial : ℝ) * t / R ^ k := by
  -- 1. un disque un peu plus grand
  have hU : IsOpen {z : ℂ | AnalyticAt ℂ Ψ z} := isOpen_analyticAt ℂ Ψ
  have hsub : closedBall (4 : ℂ) 3 ⊆ {z : ℂ | AnalyticAt ℂ Ψ z} := fun z hz => hΨ z hz
  obtain ⟨δ, hδ, hth⟩ := (isCompact_closedBall (4 : ℂ) 3).exists_thickening_subset_open hU hsub
  have hball : ∀ z : ℂ, z ∈ ball (4 : ℂ) (δ + 3) → z ∈ thickening δ (closedBall (4 : ℂ) 3) := by
    intro z hz
    rw [thickening_closedBall hδ (by norm_num : (0 : ℝ) ≤ 3) (4 : ℂ)]
    exact hz
  obtain ⟨R, hR3, hR4, hRδ⟩ : ∃ R : ℝ, 3 < R ∧ R < 4 ∧ R < δ + 3 :=
    ⟨3 + min δ 1 / 2,
      by have := lt_min hδ one_pos; linarith,
      by have := min_le_right δ 1; linarith,
      by have := min_le_left δ 1; have := lt_min hδ one_pos; linarith⟩
  have hR0 : 0 < R := by linarith
  have hdiff : DifferentiableOn ℂ Ψ (closedBall (4 : ℂ) R) := by
    intro z hz
    have hz' : dist z 4 ≤ R := mem_closedBall.1 hz
    have hz2 : z ∈ thickening δ (closedBall (4 : ℂ) 3) := hball z (mem_ball.2 (by linarith))
    have hanal : AnalyticAt ℂ Ψ z := hth hz2
    exact hanal.differentiableAt.differentiableWithinAt
  -- 2. estimée de Cauchy
  have hdc : DiffContOnCl ℂ Ψ (ball (4 : ℂ) R) := hdiff.diffContOnCl_ball subset_rfl
  obtain ⟨B, hB⟩ : ∃ B : ℝ, ∀ z ∈ sphere (4 : ℂ) R, ‖Ψ z‖ ≤ B :=
    (isCompact_sphere (4 : ℂ) R).exists_bound_of_continuousOn
      (hdiff.continuousOn.mono sphere_subset_closedBall)
  have hcauchy : ∀ k : ℕ, ‖iteratedDeriv k Ψ 4‖ ≤ (k.factorial : ℝ) * B / R ^ k := fun k =>
    Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le k hR0 hdc hB
  -- 3. identification des dérivées
  have hs4 : 2 < (4 : ℂ).re := by
    first | norm_num | (simp; norm_num) | simp
  have hev : Ψ =ᶠ[𝓝 (4 : ℂ)]
      (fun z : ℂ ↦ ∫ v in Ioi (0 : ℝ), ((E v : ℝ) : ℂ) * Complex.exp ((1 - z) * (v : ℂ))) := by
    have hopen : IsOpen {z : ℂ | 2 < z.re} := isOpen_lt continuous_const Complex.continuous_re
    filter_upwards [hopen.mem_nhds hs4] with z hz using hint z hz
  have hmom : ∀ k : ℕ,
      IntegrableOn (fun v : ℝ ↦ v ^ k * Real.exp (-3 * v) * E v) (Ioi 0) ∧
        |∫ v in Ioi (0 : ℝ), v ^ k * Real.exp (-3 * v) * E v| ≤ (k.factorial : ℝ) * B / R ^ k := by
    intro k
    obtain ⟨hI, hD⟩ := laplace_iteratedDeriv_at_four hm hC k
    refine ⟨hI, ?_⟩
    have h1 : iteratedDeriv k Ψ 4 =
        (((-1 : ℝ) ^ k * ∫ v in Ioi (0 : ℝ), v ^ k * Real.exp (-3 * v) * E v : ℝ) : ℂ) := by
      rw [hev.iteratedDeriv_eq k]
      exact hD
    have h2 : ‖iteratedDeriv k Ψ 4‖ = |∫ v in Ioi (0 : ℝ), v ^ k * Real.exp (-3 * v) * E v| := by
      rw [h1, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_pow, abs_neg, abs_one, one_pow,
        one_mul]
    rw [← h2]
    exact hcauchy k
  -- 4. conclusion
  refine ⟨R, hR3, hR4, max B C, fun t ht => ⟨?_, fun k => ?_⟩⟩
  · intro v hv
    have hCt : C ≤ t := (le_max_right _ _).trans ht
    exact (hC v hv).trans (mul_le_mul_of_nonneg_right hCt (Real.exp_pos v).le)
  · obtain ⟨hI, hle⟩ := hmom k
    refine ⟨hI, hle.trans ?_⟩
    have hBt : B ≤ t := (le_max_left _ _).trans ht
    have hpos : 0 < R ^ k := pow_pos hR0 k
    first
      | exact div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left hBt (Nat.cast_nonneg _)) hpos.le
      | gcongr

end RHClosure

#print axioms RHClosure.moments_of_analytic_transform
