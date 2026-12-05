import Bridge.StepAL
import Bridge.StepAR
import Bridge.StepAT

/-!
# E502 (AU) : la fenêtre lointaine pour `primeError`, par notre chaîne

Pré-enregistrement : `RHV6Fresh/PREENREGISTREMENT_E502_LA_FENETRE_LOINTAINE_PAR_NOTRE_CHAINE_20261204.md`.
Les définitions `primeError`, `logDerivMean`, `entireL`, `quadTwist` et la méthode de la fenêtre
(`IsPolar.eventually_moment_le`, `IsPolar.exists_window_sub_mul_le`) sont de Levent Alpöge avec Claude (paquet externe
GRH, Apache 2.0). Leurs énoncés `isPolar_primeError` et `IsPolar.*` ne sont pas appelés.
-/

open MeasureTheory Set Filter Topology Metric

namespace RHClosure

/-- **AU1.** -/
theorem own_phi_analyticOnNhd_closedBall (d : ℕ) [Fact d.Prime] (M : ℕ) [NeZero M] (hd : d % 8 = 7)
    (h : M.Coprime d) :
    AnalyticOnNhd ℂ (dslope (fun z ↦ logDerivMean d M z / z - ((logDerivMean d M 1).re : ℂ)) 1)
      (closedBall (4 : ℂ) 3) := by
  intro z hz
  have hz' : dist z 4 ≤ 3 := Metric.mem_closedBall.1 hz
  have hre : 1 ≤ z.re := by
    have h1 : |(z - 4).re| ≤ ‖z - 4‖ := by
      first
        | exact Complex.abs_re_le_norm _
        | exact RCLike.abs_re_le_norm _
        | exact abs_re_le_norm _
    rw [← dist_eq_norm] at h1
    have h2 : (z - 4).re = z.re - 4 := by
      first
        | simp
        | (rw [Complex.sub_re]; norm_num)
    rw [h2] at h1
    have h3 := (abs_le.1 (h1.trans hz')).1
    linarith
  have hz0 : z ≠ 0 := by
    rintro rfl
    norm_num at hre
  by_cases hz1 : z = 1
  · subst hz1
    exact own_phi_analyticAt_one d M
  · have h1 := own_phi_analyticAt d M hz0 hz1
      (fun ξ => own_entireL_ne_zero_of_one_le_re ξ hre)
      (fun ξ => own_entireL_ne_zero_of_one_le_re _ hre)
    refine h1.congr ?_
    filter_upwards [eventually_ne_nhds hz1] with w hw
    exact (own_phi_eq_dslope d M hd h hw).symm

/-- **AU2.** La fenêtre : pour `t` assez grand et tout `X ∈ [0, e^t]`, un `u ∈ [t, t²]` avec
`primeError d M (e^u) − X·primeError d M' (e^u) ≤ e^{−t}`. -/
theorem own_window (d : ℕ) [Fact d.Prime] (M M' : ℕ) [NeZero M] [NeZero M'] (hd : d % 8 = 7)
    (h : M.Coprime d) (h' : M'.Coprime d) :
    ∀ᶠ t : ℝ in atTop, ∀ X ∈ Set.Icc (0 : ℝ) (Real.exp t), ∃ u ∈ Set.Icc t (t ^ 2),
      primeError d M (Real.exp u) - X * primeError d M' (Real.exp u) ≤ Real.exp (-t) := by
  have hmE := own_measurable_primeError_exp d M
  have hmE' := own_measurable_primeError_exp d M'
  obtain ⟨C, hC⟩ := own_abs_primeError_exp_le d M
  obtain ⟨C', hC'⟩ := own_abs_primeError_exp_le d M'
  have hint : ∀ s : ℂ, 2 < s.re →
      dslope (fun z ↦ logDerivMean d M z / z - ((logDerivMean d M 1).re : ℂ)) 1 s =
        ∫ v in Ioi (0 : ℝ), ((primeError d M (Real.exp v) : ℝ) : ℂ) * Complex.exp ((1 - s) * (v : ℂ)) := by
    intro s hs
    have hs1 : s ≠ 1 := by
      intro h1
      rw [h1] at hs
      norm_num at hs
    rw [own_phi_eq_dslope d M hd h hs1]
    exact (own_laplace_primeError d M hd h hs).symm
  have hint' : ∀ s : ℂ, 2 < s.re →
      dslope (fun z ↦ logDerivMean d M' z / z - ((logDerivMean d M' 1).re : ℂ)) 1 s =
        ∫ v in Ioi (0 : ℝ), ((primeError d M' (Real.exp v) : ℝ) : ℂ) * Complex.exp ((1 - s) * (v : ℂ)) := by
    intro s hs
    have hs1 : s ≠ 1 := by
      intro h1
      rw [h1] at hs
      norm_num at hs
    rw [own_phi_eq_dslope d M' hd h' hs1]
    exact (own_laplace_primeError d M' hd h' hs).symm
  obtain ⟨R₁, hR₁, hR₁4, t₁, H₁⟩ := moments_of_analytic_transform hmE hC
    (own_phi_analyticOnNhd_closedBall d M hd h) hint
  obtain ⟨R₂, hR₂, hR₂4, t₂, H₂⟩ := moments_of_analytic_transform hmE' hC'
    (own_phi_analyticOnNhd_closedBall d M' hd h') hint'
  obtain ⟨R, hR, hR4, hRle1, hRle2⟩ : ∃ R : ℝ, 3 < R ∧ R < 4 ∧ R ≤ R₁ ∧ R ≤ R₂ :=
    ⟨min R₁ R₂, lt_min hR₁ hR₂, lt_of_le_of_lt (min_le_left _ _) hR₁4,
      min_le_left _ _, min_le_right _ _⟩
  have key : ∀ Ri : ℝ, R ≤ Ri → ∀ (k : ℕ) (t : ℝ), 0 ≤ t →
      (k.factorial : ℝ) * t / Ri ^ k ≤ (k.factorial : ℝ) * t / R ^ k := by
    intro Ri hRi k t ht
    have hpos : 0 < R ^ k := pow_pos (by linarith) k
    exact div_le_div_of_nonneg_left (mul_nonneg (Nat.cast_nonneg _) ht) hpos
      (pow_le_pow_left₀ (by linarith) hRi k)
  filter_upwards [eventually_ge_atTop t₁, eventually_ge_atTop t₂, eventually_ge_atTop (9 : ℝ),
    eventually_ge_atTop (99 / (Real.log R - Real.log 3))] with t a b c e
  rintro X ⟨hX0, hX⟩
  obtain ⟨hE, hI⟩ := H₁ t a
  obtain ⟨hE', hI'⟩ := H₂ t b
  have ht0 : 0 ≤ t := by linarith
  exact window_of_moments (E := fun v ↦ primeError d M (Real.exp v))
    (E' := fun v ↦ primeError d M' (Real.exp v)) hR hR4 c e hE hE'
    (fun k => (hI k).1) (fun k => (hI' k).1)
    (fun k => (hI k).2.trans (key R₁ hRle1 k t ht0))
    (fun k => (hI' k).2.trans (key R₂ hRle2 k t ht0)) hX0 hX

end RHClosure

assert_avoids RHClosure.own_phi_analyticOnNhd_closedBall : isPolar_primeError IsPolar.eventually_moment_le IsPolar.exists_window_sub_mul_le IsPolar.landau entireL_ne_zero_of_primeError_le New.grh riemannHypothesis eventually_primeError_le_rpow analyticAt_entireL entireL_ne_zero
assert_avoids RHClosure.own_window : isPolar_primeError IsPolar.eventually_moment_le IsPolar.exists_window_sub_mul_le IsPolar.landau entireL_ne_zero_of_primeError_le New.grh riemannHypothesis eventually_primeError_le_rpow analyticAt_entireL entireL_ne_zero

#print axioms RHClosure.own_phi_analyticOnNhd_closedBall
#print axioms RHClosure.own_window

audit_external RHClosure.own_window
