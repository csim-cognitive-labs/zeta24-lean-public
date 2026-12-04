import Mathlib

/-!
# E498 (AH) : le critère de Landau à sens unique, par notre propre preuve

Pré-enregistrement : `RHV6Fresh/PREENREGISTREMENT_E498_ETAPE_4_AU_RACCORD_SORTANT_20261203.md`.
La méthode (une transformée de Laplace d'une fonction positive est singulière à son abscisse de convergence) est
celle de Levent Alpöge avec Claude (paquet externe GRH, Apache 2.0) ; cette preuve-ci n'importe que Mathlib et
n'en reprend aucune ligne.

Idée. Soit `S` l'ensemble des `σ` où `v ↦ g(v) e^{-σ v}` est intégrable sur `]0,∞[`. `S` est une demi-droite
vers le haut. Si `σ_c = inf S > a`, la fonction `G` est analytique sur un disque autour de `σ_c`. On encode `g`
comme une mesure à densité et on lit l'intégrale comme une fonction génératrice des moments (Mathlib). Le
développement de Taylor de `G` en `σ₁ = σ_c + r/4` converge en `σ₂ = σ_c - r/4` ; ses termes sont les
intégrales de termes positifs ; le théorème de convergence monotone donne l'intégrabilité en `σ₂ < σ_c` :
contradiction.
-/

open MeasureTheory ProbabilityTheory Filter Topology Set

namespace RHClosure

/-- La variable aléatoire `v ↦ -|v|` : sur `]0,∞[` elle vaut `-v`, et elle est partout `≤ 0`. -/
private def negAbs (v : ℝ) : ℝ := -|v|

/-- La mesure à densité `g` sur `]0,∞[`. -/
private noncomputable def dens (g : ℝ → ℝ) : Measure ℝ :=
  (volume.restrict (Ioi (0 : ℝ))).withDensity (fun v => ENNReal.ofReal (g v))

/-- Le `n`-ième terme positif du développement de `e^{σ₂ X}` autour de `σ₁`. -/
private noncomputable def fterm (σ₁ σ₂ : ℝ) (n : ℕ) : ℝ → ℝ :=
  fun ω => ((n.factorial : ℝ))⁻¹ * (((σ₂ - σ₁) * negAbs ω) ^ n * Real.exp (σ₁ * negAbs ω))

private lemma analyticAt_real_of_complex {f : ℂ → ℂ} {t : ℝ} (h : AnalyticAt ℂ f (t : ℂ)) :
    AnalyticAt ℝ (fun s : ℝ => f (s : ℂ)) t := by
  have h1 : AnalyticAt ℝ f (t : ℂ) := h.restrictScalars
  have h2 : AnalyticAt ℝ (fun s : ℝ => (s : ℂ)) t := Complex.ofRealCLM.analyticAt t
  exact h1.comp_of_eq h2 rfl

/-- Intégrabilité de `e^{σ X}` pour la mesure à densité ⟺ intégrabilité de `g e^{-σ v}` sur `]0,∞[`. -/
private lemma integrable_dens_iff {g : ℝ → ℝ} (hg : Measurable g) (h0 : ∀ v, 0 ≤ g v) (σ : ℝ) :
    Integrable (fun v : ℝ => Real.exp (σ * negAbs v)) (dens g) ↔
      IntegrableOn (fun v => g v * Real.exp (-σ * v)) (Ioi 0) := by
  have hdens : Measurable (fun v : ℝ => ENNReal.ofReal (g v)) := ENNReal.measurable_ofReal.comp hg
  unfold dens
  rw [integrable_withDensity_iff_integrable_smul' hdens
    (Eventually.of_forall fun v => ENNReal.ofReal_lt_top)]
  unfold IntegrableOn
  refine integrable_congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
  have hv' : (0 : ℝ) < v := hv
  unfold negAbs
  rw [ENNReal.toReal_ofReal (h0 v), abs_of_pos hv', smul_eq_mul, show σ * -v = -σ * v by ring]

/-- La fonction génératrice des moments de la mesure à densité est l'intégrale de Laplace. -/
private lemma mgf_dens_eq {g : ℝ → ℝ} (hg : Measurable g) (h0 : ∀ v, 0 ≤ g v) (σ : ℝ) :
    mgf negAbs (dens g) σ = ∫ v in Ioi (0 : ℝ), g v * Real.exp (-σ * v) := by
  have hdens : Measurable (fun v : ℝ => ENNReal.ofReal (g v)) := ENNReal.measurable_ofReal.comp hg
  unfold mgf dens
  rw [integral_withDensity_eq_integral_toReal_smul hdens
    (Eventually.of_forall fun v => ENNReal.ofReal_lt_top)]
  refine setIntegral_congr_fun measurableSet_Ioi fun v hv => ?_
  have hv' : (0 : ℝ) < v := hv
  simp only [negAbs, ENNReal.toReal_ofReal (h0 v), abs_of_pos hv', smul_eq_mul]
  rw [show σ * -v = -σ * v by ring]

end RHClosure

