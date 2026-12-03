import Mathlib

/-!
# E499 (AI) : le critère de Landau à sens unique, par notre propre preuve (reprise)

Pré-enregistrement : `RHV6Fresh/PREENREGISTREMENT_E499_CRITERE_DE_LANDAU_PAR_NOTRE_PREUVE_20261203.md`.
Reprise E499 de l'énoncé retiré d'E498 (`StepAH`, `landau_one_sided`). Le critère de Landau (une transformée de
Laplace d'une fonction positive est singulière à son abscisse de convergence) est l'étape 4 de la méthode de
Levent Alpöge avec Claude. Preuve propre : `import Mathlib` seul, aucun fichier du paquet externe.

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
private def negAbsI (v : ℝ) : ℝ := -|v|

/-- La mesure à densité `g` sur `]0,∞[`. -/
private noncomputable def densI (g : ℝ → ℝ) : Measure ℝ :=
  (volume.restrict (Ioi (0 : ℝ))).withDensity (fun v => ENNReal.ofReal (g v))

/-- Le `n`-ième terme positif du développement de `e^{σ₂ X}` autour de `σ₁`. -/
private noncomputable def ftermI (σ₁ σ₂ : ℝ) (n : ℕ) : ℝ → ℝ :=
  fun ω => ((n.factorial : ℝ))⁻¹ * (((σ₂ - σ₁) * negAbsI ω) ^ n * Real.exp (σ₁ * negAbsI ω))

private lemma analyticAt_real_of_complexI {f : ℂ → ℂ} {t : ℝ} (h : AnalyticAt ℂ f (t : ℂ)) :
    AnalyticAt ℝ (fun s : ℝ => f (s : ℂ)) t := by
  have h1 : AnalyticAt ℝ f (t : ℂ) := h.restrictScalars
  have h2 : AnalyticAt ℝ (fun s : ℝ => (s : ℂ)) t := Complex.ofRealCLM.analyticAt t
  exact h1.comp_of_eq h2 rfl

/-- Intégrabilité de `e^{σ X}` pour la mesure à densité ⟺ intégrabilité de `g e^{-σ v}` sur `]0,∞[`. -/
private lemma integrable_dens_iffI {g : ℝ → ℝ} (hg : Measurable g) (h0 : ∀ v, 0 ≤ g v) (σ : ℝ) :
    Integrable (fun v : ℝ => Real.exp (σ * negAbsI v)) (densI g) ↔
      IntegrableOn (fun v => g v * Real.exp (-σ * v)) (Ioi 0) := by
  have hdens : Measurable (fun v : ℝ => ENNReal.ofReal (g v)) := ENNReal.measurable_ofReal.comp hg
  unfold densI
  rw [integrable_withDensity_iff_integrable_smul' hdens
    (Eventually.of_forall fun v => ENNReal.ofReal_lt_top)]
  unfold IntegrableOn
  refine integrable_congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
  have hv' : (0 : ℝ) < v := hv
  unfold negAbsI
  rw [ENNReal.toReal_ofReal (h0 v), abs_of_pos hv', smul_eq_mul, show σ * -v = -σ * v by ring]

/-- La fonction génératrice des moments de la mesure à densité est l'intégrale de Laplace. -/
private lemma mgf_dens_eqI {g : ℝ → ℝ} (hg : Measurable g) (h0 : ∀ v, 0 ≤ g v) (σ : ℝ) :
    mgf negAbsI (densI g) σ = ∫ v in Ioi (0 : ℝ), g v * Real.exp (-σ * v) := by
  have hdens : Measurable (fun v : ℝ => ENNReal.ofReal (g v)) := ENNReal.measurable_ofReal.comp hg
  unfold mgf densI
  rw [integral_withDensity_eq_integral_toReal_smul hdens
    (Eventually.of_forall fun v => ENNReal.ofReal_lt_top)]
  refine setIntegral_congr_fun measurableSet_Ioi fun v hv => ?_
  have hv' : (0 : ℝ) < v := hv
  simp only [negAbsI, ENNReal.toReal_ofReal (h0 v), abs_of_pos hv', smul_eq_mul]
  rw [show σ * -v = -σ * v by ring]

/-- **AI1.** Critère de Landau à sens unique. Si `g ≥ 0` est mesurable, si `∫ g e^{-σ v}` converge pour
`σ > c`, et si sa somme se prolonge en une fonction `G` analytique en tout réel `σ > a`, alors l'intégrale
converge pour tout `σ > a`. -/
theorem landau_one_sided_own {g : ℝ → ℝ} (hg : Measurable g) (h0 : ∀ v, 0 ≤ g v) {a c : ℝ} (hac : a ≤ c)
    (hint : ∀ σ : ℝ, c < σ → MeasureTheory.IntegrableOn (fun v ↦ g v * Real.exp (-σ * v)) (Set.Ioi 0))
    {G : ℂ → ℂ} (hG : ∀ σ : ℝ, a < σ → AnalyticAt ℂ G (σ : ℂ))
    (heq : ∀ σ : ℝ, c < σ →
      G (σ : ℂ) = ((∫ v in Set.Ioi 0, g v * Real.exp (-σ * v) : ℝ) : ℂ)) :
    ∀ σ : ℝ, a < σ → MeasureTheory.IntegrableOn (fun v ↦ g v * Real.exp (-σ * v)) (Set.Ioi 0) := by
  -- l'ensemble `S` des abscisses de convergence
  obtain ⟨S, hS⟩ : ∃ S : Set ℝ, ∀ σ, σ ∈ S ↔
      IntegrableOn (fun v => g v * Real.exp (-σ * v)) (Ioi 0) :=
    ⟨{σ | IntegrableOn (fun v => g v * Real.exp (-σ * v)) (Ioi 0)}, fun σ => Iff.rfl⟩
  have hmeas : ∀ σ : ℝ, Measurable (fun v : ℝ => g v * Real.exp (-σ * v)) := fun σ => by
    first
      | fun_prop
      | exact hg.mul (Real.measurable_exp.comp (measurable_const.mul measurable_id))
  have hmono : ∀ s ∈ S, ∀ τ : ℝ, s ≤ τ → τ ∈ S := by
    intro s hs τ hsτ
    refine (hS τ).2 ?_
    have hs' := (hS s).1 hs
    refine Integrable.mono' hs' (hmeas τ).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
    have hv' : (0 : ℝ) < v := hv
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (h0 v) (Real.exp_nonneg _))]
    have hsv : s * v ≤ τ * v := mul_le_mul_of_nonneg_right hsτ hv'.le
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith)) (h0 v)
  by_contra hcon
  obtain ⟨σ₀, haσ₀, hσ₀⟩ : ∃ σ₀ : ℝ, a < σ₀ ∧
      ¬ IntegrableOn (fun v => g v * Real.exp (-σ₀ * v)) (Ioi 0) := by
    by_contra h'
    apply hcon
    intro σ hσ
    by_contra hn
    exact h' ⟨σ, hσ, hn⟩
  have hne : S.Nonempty := ⟨c + 1, (hS _).2 (hint _ (by linarith))⟩
  have hlow : ∀ s ∈ S, σ₀ < s := by
    intro s hs
    by_contra h
    exact hσ₀ ((hS σ₀).1 (hmono s hs σ₀ (not_lt.1 h)))
  have hbdd : BddBelow S := ⟨σ₀, fun s hs => (hlow s hs).le⟩
  obtain ⟨σc, hσc⟩ : ∃ σc : ℝ, σc = sInf S := ⟨_, rfl⟩
  have hσc_ge : σ₀ ≤ σc := by
    rw [hσc]; exact le_csInf hne (fun s hs => (hlow s hs).le)
  have haσc : a < σc := lt_of_lt_of_le haσ₀ hσc_ge
  have hIoi : ∀ σ : ℝ, σc < σ → σ ∈ S := by
    intro σ hσ
    rw [hσc] at hσ
    obtain ⟨s, hs, hlt⟩ := exists_lt_of_csInf_lt hne hσ
    exact hmono s hs σ hlt.le
  -- l'encodage probabiliste
  have hI : ∀ σ : ℝ, σ ∈ integrableExpSet negAbsI (densI g) ↔ σ ∈ S :=
    fun σ => (integrable_dens_iffI hg h0 σ).trans (hS σ).symm
  have hsub : Ioi σc ⊆ interior (integrableExpSet negAbsI (densI g)) :=
    interior_maximal (fun σ hσ => (hI σ).2 (hIoi σ hσ)) isOpen_Ioi
  have hFan : ∀ z : ℂ, σc < z.re → AnalyticAt ℂ (complexMGF negAbsI (densI g)) z :=
    fun z hz => analyticAt_complexMGF (hsub hz)
  -- identification réelle : G = complexMGF sur ]σc, ∞[
  have hGF : ∀ t : ℝ, c < t → G (t : ℂ) = complexMGF negAbsI (densI g) (t : ℂ) := by
    intro t ht
    rw [heq t ht, complexMGF_ofReal, mgf_dens_eqI hg h0 t]
  have hfan : AnalyticOnNhd ℝ (fun t : ℝ => G (t : ℂ)) (Ioi σc) :=
    fun t ht => analyticAt_real_of_complexI (hG t (lt_trans haσc (Set.mem_Ioi.1 ht)))
  have hhan : AnalyticOnNhd ℝ (fun t : ℝ => complexMGF negAbsI (densI g) (t : ℂ)) (Ioi σc) :=
    fun t ht => analyticAt_real_of_complexI
      (hFan (t : ℂ) (by rw [Complex.ofReal_re]; exact Set.mem_Ioi.1 ht))
  have hz₀ : max σc c + 1 ∈ Ioi σc :=
    Set.mem_Ioi.2 (lt_of_le_of_lt (le_max_left σc c) (lt_add_one _))
  have hfreq0 : ∃ᶠ t in 𝓝[≠] (max σc c + 1),
      (fun t : ℝ => G (t : ℂ)) t = (fun t : ℝ => complexMGF negAbsI (densI g) (t : ℂ)) t := by
    have hev : ∀ᶠ t in 𝓝 (max σc c + 1),
        (fun t : ℝ => G (t : ℂ)) t = (fun t : ℝ => complexMGF negAbsI (densI g) (t : ℂ)) t := by
      filter_upwards [Ioi_mem_nhds (show c < max σc c + 1 from
        lt_of_le_of_lt (le_max_right _ _) (lt_add_one _))] with t ht using hGF t ht
    exact (eventually_nhdsWithin_of_eventually_nhds hev).frequently
  have hEq := hfan.eqOn_of_preconnected_of_frequently_eq hhan isPreconnected_Ioi hz₀ hfreq0
  -- un disque d'analyticité autour de σc
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.1 (hG σc haσc).eventually_analyticAt
  obtain ⟨σ₁, hσ₁⟩ : ∃ s : ℝ, s = σc + r / 4 := ⟨_, rfl⟩
  obtain ⟨σ₂, hσ₂⟩ : ∃ s : ℝ, s = σc - r / 4 := ⟨_, rfl⟩
  have hd1 : dist (σ₁ : ℂ) (σc : ℂ) = r / 4 := by
    rw [dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, hσ₁,
      abs_of_nonneg (by linarith : (0 : ℝ) ≤ σc + r / 4 - σc)]
    ring
  have hballsub : Metric.ball (σ₁ : ℂ) (3 * r / 4) ⊆ Metric.ball (σc : ℂ) r := by
    intro z hz
    rw [Metric.mem_ball] at hz ⊢
    calc dist z (σc : ℂ) ≤ dist z (σ₁ : ℂ) + dist (σ₁ : ℂ) (σc : ℂ) := dist_triangle _ _ _
      _ < 3 * r / 4 + r / 4 := by rw [hd1]; linarith
      _ = r := by ring
  have hdiff : DifferentiableOn ℂ G (Metric.ball (σ₁ : ℂ) (3 * r / 4)) :=
    fun z hz => (hball z (hballsub hz)).differentiableAt.differentiableWithinAt
  have hσ₂mem : (σ₂ : ℂ) ∈ Metric.ball (σ₁ : ℂ) (3 * r / 4) := by
    rw [Metric.mem_ball, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, hσ₁,
      hσ₂, abs_of_nonpos (by linarith : σc - r / 4 - (σc + r / 4) ≤ 0)]
    linarith
  have hT := Complex.hasSum_taylorSeries_on_ball hdiff hσ₂mem
  -- égalité de G et de complexMGF au voisinage complexe de σ₁
  have hσ₁int' : σ₁ ∈ interior (integrableExpSet negAbsI (densI g)) :=
    hsub (show σc < σ₁ by rw [hσ₁]; linarith)
  have hσ₁int : (σ₁ : ℂ).re ∈ interior (integrableExpSet negAbsI (densI g)) := by
    rw [Complex.ofReal_re]; exact hσ₁int'
  have hEv : G =ᶠ[𝓝 (σ₁ : ℂ)] complexMGF negAbsI (densI g) := by
    have hA1 : AnalyticAt ℂ G (σ₁ : ℂ) := hball _ (by rw [Metric.mem_ball, hd1]; linarith)
    have hA2 : AnalyticAt ℂ (complexMGF negAbsI (densI g)) (σ₁ : ℂ) := analyticAt_complexMGF hσ₁int
    rw [Filter.EventuallyEq, ← hA1.frequently_eq_iff_eventually_eq hA2]
    have hseq : Tendsto (fun n : ℕ => ((σ₁ + 1 / ((n : ℝ) + 1) : ℝ) : ℂ)) atTop (𝓝[≠] (σ₁ : ℂ)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun n => ?_⟩
      · have h1 : Tendsto (fun n : ℕ => σ₁ + 1 / ((n : ℝ) + 1)) atTop (𝓝 (σ₁ + 0)) :=
          tendsto_const_nhds.add tendsto_one_div_add_atTop_nhds_zero_nat
        rw [add_zero] at h1
        exact (Complex.continuous_ofReal.tendsto σ₁).comp h1
      · simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
        intro h
        have h' := Complex.ofReal_injective h
        have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
        linarith
    refine hseq.frequently (Filter.Eventually.frequently (Eventually.of_forall fun n => ?_))
    have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    exact hEq (show σ₁ + 1 / ((n : ℝ) + 1) ∈ Ioi σc from by
      show σc < _
      linarith)
  -- les coefficients de Taylor sont des intégrales réelles
  have hcoef : ∀ n : ℕ, iteratedDeriv n G (σ₁ : ℂ) =
      ((∫ ω, negAbsI ω ^ n * Real.exp (σ₁ * negAbsI ω) ∂(densI g) : ℝ) : ℂ) := by
    intro n
    rw [Filter.EventuallyEq.iteratedDeriv_eq n hEv, iteratedDeriv_complexMGF hσ₁int n,
      ← integral_complex_ofReal]
    refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
    push_cast
    try rfl
  have hterm : ∀ n : ℕ, ((n.factorial : ℂ))⁻¹ • ((σ₂ : ℂ) - (σ₁ : ℂ)) ^ n • iteratedDeriv n G (σ₁ : ℂ) =
      ((∫ ω, ftermI σ₁ σ₂ n ω ∂(densI g) : ℝ) : ℂ) := by
    intro n
    rw [hcoef n]
    have e : ∫ ω, ftermI σ₁ σ₂ n ω ∂(densI g) = (((n.factorial : ℝ))⁻¹ * (σ₂ - σ₁) ^ n) *
        ∫ ω, negAbsI ω ^ n * Real.exp (σ₁ * negAbsI ω) ∂(densI g) := by
      rw [← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
      simp only [ftermI, mul_pow]
      ring
    rw [e]
    push_cast
    simp only [smul_eq_mul]
    ring
  have hfun : (fun n : ℕ => ((n.factorial : ℂ))⁻¹ • ((σ₂ : ℂ) - (σ₁ : ℂ)) ^ n •
      iteratedDeriv n G (σ₁ : ℂ)) = fun n : ℕ => ((∫ ω, ftermI σ₁ σ₂ n ω ∂(densI g) : ℝ) : ℂ) :=
    funext hterm
  have hSum : HasSum (fun n : ℕ => ((∫ ω, ftermI σ₁ σ₂ n ω ∂(densI g) : ℝ) : ℂ)) (G (σ₂ : ℂ)) := by
    rw [← hfun]; exact hT
  have hsumR : Summable (fun n : ℕ => ∫ ω, ftermI σ₁ σ₂ n ω ∂(densI g)) :=
    Complex.summable_ofReal.1 hSum.summable
  -- positivité, série ponctuelle, intégrabilité des termes
  have hd : σ₂ - σ₁ = -(r / 2) := by rw [hσ₁, hσ₂]; ring
  have hfn : ∀ n ω, 0 ≤ ftermI σ₁ σ₂ n ω := by
    intro n ω
    have hnn : 0 ≤ (σ₂ - σ₁) * negAbsI ω := by
      unfold negAbsI
      rw [hd, neg_mul_neg]
      exact mul_nonneg (by linarith) (abs_nonneg ω)
    simp only [ftermI]
    exact mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg _))
      (mul_nonneg (pow_nonneg hnn n) (Real.exp_nonneg _))
  have hpt : ∀ ω, HasSum (fun n => ftermI σ₁ σ₂ n ω) (Real.exp (σ₂ * negAbsI ω)) := by
    intro ω
    have h : HasSum (fun n : ℕ => ((σ₂ - σ₁) * negAbsI ω) ^ n / (n.factorial : ℝ))
        (Real.exp ((σ₂ - σ₁) * negAbsI ω)) := by
      rw [Real.exp_eq_exp_ℝ]
      exact NormedSpace.expSeries_div_hasSum_exp _
    have h2 := h.mul_right (Real.exp (σ₁ * negAbsI ω))
    convert h2 using 1
    · funext n
      simp only [ftermI]
      ring
    · rw [← Real.exp_add]
      congr 1
      ring
  have hc0 : Continuous negAbsI := continuous_abs.neg
  have hFm : ∀ n, Measurable (ftermI σ₁ σ₂ n) := by
    intro n
    have : Continuous (ftermI σ₁ σ₂ n) := by
      unfold ftermI
      first
        | fun_prop
        | exact continuous_const.mul (((continuous_const.mul hc0).pow n).mul
            (Real.continuous_exp.comp (continuous_const.mul hc0)))
    exact this.measurable
  have hFint : ∀ n, Integrable (ftermI σ₁ σ₂ n) (densI g) := by
    intro n
    have h1 := integrable_pow_mul_exp_of_mem_interior_integrableExpSet hσ₁int' n
    refine (h1.const_mul (((n.factorial : ℝ))⁻¹ * (σ₂ - σ₁) ^ n)).congr
      (Eventually.of_forall fun ω => ?_)
    simp only [ftermI, mul_pow]
    ring
  have hnn' : ∀ n, 0 ≤ᵐ[densI g] ftermI σ₁ σ₂ n := fun n => Eventually.of_forall fun ω => hfn n ω
  -- convergence monotone (Tonelli) : e^{σ₂ X} est intégrable
  have hlint : ∫⁻ ω, ENNReal.ofReal (Real.exp (σ₂ * negAbsI ω)) ∂(densI g) =
      ∑' n, ENNReal.ofReal (∫ ω, ftermI σ₁ σ₂ n ω ∂(densI g)) := by
    calc ∫⁻ ω, ENNReal.ofReal (Real.exp (σ₂ * negAbsI ω)) ∂(densI g)
        = ∫⁻ ω, ∑' n, ENNReal.ofReal (ftermI σ₁ σ₂ n ω) ∂(densI g) := by
          refine lintegral_congr fun ω => ?_
          rw [← (hpt ω).tsum_eq, ENNReal.ofReal_tsum_of_nonneg (fun n => hfn n ω) (hpt ω).summable]
      _ = ∑' n, ∫⁻ ω, ENNReal.ofReal (ftermI σ₁ σ₂ n ω) ∂(densI g) :=
          lintegral_tsum fun n => (ENNReal.measurable_ofReal.comp (hFm n)).aemeasurable
      _ = ∑' n, ENNReal.ofReal (∫ ω, ftermI σ₁ σ₂ n ω ∂(densI g)) := by
          refine tsum_congr fun n => ?_
          rw [ofReal_integral_eq_lintegral_ofReal (hFint n) (hnn' n)]
  have hfin : ∑' n, ENNReal.ofReal (∫ ω, ftermI σ₁ σ₂ n ω ∂(densI g)) =
      ENNReal.ofReal (∑' n, ∫ ω, ftermI σ₁ σ₂ n ω ∂(densI g)) :=
    (ENNReal.ofReal_tsum_of_nonneg (fun n => integral_nonneg fun ω => hfn n ω) hsumR).symm
  have hlt : ∫⁻ ω, ENNReal.ofReal (Real.exp (σ₂ * negAbsI ω)) ∂(densI g) < ⊤ := by
    rw [hlint, hfin]
    exact ENNReal.ofReal_lt_top
  have hexpint : Integrable (fun ω => Real.exp (σ₂ * negAbsI ω)) (densI g) :=
    And.intro (Real.continuous_exp.comp (continuous_const.mul hc0)).aestronglyMeasurable
      ((hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun ω => Real.exp_nonneg _)).2 hlt)
  -- contradiction : σ₂ ∈ S mais σ₂ < inf S
  have hσ₂S : σ₂ ∈ S := (hI σ₂).1 hexpint
  have hle : σc ≤ σ₂ := by
    rw [hσc]; exact csInf_le hbdd hσ₂S
  linarith

end RHClosure

#print axioms RHClosure.landau_one_sided_own
