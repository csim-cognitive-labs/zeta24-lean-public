import Mathlib
import Bridge.StepAI

/-!
# E500 (AO) : critère de Landau sans pôle, hypothèse d'analyticité restreinte aux points réels (copie de `StepAJ`, addendum du pré-enregistrement), sur `landau_one_sided_own` (E499).
Méthode de Landau (celle qu'emploient Levent Alpöge et Claude) ; aucun fichier de leur paquet n'est importé.
-/

open MeasureTheory ProbabilityTheory Filter Topology Set

namespace RHClosure

/-- Variable aléatoire `v ↦ -|v|` (copie de l'auxiliaire privé d'E499). -/
private def negAbsJ (v : ℝ) : ℝ := -|v|

/-- Mesure à densité `g` sur `]0,∞[` (copie de l'auxiliaire privé d'E499). -/
private noncomputable def densJ (g : ℝ → ℝ) : Measure ℝ :=
  (volume.restrict (Ioi (0 : ℝ))).withDensity (fun v => ENNReal.ofReal (g v))

/-- La transformée de Laplace complexe de `g` sur `]0,∞[`. -/
private noncomputable def lapJ (g : ℝ → ℝ) (z : ℂ) : ℂ :=
  ∫ v in Ioi (0 : ℝ), (g v : ℂ) * Complex.exp (-z * v)

private lemma integrable_dens_iffJ {g : ℝ → ℝ} (hg : Measurable g) (h0 : ∀ v, 0 ≤ g v) (σ : ℝ) :
    Integrable (fun v : ℝ => Real.exp (σ * negAbsJ v)) (densJ g) ↔
      IntegrableOn (fun v => g v * Real.exp (-σ * v)) (Ioi 0) := by
  have hdens : Measurable (fun v : ℝ => ENNReal.ofReal (g v)) := ENNReal.measurable_ofReal.comp hg
  unfold densJ
  rw [integrable_withDensity_iff_integrable_smul' hdens
    (Eventually.of_forall fun v => ENNReal.ofReal_lt_top)]
  unfold IntegrableOn
  refine integrable_congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
  have hv' : (0 : ℝ) < v := hv
  unfold negAbsJ
  rw [ENNReal.toReal_ofReal (h0 v), abs_of_pos hv', smul_eq_mul, show σ * -v = -σ * v by ring]

/-- La fonction génératrice des moments complexe de la mesure à densité est `lapJ`. -/
private lemma complexMGF_dens_eqJ {g : ℝ → ℝ} (hg : Measurable g) (h0 : ∀ v, 0 ≤ g v) (w : ℂ) :
    complexMGF negAbsJ (densJ g) w = lapJ g w := by
  have hdens : Measurable (fun v : ℝ => ENNReal.ofReal (g v)) := ENNReal.measurable_ofReal.comp hg
  unfold complexMGF densJ lapJ
  rw [integral_withDensity_eq_integral_toReal_smul hdens
    (Eventually.of_forall fun v => ENNReal.ofReal_lt_top)]
  refine setIntegral_congr_fun measurableSet_Ioi fun v hv => ?_
  have hv' : (0 : ℝ) < v := hv
  have h1 : ((negAbsJ v : ℝ) : ℂ) = -(v : ℂ) := by
    unfold negAbsJ
    rw [abs_of_pos hv', Complex.ofReal_neg]
  have e : w * -(v : ℂ) = -w * (v : ℂ) := by ring
  show (ENNReal.ofReal (g v)).toReal • Complex.exp (w * ((negAbsJ v : ℝ) : ℂ)) =
    (g v : ℂ) * Complex.exp (-w * (v : ℂ))
  rw [ENNReal.toReal_ofReal (h0 v), Complex.real_smul, h1, e]

/-- `lapJ` en un point réel : l'intégrale réelle, vue dans `ℂ`. -/
private lemma lapJ_ofReal (g : ℝ → ℝ) (σ : ℝ) :
    lapJ g (σ : ℂ) = ((∫ v in Ioi (0 : ℝ), g v * Real.exp (-σ * v) : ℝ) : ℂ) := by
  unfold lapJ
  rw [← integral_complex_ofReal]
  refine integral_congr_ae (Eventually.of_forall fun v => ?_)
  push_cast
  try rfl

/-- Si l'intégrale converge pour tout réel `σ > A`, `lapJ g` est analytique sur `Re w > A`. -/
private lemma analyticAt_lapJ {g : ℝ → ℝ} (hg : Measurable g) (h0 : ∀ v, 0 ≤ g v) {A : ℝ}
    (hA : ∀ σ : ℝ, A < σ → IntegrableOn (fun v => g v * Real.exp (-σ * v)) (Ioi 0))
    (w : ℂ) (hw : A < w.re) : AnalyticAt ℂ (lapJ g) w := by
  have hI : ∀ σ : ℝ, σ ∈ integrableExpSet negAbsJ (densJ g) ↔
      IntegrableOn (fun v => g v * Real.exp (-σ * v)) (Ioi 0) :=
    fun σ => integrable_dens_iffJ hg h0 σ
  have hsub : Ioi A ⊆ interior (integrableExpSet negAbsJ (densJ g)) :=
    interior_maximal (fun σ hσ => (hI σ).2 (hA σ hσ)) isOpen_Ioi
  have hF : AnalyticAt ℂ (complexMGF negAbsJ (densJ g)) w := analyticAt_complexMGF (hsub hw)
  have hfe : lapJ g = complexMGF negAbsJ (densJ g) :=
    funext fun z => (complexMGF_dens_eqJ hg h0 z).symm
  rw [hfe]
  exact hF

/-- Le demi-plan `Re w > c` est ouvert. -/
private lemma isOpen_reGtJ (c : ℝ) : IsOpen {w : ℂ | c < w.re} :=
  isOpen_lt continuous_const Complex.continuous_re

/-- Si `G` est (sur un voisinage épointé) égale à `H` continue en `w`, la limite du résidu est nulle. -/
private lemma res_zero_of_eventuallyEqJ {G H r : ℂ → ℂ} {w : ℂ}
    (hres : Tendsto (fun z : ℂ => (z - w) * G z) (𝓝[≠] w) (𝓝 (r w)))
    (hH : ContinuousAt H w) (hGH : ∀ᶠ z in 𝓝[≠] w, G z = H z) : r w = 0 := by
  have hc : ContinuousAt (fun z : ℂ => (z - w) * H z) w :=
    (continuousAt_id.sub continuousAt_const).mul hH
  have h1 : Tendsto (fun z : ℂ => (z - w) * H z) (𝓝[≠] w) (𝓝 ((w - w) * H w)) :=
    hc.tendsto.mono_left nhdsWithin_le_nhds
  have h2 : Tendsto (fun z : ℂ => (z - w) * G z) (𝓝[≠] w) (𝓝 ((w - w) * H w)) :=
    h1.congr' (hGH.mono fun z hz => by
      show (z - w) * H z = (z - w) * G z
      rw [hz])
  have h3 := tendsto_nhds_unique hres h2
  rw [h3, sub_self, zero_mul]

/-- Deux fonctions continues en `w`, égales sur un voisinage épointé, ont la même valeur en `w`. -/
private lemma eq_at_of_eventuallyEqJ {F H : ℂ → ℂ} {w : ℂ} (hF : ContinuousAt F w)
    (hH : ContinuousAt H w) (hFH : ∀ᶠ z in 𝓝[≠] w, F z = H z) : F w = H w := by
  have h1 : Tendsto F (𝓝[≠] w) (𝓝 (F w)) := hF.tendsto.mono_left nhdsWithin_le_nhds
  have h2 : Tendsto H (𝓝[≠] w) (𝓝 (H w)) := hH.tendsto.mono_left nhdsWithin_le_nhds
  have h3 : Tendsto F (𝓝[≠] w) (𝓝 (H w)) := h2.congr' (hFH.mono fun z hz => hz.symm)
  exact tendsto_nhds_unique h1 h3

/-- Principe d'identité méromorphe sur le demi-plan `Re w > A`. -/
private lemma ident_principleJ {F₁ F₂ : ℂ → ℂ} {A c : ℝ} (hAc : A ≤ c)
    (h1 : ∀ w : ℂ, A < w.re → MeromorphicAt F₁ w) (h2 : ∀ w : ℂ, A < w.re → MeromorphicAt F₂ w)
    (heq : ∀ w : ℂ, c < w.re → F₁ w = F₂ w) :
    ∀ w : ℂ, A < w.re → ∀ᶠ z in 𝓝[≠] w, F₁ z = F₂ z := by
  intro w hw
  have hmero : MeromorphicOn (F₁ - F₂) {w : ℂ | A < w.re} :=
    fun x hx => (h1 x hx).sub (h2 x hx)
  have hpre : IsPreconnected {w : ℂ | A < w.re} := (convex_halfSpace_re_gt A).isPreconnected
  obtain ⟨x, hxc⟩ : ∃ x : ℂ, c < x.re :=
    ⟨((c + 1 : ℝ) : ℂ), by rw [Complex.ofReal_re]; linarith⟩
  have hxU : x ∈ {w : ℂ | A < w.re} := show A < x.re from lt_of_le_of_lt hAc hxc
  have hwU : w ∈ {w : ℂ | A < w.re} := show A < w.re from hw
  have hev : ∀ᶠ z in 𝓝 x, (F₁ - F₂) z = 0 := by
    have hmem : ∀ᶠ z in 𝓝 x, z ∈ {w : ℂ | c < w.re} :=
      (isOpen_reGtJ c).eventually_mem (show x ∈ {w : ℂ | c < w.re} from hxc)
    refine hmem.mono fun z hz => ?_
    have hz' : c < z.re := hz
    have h3 : F₁ z - F₂ z = 0 := by rw [heq z hz']; exact sub_self _
    exact h3
  have hx_top : meromorphicOrderAt (F₁ - F₂) x = ⊤ :=
    meromorphicOrderAt_eq_top_iff.2 (eventually_nhdsWithin_of_eventually_nhds hev)
  by_contra hcon
  have hw_ne : meromorphicOrderAt (F₁ - F₂) w ≠ ⊤ := by
    intro htop
    apply hcon
    have h4 := meromorphicOrderAt_eq_top_iff.1 htop
    refine h4.mono fun z hz => ?_
    have hz' : F₁ z - F₂ z = 0 := hz
    exact sub_eq_zero.1 hz'
  have hx_ne : meromorphicOrderAt (F₁ - F₂) x ≠ ⊤ :=
    hmero.meromorphicOrderAt_ne_top_of_isPreconnected hpre hwU hxU hw_ne
  exact hx_ne hx_top

/-- Étape de Landau : si `r τ = 0` pour tout réel `τ > A`, l'intégrale converge pour tout réel `σ > A`
et `G = lapJ g` sur un voisinage épointé de tout `w` avec `Re w > A`. -/
private lemma landau_stepJ {g : ℝ → ℝ} (hg : Measurable g) (h0 : ∀ v, 0 ≤ g v) {a c : ℝ}
    (hint : ∀ σ : ℝ, c < σ → IntegrableOn (fun v => g v * Real.exp (-σ * v)) (Ioi 0))
    {G r : ℂ → ℂ}
    (hmero : ∀ w : ℂ, a < w.re → MeromorphicAt G w)
    (heq : ∀ w : ℂ, c < w.re → G w = lapJ g w)
    (han : ∀ σ : ℝ, a < σ → r (σ : ℂ) = 0 → AnalyticAt ℂ G (σ : ℂ))
    {A : ℝ} (haA : a ≤ A) (hAc : A ≤ c) (hr0 : ∀ τ : ℝ, A < τ → r (τ : ℂ) = 0) :
    (∀ σ : ℝ, A < σ → IntegrableOn (fun v => g v * Real.exp (-σ * v)) (Ioi 0)) ∧
    (∀ w : ℂ, A < w.re → ∀ᶠ z in 𝓝[≠] w, G z = lapJ g z) := by
  have hG : ∀ σ : ℝ, A < σ → AnalyticAt ℂ G (σ : ℂ) := by
    intro σ hσ
    have hre : a < ((σ : ℂ)).re := by
      rw [Complex.ofReal_re]
      exact lt_of_le_of_lt haA hσ
    exact han σ (lt_of_le_of_lt haA hσ) (hr0 σ hσ)
  have heqR : ∀ σ : ℝ, c < σ →
      G (σ : ℂ) = ((∫ v in Ioi (0 : ℝ), g v * Real.exp (-σ * v) : ℝ) : ℂ) := by
    intro σ hσ
    have hre : c < ((σ : ℂ)).re := by
      rw [Complex.ofReal_re]
      exact hσ
    rw [heq (σ : ℂ) hre, lapJ_ofReal]
  have hI := landau_one_sided_own hg h0 hAc hint hG heqR
  refine ⟨hI, ?_⟩
  exact ident_principleJ hAc (fun w hw => hmero w (lt_of_le_of_lt haA hw))
    (fun w hw => (analyticAt_lapJ hg h0 hI w hw).meromorphicAt) heq

/-- **AJ1.** Critère de Landau sans pôle : si `G` est méromorphe sur `Re w > a`, égale à la transformée de
Laplace d'une fonction positive pour `Re w > c`, de résidu `r w` de partie réelle `≤ 0` aux points réels,
et analytique là où le résidu est nul, alors le résidu est nul partout sur `Re w > a`. -/
theorem landau_no_pole_own_real {g : ℝ → ℝ} (hg : Measurable g) (h0 : ∀ v, 0 ≤ g v) {a c : ℝ} (hac : a ≤ c)
    (hint : ∀ σ : ℝ, c < σ → MeasureTheory.IntegrableOn (fun v ↦ g v * Real.exp (-σ * v)) (Set.Ioi 0))
    {G r : ℂ → ℂ}
    (hmero : ∀ w : ℂ, a < w.re → MeromorphicAt G w)
    (heq : ∀ w : ℂ, c < w.re → G w = ∫ v in Set.Ioi 0, (g v : ℂ) * Complex.exp (-w * v))
    (hres : ∀ w : ℂ, a < w.re →
      Filter.Tendsto (fun z ↦ (z - w) * G z) (nhdsWithin w {w}ᶜ) (nhds (r w)))
    (han : ∀ σ : ℝ, a < σ → r (σ : ℂ) = 0 → AnalyticAt ℂ G (σ : ℂ))
    (hsign : ∀ σ : ℝ, a < σ → (r (σ : ℂ)).re ≤ 0) :
    ∀ w : ℂ, a < w.re → r w = 0 := by
  have heq' : ∀ w : ℂ, c < w.re → G w = lapJ g w := heq
  -- étape 1 : le résidu est nul là où l'intégrale converge
  have hr_c : ∀ τ : ℝ, c < τ → r (τ : ℂ) = 0 := by
    intro τ hτ
    have hre : c < ((τ : ℂ)).re := by
      rw [Complex.ofReal_re]
      exact hτ
    have hmem : ∀ᶠ z in 𝓝 (τ : ℂ), z ∈ {w : ℂ | c < w.re} :=
      (isOpen_reGtJ c).eventually_mem (show (τ : ℂ) ∈ {w : ℂ | c < w.re} from hre)
    have hev : ∀ᶠ z in 𝓝[≠] (τ : ℂ), G z = lapJ g z :=
      eventually_nhdsWithin_of_eventually_nhds (hmem.mono fun z hz => heq' z hz)
    exact res_zero_of_eventuallyEqJ (hres (τ : ℂ) (lt_of_le_of_lt hac hre))
      (analyticAt_lapJ hg h0 hint (τ : ℂ) hre).continuousAt hev
  -- l'ensemble `Z` des seuils au-dessus desquels le résidu est nul
  obtain ⟨Z, hZ⟩ : ∃ Z : Set ℝ, ∀ s, s ∈ Z ↔ (a ≤ s ∧ ∀ τ : ℝ, s < τ → r (τ : ℂ) = 0) :=
    ⟨{s | a ≤ s ∧ ∀ τ : ℝ, s < τ → r (τ : ℂ) = 0}, fun s => Iff.rfl⟩
  have hcZ : c ∈ Z := (hZ c).2 ⟨hac, hr_c⟩
  have hZne : Z.Nonempty := ⟨c, hcZ⟩
  have hbdd : BddBelow Z := ⟨a, fun s hs => ((hZ s).1 hs).1⟩
  obtain ⟨σ₀, hσ₀⟩ : ∃ s : ℝ, s = sInf Z := ⟨_, rfl⟩
  have hσ₀a : a ≤ σ₀ := by
    rw [hσ₀]
    exact le_csInf hZne (fun s hs => ((hZ s).1 hs).1)
  have hσ₀c : σ₀ ≤ c := by
    rw [hσ₀]
    exact csInf_le hbdd hcZ
  have hr_σ₀ : ∀ τ : ℝ, σ₀ < τ → r (τ : ℂ) = 0 := by
    intro τ hτ
    rw [hσ₀] at hτ
    obtain ⟨s, hs, hlt⟩ := exists_lt_of_csInf_lt hZne hτ
    exact ((hZ s).1 hs).2 τ hlt
  -- le seuil est `a`
  have haeq : a = σ₀ := by
    by_contra hne'
    have haσ₀ : a < σ₀ := lt_of_le_of_ne hσ₀a hne'
    obtain ⟨hI0, hE0⟩ := landau_stepJ hg h0 hint hmero heq' han hσ₀a hσ₀c hr_σ₀
    -- `G σ` est un réel positif pour `σ > σ₀`
    have hGnn : ∀ σ : ℝ, σ₀ < σ →
        G (σ : ℂ) = ((∫ v in Ioi (0 : ℝ), g v * Real.exp (-σ * v) : ℝ) : ℂ) := by
      intro σ hσ
      have hre : σ₀ < ((σ : ℂ)).re := by
        rw [Complex.ofReal_re]
        exact hσ
      have hGan : AnalyticAt ℂ G (σ : ℂ) :=
        han σ (lt_of_le_of_lt hσ₀a hσ) (hr_σ₀ σ hσ)
      have hLan : AnalyticAt ℂ (lapJ g) (σ : ℂ) := analyticAt_lapJ hg h0 hI0 (σ : ℂ) hre
      exact (eq_at_of_eventuallyEqJ hGan.continuousAt hLan.continuousAt (hE0 (σ : ℂ) hre)).trans
        (lapJ_ofReal g σ)
    have hre0 : a < ((σ₀ : ℂ)).re := by
      rw [Complex.ofReal_re]
      exact haσ₀
    have hmemIoi : ∀ᶠ s in 𝓝[>] σ₀, s ∈ Ioi σ₀ := eventually_mem_nhdsWithin
    -- approche réelle par la droite
    have hφ : Tendsto (fun s : ℝ => (s : ℂ)) (𝓝[>] σ₀) (𝓝[≠] (σ₀ : ℂ)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · exact (Complex.continuous_ofReal.tendsto σ₀).mono_left nhdsWithin_le_nhds
      · refine hmemIoi.mono fun s hs => ?_
        have hne2 : (s : ℂ) ≠ (σ₀ : ℂ) :=
          fun h => (Set.mem_Ioi.1 hs).ne' (Complex.ofReal_injective h)
        simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
        exact hne2
    have hlim : Tendsto (fun s : ℝ => ((s : ℂ) - (σ₀ : ℂ)) * G (s : ℂ)) (𝓝[>] σ₀)
        (𝓝 (r (σ₀ : ℂ))) := (hres (σ₀ : ℂ) hre0).comp hφ
    have hev : ∀ s : ℝ, σ₀ < s → ((s : ℂ) - (σ₀ : ℂ)) * G (s : ℂ) =
        (((s - σ₀) * ∫ v in Ioi (0 : ℝ), g v * Real.exp (-s * v) : ℝ) : ℂ) := by
      intro s hs
      rw [hGnn s hs, Complex.ofReal_mul, Complex.ofReal_sub]
    have hre_lim : Tendsto (fun s : ℝ => (((s : ℂ) - (σ₀ : ℂ)) * G (s : ℂ)).re) (𝓝[>] σ₀)
        (𝓝 (r (σ₀ : ℂ)).re) := (Complex.continuous_re.tendsto _).comp hlim
    have him_lim : Tendsto (fun s : ℝ => (((s : ℂ) - (σ₀ : ℂ)) * G (s : ℂ)).im) (𝓝[>] σ₀)
        (𝓝 (r (σ₀ : ℂ)).im) := (Complex.continuous_im.tendsto _).comp hlim
    have hre_nn : 0 ≤ (r (σ₀ : ℂ)).re := by
      refine ge_of_tendsto hre_lim ?_
      filter_upwards [hmemIoi] with s hs
      show 0 ≤ (((s : ℂ) - (σ₀ : ℂ)) * G (s : ℂ)).re
      have hs' : σ₀ < s := Set.mem_Ioi.1 hs
      rw [hev s hs', Complex.ofReal_re]
      exact mul_nonneg (sub_nonneg.2 hs'.le)
        (integral_nonneg fun v => mul_nonneg (h0 v) (Real.exp_nonneg _))
    have him_zero : ∀ s : ℝ, σ₀ < s → (((s : ℂ) - (σ₀ : ℂ)) * G (s : ℂ)).im = 0 := by
      intro s hs
      rw [hev s hs, Complex.ofReal_im]
    have him0 : (r (σ₀ : ℂ)).im = 0 := by
      apply le_antisymm
      · refine le_of_tendsto him_lim ?_
        filter_upwards [hmemIoi] with s hs
        show (((s : ℂ) - (σ₀ : ℂ)) * G (s : ℂ)).im ≤ 0
        exact (him_zero s (Set.mem_Ioi.1 hs)).le
      · refine ge_of_tendsto him_lim ?_
        filter_upwards [hmemIoi] with s hs
        show 0 ≤ (((s : ℂ) - (σ₀ : ℂ)) * G (s : ℂ)).im
        exact (him_zero s (Set.mem_Ioi.1 hs)).ge
    have hrre : (r (σ₀ : ℂ)).re ≤ 0 := hsign σ₀ haσ₀
    have hr0 : r (σ₀ : ℂ) = 0 :=
      Complex.ext (by rw [Complex.zero_re]; exact le_antisymm hrre hre_nn)
        (by rw [Complex.zero_im]; exact him0)
    -- `G` est analytique en `σ₀`, donc sur un disque : `σ₀` n'est pas le seuil
    have hGσ₀ : AnalyticAt ℂ G (σ₀ : ℂ) := han σ₀ haσ₀ hr0
    obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff_ball.1 hGσ₀.eventually_analyticAt
    have hsZ : max a (σ₀ - δ / 2) ∈ Z := by
      refine (hZ _).2 ⟨le_max_left _ _, fun τ hτ => ?_⟩
      by_cases hτσ : σ₀ < τ
      · exact hr_σ₀ τ hτσ
      · have hτle : τ ≤ σ₀ := not_lt.1 hτσ
        have hτ2 : σ₀ - δ / 2 < τ := lt_of_le_of_lt (le_max_right _ _) hτ
        have haτ : a < τ := lt_of_le_of_lt (le_max_left _ _) hτ
        have hmem : (τ : ℂ) ∈ Metric.ball (σ₀ : ℂ) δ := by
          rw [Metric.mem_ball, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real,
            Real.norm_eq_abs, abs_of_nonpos (by linarith : τ - σ₀ ≤ 0)]
          linarith
        have hGτ : AnalyticAt ℂ G (τ : ℂ) := hball _ hmem
        have hreτ : a < ((τ : ℂ)).re := by
          rw [Complex.ofReal_re]
          exact haτ
        exact res_zero_of_eventuallyEqJ (hres (τ : ℂ) hreτ) hGτ.continuousAt
          (Eventually.of_forall fun z => rfl)
    have hlt : max a (σ₀ - δ / 2) < σ₀ := max_lt haσ₀ (by linarith)
    have hge : sInf Z ≤ max a (σ₀ - δ / 2) := csInf_le hbdd hsZ
    rw [← hσ₀] at hge
    exact absurd hge (not_le.2 hlt)
  -- conclusion : le résidu est nul pour tout réel `τ > a`, puis partout
  have hr_a : ∀ τ : ℝ, a < τ → r (τ : ℂ) = 0 := by
    intro τ hτ
    apply hr_σ₀ τ
    rw [← haeq]
    exact hτ
  obtain ⟨hIa, hEa⟩ := landau_stepJ hg h0 hint hmero heq' han (le_refl a) hac hr_a
  intro w hw
  exact res_zero_of_eventuallyEqJ (hres w hw) (analyticAt_lapJ hg h0 hIa w hw).continuousAt
    (hEa w hw)

end RHClosure

#print axioms RHClosure.landau_no_pole_own_real
