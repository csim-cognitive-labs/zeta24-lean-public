import Bridge.StepAO
import Bridge.StepAL

/-!
# E500 (AM) : le critère d'exclusion redémontré sur la somme du plafond.
Définitions `primeError`, `entireL`, `quadTwist`, `logDerivMean` : Levent Alpöge avec Claude (paquet externe GRH,
Apache 2.0). Méthode : la leur (Landau sur la transformée de la somme). Preuves : les nôtres (StepAI, StepAO, StepAK,
StepAL), sauf le choix du premier `d` qui empêche l'annulation du résidu (`exists_entireL_quadTwist_ne_zero`, externe).
-/

open Filter Topology MeasureTheory

namespace RHClosure

/-! ## Objets auxiliaires -/

/-- La pente `Ψ = dslope N 1`, avec `N(z) = logDerivMean(z)/z - Re logDerivMean(1)`. -/
noncomputable def amPsi (d : ℕ) [Fact d.Prime] (M : ℕ) [NeZero M] : ℂ → ℂ :=
  dslope (fun z : ℂ ↦ logDerivMean d M z / z - ((logDerivMean d M 1).re : ℂ)) 1

/-- La fonction de Landau `G(w) = K/(w - (β-1)) - Ψ(w+1)`. -/
noncomputable def amG (d : ℕ) [Fact d.Prime] (M : ℕ) [NeZero M] (β K : ℝ) (w : ℂ) : ℂ :=
  (K : ℂ) / (w - ((β - 1 : ℝ) : ℂ)) - amPsi d M (w + 1)

/-- Le résidu de `Φ` en `s` : `∑_ξ (ord L̃(ξ) - ord L̃(ξ·(·/d))) / (φ(M) s (1 - s))`. -/
noncomputable def amRes (d : ℕ) [Fact d.Prime] (M : ℕ) [NeZero M] (s : ℂ) : ℂ :=
  (∑ ξ : DirichletCharacter ℂ M, ((analyticOrderNatAt (entireL ξ) s : ℂ) -
    (analyticOrderNatAt (entireL (quadTwist ξ d)) s : ℂ))) / (Nat.totient M : ℂ) / (s * (1 - s))

/-- Pour `z ≠ 1`, `Ψ(z) = N(z)/(z - 1)`. -/
theorem own_am_psi_eq (d : ℕ) [Fact d.Prime] (M : ℕ) [NeZero M] (hd : d % 8 = 7) (h : M.Coprime d)
    {z : ℂ} (hz : z ≠ 1) :
    amPsi d M z = (logDerivMean d M z / z - ((logDerivMean d M 1).re : ℂ)) / (z - 1) :=
  own_phi_eq_dslope d M hd h hz

/-! ## Majoration de la somme par une exponentielle décroissante -/

/-- Du plafond `primeError ≤ x^(β-1)` (pour `x` grand) on tire `primeError(e^v) ≤ K e^{(β-1)v}` pour tout `v ≥ 0`. -/
theorem own_am_bound (d : ℕ) [Fact d.Prime] (M : ℕ) [NeZero M] {β : ℝ} (hβ1 : β < 1)
    (hceil : ∀ᶠ x in Filter.atTop, primeError d M x ≤ x ^ (β - 1)) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ v : ℝ, 0 ≤ v →
      primeError d M (Real.exp v) ≤ K * Real.exp ((β - 1) * v) := by
  obtain ⟨x₀, hx₀⟩ := Filter.eventually_atTop.1 hceil
  obtain ⟨C, hC⟩ := own_abs_primeError_exp_le d M
  obtain ⟨C', hC'0, hC'⟩ : ∃ C' : ℝ, 0 ≤ C' ∧
      ∀ v : ℝ, 0 ≤ v → |primeError d M (Real.exp v)| ≤ C' * Real.exp v :=
    ⟨max C 0, le_max_right _ _, fun v hv =>
      le_trans (hC v hv) (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos v).le)⟩
  obtain ⟨Y, hY0, hY1⟩ : ∃ Y : ℝ, 0 ≤ Y ∧ Real.log (max x₀ 1) ≤ Y :=
    ⟨max 0 (Real.log (max x₀ 1)), le_max_left _ _, le_max_right _ _⟩
  have hmax : 0 < max x₀ 1 := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hK0 : 0 ≤ C' * Real.exp ((2 - β) * Y) := mul_nonneg hC'0 (Real.exp_pos _).le
  refine ⟨C' * Real.exp ((2 - β) * Y) + 1, by linarith, fun v hv => ?_⟩
  by_cases hvY : Y ≤ v
  · have h2 : max x₀ 1 ≤ Real.exp v := by
      calc max x₀ 1 = Real.exp (Real.log (max x₀ 1)) := (Real.exp_log hmax).symm
        _ ≤ Real.exp v := Real.exp_le_exp.2 (le_trans hY1 hvY)
    have h3 : x₀ ≤ Real.exp v := le_trans (le_max_left _ _) h2
    have h4 := hx₀ (Real.exp v) h3
    have h5 : Real.exp v ^ (β - 1) = Real.exp ((β - 1) * v) := by
      rw [← Real.exp_mul]
      congr 1
      ring
    rw [h5] at h4
    have hp := Real.exp_pos ((β - 1) * v)
    have h6 := mul_nonneg hK0 hp.le
    nlinarith [h4, hp, h6]
  · have hvY' : v ≤ Y := (not_le.1 hvY).le
    have hA : primeError d M (Real.exp v) ≤ C' * Real.exp v :=
      le_trans (le_abs_self _) (hC' v hv)
    have hexp : Real.exp v = Real.exp ((2 - β) * v) * Real.exp ((β - 1) * v) := by
      rw [← Real.exp_add]
      congr 1
      ring
    have hB : Real.exp ((2 - β) * v) ≤ Real.exp ((2 - β) * Y) :=
      Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hvY' (by linarith))
    have hp := Real.exp_pos ((β - 1) * v)
    have h6 : C' * Real.exp ((2 - β) * v) ≤ C' * Real.exp ((2 - β) * Y) :=
      mul_le_mul_of_nonneg_left hB hC'0
    calc primeError d M (Real.exp v) ≤ C' * Real.exp v := hA
      _ = (C' * Real.exp ((2 - β) * v)) * Real.exp ((β - 1) * v) := by
          rw [hexp]
          ring
      _ ≤ (C' * Real.exp ((2 - β) * Y)) * Real.exp ((β - 1) * v) :=
          mul_le_mul_of_nonneg_right h6 hp.le
      _ ≤ (C' * Real.exp ((2 - β) * Y) + 1) * Real.exp ((β - 1) * v) := by nlinarith [hp]

/-- Intégrabilité de `g(v) e^{-σ v}` sur `]0,∞[` pour `σ > 1`, où `g = K e^{(β-1)v} - primeError(e^v)` sur `v > 0`. -/
theorem own_am_hint (d : ℕ) [Fact d.Prime] (M : ℕ) [NeZero M] {β K : ℝ} (hβ1 : β < 1) (hK : 0 < K)
    (g : ℝ → ℝ) (hgm : Measurable g)
    (hgv : ∀ v : ℝ, 0 < v → g v = K * Real.exp ((β - 1) * v) - primeError d M (Real.exp v))
    {σ : ℝ} (hσ : 1 < σ) :
    IntegrableOn (fun v : ℝ ↦ g v * Real.exp (-σ * v)) (Set.Ioi 0) := by
  obtain ⟨C, hC⟩ := own_abs_primeError_exp_le d M
  obtain ⟨C', hC'0, hC'⟩ : ∃ C' : ℝ, 0 ≤ C' ∧
      ∀ v : ℝ, 0 ≤ v → |primeError d M (Real.exp v)| ≤ C' * Real.exp v :=
    ⟨max C 0, le_max_right _ _, fun v hv =>
      le_trans (hC v hv) (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos v).le)⟩
  have hint : IntegrableOn (fun v : ℝ ↦ Real.exp ((1 - σ) * v)) (Set.Ioi 0) :=
    integrableOn_exp_mul_Ioi (by linarith) 0
  refine (hint.const_mul (K + C')).mono' ?_ ?_
  · exact (hgm.mul (Continuous.measurable
      (by fun_prop : Continuous fun v : ℝ ↦ Real.exp (-σ * v)))).aestronglyMeasurable
  · refine MeasureTheory.ae_restrict_of_forall_mem measurableSet_Ioi (fun v hv => ?_)
    have hv0 : 0 < v := hv
    show ‖g v * Real.exp (-σ * v)‖ ≤ (K + C') * Real.exp ((1 - σ) * v)
    have hE := abs_le.1 (hC' v hv0.le)
    have hneg : (β - 1) * v ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) hv0.le
    have hat : Real.exp ((β - 1) * v) ≤ Real.exp v := Real.exp_le_exp.2 (by linarith)
    have hexp_pos := Real.exp_pos v
    have hKa : K * Real.exp ((β - 1) * v) ≤ K * Real.exp v :=
      mul_le_mul_of_nonneg_left hat hK.le
    have hApos : 0 < K * Real.exp ((β - 1) * v) := mul_pos hK (Real.exp_pos _)
    have hKt : 0 ≤ K * Real.exp v := mul_nonneg hK.le hexp_pos.le
    have hCt : 0 ≤ C' * Real.exp v := mul_nonneg hC'0 hexp_pos.le
    have habs : |g v| ≤ (K + C') * Real.exp v := by
      rw [hgv v hv0, abs_le]
      constructor
      · nlinarith [hE.1, hE.2, hKa, hApos, hKt, hCt]
      · nlinarith [hE.1, hE.2, hKa, hApos, hKt, hCt]
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    have e1 : Real.exp ((1 - σ) * v) = Real.exp v * Real.exp (-σ * v) := by
      rw [← Real.exp_add]
      congr 1
      ring
    rw [e1]
    calc |g v| * Real.exp (-σ * v) ≤ ((K + C') * Real.exp v) * Real.exp (-σ * v) :=
          mul_le_mul_of_nonneg_right habs (Real.exp_pos _).le
      _ = (K + C') * (Real.exp v * Real.exp (-σ * v)) := by ring

/-- `K/(z - (β-1))` est analytique en tout `w` de partie réelle `> β - 1`. -/
theorem own_am_K_analytic (β K : ℝ) {w : ℂ} (hw : β - 1 < w.re) :
    AnalyticAt ℂ (fun z : ℂ ↦ (K : ℂ) / (z - ((β - 1 : ℝ) : ℂ))) w := by
  have hb : w - ((β - 1 : ℝ) : ℂ) ≠ 0 := by
    intro h0
    have := congrArg Complex.re h0
    simp at this
    linarith
  exact analyticAt_const.div (analyticAt_id.sub analyticAt_const) hb

/-- L'égalité de Laplace : `G(w) = ∫₀^∞ g(v) e^{-wv} dv` pour `Re w > 1`. -/
theorem own_am_heq (d : ℕ) [Fact d.Prime] (M : ℕ) [NeZero M] (hd : d % 8 = 7) (h : M.Coprime d)
    {β : ℝ} (hβ1 : β < 1) (K : ℝ) (g : ℝ → ℝ)
    (hgv : ∀ v : ℝ, 0 < v → g v = K * Real.exp ((β - 1) * v) - primeError d M (Real.exp v))
    {w : ℂ} (hw : 1 < w.re) :
    amG d M β K w = ∫ v in Set.Ioi (0 : ℝ), (g v : ℂ) * Complex.exp (-w * (v : ℂ)) := by
  unfold amG
  have hs2 : 2 < (w + 1).re := by
    rw [Complex.add_re, Complex.one_re]
    linarith
  have hw1 : w + 1 ≠ 1 := by
    intro h1
    have := congrArg Complex.re h1
    simp at this
    linarith
  have hne : w - ((β - 1 : ℝ) : ℂ) ≠ 0 := by
    intro h0
    have := congrArg Complex.re h0
    simp at this
    linarith
  obtain ⟨C, hC⟩ := own_abs_primeError_exp_le d M
  have hQi : IntegrableOn (fun v : ℝ ↦ ((primeError d M (Real.exp v) : ℝ) : ℂ) *
      Complex.exp ((1 - (w + 1)) * (v : ℂ))) (Set.Ioi 0) :=
    own_integrableOn_laplace hs2 (fun v : ℝ ↦ primeError d M (Real.exp v))
      (own_measurable_primeError_exp d M) C (fun v hv => hC v hv)
  obtain ⟨a, ha⟩ : ∃ a : ℂ, a = ((β - 1 : ℝ) : ℂ) - w := ⟨_, rfl⟩
  have hare : a.re < 0 := by
    rw [ha, Complex.sub_re, Complex.ofReal_re]
    linarith
  have hPi : IntegrableOn (fun v : ℝ ↦ (K : ℂ) * Complex.exp (a * (v : ℂ))) (Set.Ioi 0) :=
    (integrableOn_exp_mul_complex_Ioi hare 0).const_mul (K : ℂ)
  have hpt : ∀ v : ℝ, 0 < v → (g v : ℂ) * Complex.exp (-w * (v : ℂ)) =
      (K : ℂ) * Complex.exp (a * (v : ℂ)) -
        ((primeError d M (Real.exp v) : ℝ) : ℂ) * Complex.exp ((1 - (w + 1)) * (v : ℂ)) := by
    intro v hv
    have e1 : Complex.exp (a * (v : ℂ)) =
        ((Real.exp ((β - 1) * v) : ℝ) : ℂ) * Complex.exp (-w * (v : ℂ)) := by
      rw [Complex.ofReal_exp, ← Complex.exp_add, ha]
      congr 1
      push_cast
      ring
    have e2 : Complex.exp ((1 - (w + 1)) * (v : ℂ)) = Complex.exp (-w * (v : ℂ)) := by
      congr 1
      ring
    rw [hgv v hv, e1, e2]
    push_cast
    ring
  have hI : ∫ v in Set.Ioi (0 : ℝ), (g v : ℂ) * Complex.exp (-w * (v : ℂ)) =
      ∫ v in Set.Ioi (0 : ℝ), ((K : ℂ) * Complex.exp (a * (v : ℂ)) -
        ((primeError d M (Real.exp v) : ℝ) : ℂ) * Complex.exp ((1 - (w + 1)) * (v : ℂ))) :=
    setIntegral_congr_fun measurableSet_Ioi (fun v hv => hpt v hv)
  have hexp : ∫ v in Set.Ioi (0 : ℝ), Complex.exp (a * (v : ℂ)) = -1 / a := by
    rw [integral_exp_mul_complex_Ioi hare 0, Complex.ofReal_zero, mul_zero, Complex.exp_zero]
  have hLap := own_laplace_primeError d M hd h hs2
  have hKe : (K : ℂ) * (-1 / a) = (K : ℂ) / (w - ((β - 1 : ℝ) : ℂ)) := by
    have e : a = -(w - ((β - 1 : ℝ) : ℂ)) := by
      rw [ha]
      ring
    first
      | (rw [e, div_neg, neg_div, neg_neg, mul_one_div])
      | (rw [e]; field_simp; done)
      | (rw [e]; field_simp; ring)
  rw [hI, integral_sub hPi hQi, integral_const_mul, hexp, hLap, hKe,
    own_am_psi_eq d M hd h hw1]

/-! ## Méromorphie -/

/-- `z ↦ logDeriv (entireL χ) (z+1)` est méromorphe en tout point. -/
theorem own_am_mero_logDeriv {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) (w : ℂ) :
    MeromorphicAt (fun z : ℂ ↦ logDeriv (entireL χ) (z + 1)) w := by
  have hshift : AnalyticAt ℂ (fun z : ℂ ↦ z + 1) w := by
    first
      | fun_prop
      | exact analyticAt_id.add analyticAt_const
  have h1 : AnalyticAt ℂ (deriv (entireL χ) ∘ fun z : ℂ ↦ z + 1) w :=
    AnalyticAt.comp (g := deriv (entireL χ)) (f := fun z : ℂ ↦ z + 1) (x := w)
      (own_analyticAt_entireL χ (w + 1)).deriv hshift
  have h2 : AnalyticAt ℂ (entireL χ ∘ fun z : ℂ ↦ z + 1) w :=
    AnalyticAt.comp (g := entireL χ) (f := fun z : ℂ ↦ z + 1) (x := w)
      (own_analyticAt_entireL χ (w + 1)) hshift
  have e : (fun z : ℂ ↦ logDeriv (entireL χ) (z + 1)) =
      fun z : ℂ ↦ (deriv (entireL χ) ∘ fun z : ℂ ↦ z + 1) z / (entireL χ ∘ fun z : ℂ ↦ z + 1) z := by
    funext z
    exact logDeriv_apply (entireL χ) (z + 1)
  rw [e]
  exact h1.meromorphicAt.div h2.meromorphicAt

/-- `Ψ(z+1)` est analytique en `0`. -/
theorem own_am_psi_analyticAt_zero (d : ℕ) [Fact d.Prime] (M : ℕ) [NeZero M] :
    AnalyticAt ℂ (fun z : ℂ ↦ amPsi d M (z + 1)) 0 := by
  have hshift : AnalyticAt ℂ (fun z : ℂ ↦ z + 1) 0 := by
    first
      | fun_prop
      | exact analyticAt_id.add analyticAt_const
  have h1 : AnalyticAt ℂ (amPsi d M) (0 + 1) := by
    rw [zero_add]
    exact own_phi_analyticAt_one d M
  have h2 : AnalyticAt ℂ (amPsi d M ∘ fun z : ℂ ↦ z + 1) 0 :=
    AnalyticAt.comp (g := amPsi d M) (f := fun z : ℂ ↦ z + 1) (x := 0) h1 hshift
  exact h2

/-- `Ψ(z+1)` est analytique en `w ≠ 0, -1` où les `entireL` impliquées ne s'annulent pas en `w+1`. -/
theorem own_am_psi_analyticAt (d : ℕ) [Fact d.Prime] (M : ℕ) [NeZero M] (hd : d % 8 = 7)
    (h : M.Coprime d) {w : ℂ} (hw0 : w ≠ 0) (hw1 : w + 1 ≠ 0)
    (hξ : ∀ ξ : DirichletCharacter ℂ M, entireL ξ (w + 1) ≠ 0)
    (hq : ∀ ξ : DirichletCharacter ℂ M, entireL (quadTwist ξ d) (w + 1) ≠ 0) :
    AnalyticAt ℂ (fun z : ℂ ↦ amPsi d M (z + 1)) w := by
  have hs1 : w + 1 ≠ 1 := fun hh => hw0 (by linear_combination hh)
  have hshift : AnalyticAt ℂ (fun z : ℂ ↦ z + 1) w := by
    first
      | fun_prop
      | exact analyticAt_id.add analyticAt_const
  have h1 := own_phi_analyticAt d M hw1 hs1 hξ hq
  have h2 : AnalyticAt ℂ ((fun z : ℂ ↦
      (logDerivMean d M z / z - ((logDerivMean d M 1).re : ℂ)) / (z - 1)) ∘ fun z : ℂ ↦ z + 1) w :=
    AnalyticAt.comp (g := fun z : ℂ ↦
      (logDerivMean d M z / z - ((logDerivMean d M 1).re : ℂ)) / (z - 1))
      (f := fun z : ℂ ↦ z + 1) (x := w) h1 hshift
  refine h2.congr ?_
  filter_upwards [eventually_ne_nhds hw0] with z hz
  have hz1 : z + 1 ≠ 1 := fun hh => hz (by linear_combination hh)
  exact (own_am_psi_eq d M hd h hz1).symm

/-- `Ψ(z+1)` est méromorphe en tout point. -/
theorem own_am_meromorphicAt_psi (d : ℕ) [Fact d.Prime] (M : ℕ) [NeZero M] (hd : d % 8 = 7)
    (h : M.Coprime d) (w : ℂ) : MeromorphicAt (fun z : ℂ ↦ amPsi d M (z + 1)) w := by
  have hshift : AnalyticAt ℂ (fun z : ℂ ↦ z + 1) w := by
    first
      | fun_prop
      | exact analyticAt_id.add analyticAt_const
  have hLDM : MeromorphicAt (fun z : ℂ ↦ logDerivMean d M (z + 1)) w := by
    have e : (fun z : ℂ ↦ logDerivMean d M (z + 1)) = fun z : ℂ ↦
        (∑ ξ : DirichletCharacter ℂ M, (logDeriv (entireL (quadTwist ξ d)) (z + 1) -
          logDeriv (entireL ξ) (z + 1)) - 1) / (Nat.totient M : ℂ) := by
      funext z
      first
        | exact rfl
        | (unfold logDerivMean; exact rfl)
    rw [e]
    have hs : MeromorphicAt (fun z : ℂ ↦ ∑ ξ : DirichletCharacter ℂ M,
        (logDeriv (entireL (quadTwist ξ d)) (z + 1) - logDeriv (entireL ξ) (z + 1))) w :=
      MeromorphicAt.fun_sum (fun ξ _ =>
        (own_am_mero_logDeriv (quadTwist ξ d) w).sub (own_am_mero_logDeriv ξ w))
    exact (hs.sub (MeromorphicAt.const (1 : ℂ) w)).div
      (MeromorphicAt.const (Nat.totient M : ℂ) w)
  have hΦ : MeromorphicAt (fun z : ℂ ↦
      (logDerivMean d M (z + 1) / (z + 1) - ((logDerivMean d M 1).re : ℂ)) / (z + 1 - 1)) w := by
    have hsh := hshift.meromorphicAt
    exact ((hLDM.div hsh).sub (MeromorphicAt.const (((logDerivMean d M 1).re : ℝ) : ℂ) w)).div
      (hsh.sub (MeromorphicAt.const (1 : ℂ) w))
  by_cases hw0 : w = 0
  · subst hw0
    exact (own_am_psi_analyticAt_zero d M).meromorphicAt
  · refine hΦ.congr ?_
    have hne : ∀ᶠ z in 𝓝[≠] w, z ≠ 0 :=
      eventually_nhdsWithin_of_eventually_nhds (eventually_ne_nhds hw0)
    filter_upwards [hne] with z hz
    have hz1 : z + 1 ≠ 1 := fun hh => hz (by linear_combination hh)
    exact (own_am_psi_eq d M hd h hz1).symm

/-- `G` est méromorphe en tout `w` avec `Re w > β - 1`. -/
theorem own_am_hmero (d : ℕ) [Fact d.Prime] (M : ℕ) [NeZero M] (hd : d % 8 = 7) (h : M.Coprime d)
    {β : ℝ} (K : ℝ) {w : ℂ} (hw : β - 1 < w.re) : MeromorphicAt (amG d M β K) w := by
  have hK := own_am_K_analytic β K hw
  have hsub := hK.meromorphicAt.sub (own_am_meromorphicAt_psi d M hd h w)
  have e : amG d M β K = fun z : ℂ ↦
      (K : ℂ) / (z - ((β - 1 : ℝ) : ℂ)) - amPsi d M (z + 1) := rfl
  rw [e]
  exact hsub

/-! ## Résidus -/

/-- Le résidu `(z - w) G(z)` tend vers `-amRes(w+1)` en `w`, pour `Re w > β - 1`. -/
theorem own_am_hres (d : ℕ) [Fact d.Prime] (M : ℕ) [NeZero M] (hd : d % 8 = 7) (h : M.Coprime d)
    {β : ℝ} (hβ : 1 / 2 < β) (K : ℝ) {w : ℂ} (hw : β - 1 < w.re) :
    Tendsto (fun z : ℂ ↦ (z - w) * amG d M β K z) (nhdsWithin w {w}ᶜ)
      (nhds (-amRes d M (w + 1))) := by
  have hKan := own_am_K_analytic β K hw
  have hcont : ContinuousAt (fun z : ℂ ↦ (z - w) * ((K : ℂ) / (z - ((β - 1 : ℝ) : ℂ)))) w :=
    (continuousAt_id.sub continuousAt_const).mul hKan.continuousAt
  have hA : Tendsto (fun z : ℂ ↦ (z - w) * ((K : ℂ) / (z - ((β - 1 : ℝ) : ℂ)))) (𝓝[≠] w)
      (𝓝 ((w - w) * ((K : ℂ) / (w - ((β - 1 : ℝ) : ℂ))))) :=
    hcont.tendsto.mono_left nhdsWithin_le_nhds
  rw [sub_self, zero_mul] at hA
  have hB : Tendsto (fun z : ℂ ↦ (z - w) * amPsi d M (z + 1)) (𝓝[≠] w)
      (𝓝 (amRes d M (w + 1))) := by
    by_cases hw0 : w = 0
    · subst hw0
      have hcontΨ : ContinuousAt (fun z : ℂ ↦ amPsi d M (z + 1)) 0 :=
        (own_am_psi_analyticAt_zero d M).continuousAt
      have hF : ContinuousAt (fun z : ℂ ↦ (z - 0) * amPsi d M (z + 1)) 0 :=
        (continuousAt_id.sub continuousAt_const).mul hcontΨ
      have hT : Tendsto (fun z : ℂ ↦ (z - 0) * amPsi d M (z + 1)) (𝓝[≠] 0)
          (𝓝 ((0 - 0) * amPsi d M (0 + 1))) :=
        hF.tendsto.mono_left nhdsWithin_le_nhds
      have hR0 : amRes d M (0 + 1) = 0 := by
        unfold amRes
        simp
      rw [hR0]
      rw [sub_self, zero_mul] at hT
      exact hT
    · have hs0 : w + 1 ≠ 0 := by
        intro h0
        have := congrArg Complex.re h0
        simp at this
        linarith
      have hs1 : w + 1 ≠ 1 := fun hh => hw0 (by linear_combination hh)
      have hres0 := own_residue_primeError d M hs0 hs1
      have hT : Tendsto (fun z : ℂ ↦ z + 1) (𝓝[≠] w) (𝓝[≠] (w + 1)) := by
        refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
        · exact (Continuous.tendsto' (by fun_prop : Continuous fun z : ℂ ↦ z + 1) w (w + 1)
            rfl).mono_left nhdsWithin_le_nhds
        · refine eventually_nhdsWithin_of_forall (fun z hz => ?_)
          simp only [Set.mem_compl_iff, Set.mem_singleton_iff] at hz ⊢
          intro h1
          exact hz (add_right_cancel h1)
      have hcomp := hres0.comp hT
      have hne0 : ∀ᶠ z in 𝓝[≠] w, z ≠ 0 :=
        eventually_nhdsWithin_of_eventually_nhds (eventually_ne_nhds hw0)
      refine hcomp.congr' ?_
      filter_upwards [hne0] with z hz
      have hz1 : z + 1 ≠ 1 := fun hh => hz (by linear_combination hh)
      show (z + 1 - (w + 1)) * ((logDerivMean d M (z + 1) / (z + 1) -
        ((logDerivMean d M 1).re : ℂ)) / (z + 1 - 1)) = (z - w) * amPsi d M (z + 1)
      rw [own_am_psi_eq d M hd h hz1]
      ring
  have hAB := hA.sub hB
  rw [zero_sub] at hAB
  refine Tendsto.congr (fun z => ?_) hAB
  show (z - w) * ((K : ℂ) / (z - ((β - 1 : ℝ) : ℂ))) - (z - w) * amPsi d M (z + 1) =
    (z - w) * amG d M β K z
  unfold amG
  ring

/-! ## Annulation du résidu et signe -/

/-- Si le résidu est nul en `s ≠ 0, 1` et les tordues ne s'y annulent pas, aucune `entireL ξ` ne s'y annule. -/
theorem own_am_ord_zero (d : ℕ) [Fact d.Prime] (M : ℕ) [NeZero M] {s : ℂ} (hs0 : s ≠ 0) (hs1 : s ≠ 1)
    (hq : ∀ ξ : DirichletCharacter ℂ M, entireL (quadTwist ξ d) s ≠ 0)
    (hR : amRes d M s = 0) : ∀ ξ : DirichletCharacter ℂ M, entireL ξ s ≠ 0 := by
  have h1s : 1 - s ≠ 0 := sub_ne_zero.2 (Ne.symm hs1)
  have hden : s * (1 - s) ≠ 0 := mul_ne_zero hs0 h1s
  have hφ : (Nat.totient M : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.2 (Nat.totient_pos.2 (Nat.pos_of_ne_zero (NeZero.ne M))).ne'
  have hsum0 : ∑ ξ : DirichletCharacter ℂ M, ((analyticOrderNatAt (entireL ξ) s : ℂ) -
      (analyticOrderNatAt (entireL (quadTwist ξ d)) s : ℂ)) = 0 := by
    unfold amRes at hR
    rcases div_eq_zero_iff.1 hR with h1 | h1
    · rcases div_eq_zero_iff.1 h1 with h2 | h2
      · exact h2
      · exact absurd h2 hφ
    · exact absurd h1 hden
  have htw : ∀ ξ : DirichletCharacter ℂ M, analyticOrderNatAt (entireL (quadTwist ξ d)) s = 0 :=
    fun ξ => ((own_tendsto_sub_mul_logDeriv_entireL (quadTwist ξ d) s).1).2 (hq ξ)
  have hsum1 : ((∑ ξ : DirichletCharacter ℂ M, analyticOrderNatAt (entireL ξ) s : ℕ) : ℂ) = 0 := by
    rw [Nat.cast_sum]
    refine Eq.trans ?_ hsum0
    refine Finset.sum_congr rfl (fun ξ _ => ?_)
    rw [htw ξ, Nat.cast_zero, sub_zero]
  have hnat : ∑ ξ : DirichletCharacter ℂ M, analyticOrderNatAt (entireL ξ) s = 0 :=
    Nat.cast_eq_zero.1 hsum1
  intro ξ
  have hξ0 : analyticOrderNatAt (entireL ξ) s = 0 :=
    (Finset.sum_eq_zero_iff.1 hnat) ξ (Finset.mem_univ ξ)
  exact ((own_tendsto_sub_mul_logDeriv_entireL ξ s).1).1 hξ0

/-- En un réel `x > 0` où aucune tordue ne s'annule, la partie réelle du résidu est `≥ 0`. -/
theorem own_am_amRes_re_nonneg (d : ℕ) [Fact d.Prime] (M : ℕ) [NeZero M] {x : ℝ} (hx : 0 < x)
    (hq : ∀ ξ : DirichletCharacter ℂ M, entireL (quadTwist ξ d) (x : ℂ) ≠ 0) :
    0 ≤ (amRes d M (x : ℂ)).re := by
  have htw : ∀ ξ : DirichletCharacter ℂ M,
      analyticOrderNatAt (entireL (quadTwist ξ d)) (x : ℂ) = 0 :=
    fun ξ => ((own_tendsto_sub_mul_logDeriv_entireL (quadTwist ξ d) (x : ℂ)).1).2 (hq ξ)
  have hsum : ∑ ξ : DirichletCharacter ℂ M, ((analyticOrderNatAt (entireL ξ) (x : ℂ) : ℂ) -
      (analyticOrderNatAt (entireL (quadTwist ξ d)) (x : ℂ) : ℂ)) =
      ((∑ ξ : DirichletCharacter ℂ M, analyticOrderNatAt (entireL ξ) (x : ℂ) : ℕ) : ℂ) := by
    rw [Nat.cast_sum]
    refine Finset.sum_congr rfl (fun ξ _ => ?_)
    rw [htw ξ, Nat.cast_zero, sub_zero]
  obtain ⟨n, hn, hn0⟩ : ∃ n : ℕ, amRes d M (x : ℂ) =
      (n : ℂ) / (Nat.totient M : ℂ) / ((x : ℂ) * (1 - (x : ℂ))) ∧ (1 ≤ x → n = 0) := by
    refine ⟨∑ ξ : DirichletCharacter ℂ M, analyticOrderNatAt (entireL ξ) (x : ℂ), ?_, ?_⟩
    · unfold amRes
      rw [hsum]
    · intro h1
      refine Finset.sum_eq_zero (fun ξ _ => ?_)
      exact ((own_tendsto_sub_mul_logDeriv_entireL ξ (x : ℂ)).1).2
        (own_entireL_ne_zero_of_one_le_re ξ (by rw [Complex.ofReal_re]; exact h1))
  rcases lt_or_ge x 1 with hlt | hge
  · have hc : (n : ℂ) / (Nat.totient M : ℂ) / ((x : ℂ) * (1 - (x : ℂ))) =
        (((n : ℝ) / (Nat.totient M : ℝ) / (x * (1 - x)) : ℝ) : ℂ) := by
      first
        | (push_cast; done)
        | (push_cast; ring)
    rw [hn, hc, Complex.ofReal_re]
    exact div_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
      (mul_nonneg hx.le (by linarith))
  · rw [hn, hn0 hge]
    simp

/-- Analyticité de `G` aux points réels où le résidu est nul. -/
theorem own_am_han (d : ℕ) [Fact d.Prime] (M : ℕ) [NeZero M] (hd : d % 8 = 7) (h : M.Coprime d)
    {β : ℝ} (hβ : 1 / 2 < β) (K : ℝ) {y : ℝ} (hy : 0 ≤ y)
    (hZ : ∀ (ξ : DirichletCharacter ℂ M) (s : ℂ), β ≤ s.re → |s.im| ≤ y →
      entireL (quadTwist ξ d) s ≠ 0)
    {σ : ℝ} (hσ : β - 1 < σ) (hr : -amRes d M ((σ : ℂ) + 1) = 0) :
    AnalyticAt ℂ (amG d M β K) (σ : ℂ) := by
  have hσre : β - 1 < ((σ : ℂ)).re := by
    rw [Complex.ofReal_re]
    exact hσ
  have hKan := own_am_K_analytic β K hσre
  have hΨ : AnalyticAt ℂ (fun z : ℂ ↦ amPsi d M (z + 1)) (σ : ℂ) := by
    by_cases hσ0 : (σ : ℂ) = 0
    · rw [hσ0]
      exact own_am_psi_analyticAt_zero d M
    · have hw1 : (σ : ℂ) + 1 ≠ 0 := by
        intro h0
        have := congrArg Complex.re h0
        simp at this
        linarith
      have hre : ((σ : ℂ) + 1).re = σ + 1 := by simp
      have him : ((σ : ℂ) + 1).im = 0 := by simp
      have hq : ∀ ξ : DirichletCharacter ℂ M, entireL (quadTwist ξ d) ((σ : ℂ) + 1) ≠ 0 :=
        fun ξ => hZ ξ ((σ : ℂ) + 1) (by rw [hre]; linarith) (by rw [him, abs_zero]; exact hy)
      have hR : amRes d M ((σ : ℂ) + 1) = 0 := neg_eq_zero.1 hr
      have hs1 : (σ : ℂ) + 1 ≠ 1 := fun hh => hσ0 (by linear_combination hh)
      have hξ := own_am_ord_zero d M hw1 hs1 hq hR
      exact own_am_psi_analyticAt d M hd h hσ0 hw1 hξ hq
  have hsub := hKan.sub hΨ
  have e : amG d M β K = fun z : ℂ ↦
      (K : ℂ) / (z - ((β - 1 : ℝ) : ℂ)) - amPsi d M (z + 1) := rfl
  rw [e]
  exact hsub

/-- Signe du résidu aux points réels. -/
theorem own_am_hsign (d : ℕ) [Fact d.Prime] (M : ℕ) [NeZero M] {β : ℝ} (hβ : 1 / 2 < β)
    {y : ℝ} (hy : 0 ≤ y)
    (hZ : ∀ (ξ : DirichletCharacter ℂ M) (s : ℂ), β ≤ s.re → |s.im| ≤ y →
      entireL (quadTwist ξ d) s ≠ 0)
    {σ : ℝ} (hσ : β - 1 < σ) : (-amRes d M ((σ : ℂ) + 1)).re ≤ 0 := by
  have hx : ((σ : ℂ) + 1) = ((σ + 1 : ℝ) : ℂ) := by
    first
      | (push_cast; done)
      | simp
      | (push_cast; ring)
  rw [hx, Complex.neg_re]
  have hq : ∀ ξ : DirichletCharacter ℂ M, entireL (quadTwist ξ d) ((σ + 1 : ℝ) : ℂ) ≠ 0 :=
    fun ξ => hZ ξ _ (by rw [Complex.ofReal_re]; linarith)
      (by rw [Complex.ofReal_im, abs_zero]; exact hy)
  have h0 := own_am_amRes_re_nonneg d M (x := σ + 1) (by linarith) hq
  linarith

/-! ## E500 (AM1) : le critère d'exclusion -/

/-- **AM1.** Si `primeError d M x ≤ x^(β-1)` pour `x` grand et si aucune tordue de `d` ne s'annule sur
`β ≤ Re s`, `|Im s| ≤ |Im ρ|`, alors `entireL χ` ne s'annule pas en `ρ` (`Re ρ > β`). Méthode de Landau sur la
transformée de `K e^{(β-1)v} - primeError(e^v)`. -/
theorem own_no_zero_of_primeError_le (d : ℕ) [Fact d.Prime] (M : ℕ) [NeZero M] (hd : d % 8 = 7)
    (h : M.Coprime d) {β : ℝ} (hβ : 1 / 2 < β) (hβ1 : β < 1) {ρ : ℂ} (hρ : β < ρ.re)
    (hZ : ∀ (ξ : DirichletCharacter ℂ M) (s : ℂ), β ≤ s.re → |s.im| ≤ |ρ.im| →
      entireL (quadTwist ξ d) s ≠ 0)
    (hceil : ∀ᶠ x in Filter.atTop, primeError d M x ≤ x ^ (β - 1))
    (χ : DirichletCharacter ℂ M) : entireL χ ρ ≠ 0 := by
  obtain ⟨K, hK1, hKb⟩ := own_am_bound d M hβ1 hceil
  have hK : 0 < K := lt_of_lt_of_le one_pos hK1
  obtain ⟨g, hg⟩ : ∃ g : ℝ → ℝ, g = fun v : ℝ ↦
      max 0 (K * Real.exp ((β - 1) * v) - primeError d M (Real.exp v)) := ⟨_, rfl⟩
  have hm1 : Measurable (fun v : ℝ ↦ K * Real.exp ((β - 1) * v)) :=
    Continuous.measurable (by fun_prop : Continuous fun v : ℝ ↦ K * Real.exp ((β - 1) * v))
  have hgm : Measurable g := by
    rw [hg]
    exact Measurable.max measurable_const (hm1.sub (own_measurable_primeError_exp d M))
  have hg0 : ∀ v : ℝ, 0 ≤ g v := fun v => by
    rw [hg]
    exact le_max_left _ _
  have hgv : ∀ v : ℝ, 0 < v →
      g v = K * Real.exp ((β - 1) * v) - primeError d M (Real.exp v) := by
    intro v hv
    rw [hg]
    exact max_eq_right (sub_nonneg.2 (hKb v hv.le))
  have hint : ∀ σ : ℝ, 1 < σ → IntegrableOn (fun v : ℝ ↦ g v * Real.exp (-σ * v)) (Set.Ioi 0) :=
    fun σ hσ => own_am_hint d M hβ1 hK g hgm hgv hσ
  have hy : 0 ≤ |ρ.im| := abs_nonneg _
  have hL := landau_no_pole_own_real (a := β - 1) (c := 1) (G := amG d M β K)
    (r := fun w : ℂ ↦ -amRes d M (w + 1)) hgm hg0 (by linarith) hint
    (fun w hw => own_am_hmero d M hd h K hw)
    (fun w hw => own_am_heq d M hd h hβ1 K g hgv hw)
    (fun w hw => own_am_hres d M hd h hβ K hw)
    (fun σ hσ hr => own_am_han d M hd h hβ K hy hZ hσ hr)
    (fun σ hσ => own_am_hsign d M hβ hy hZ hσ)
  intro hzero
  have hlt1 : ρ.re < 1 := by
    by_contra hge
    exact own_entireL_ne_zero_of_one_le_re χ (not_lt.1 hge) hzero
  have hρ0 : ρ ≠ 0 := fun h0 => by
    have h2 : ρ.re = 0 := by rw [h0, Complex.zero_re]
    linarith
  have hρ1 : ρ ≠ 1 := fun h0 => by
    have h2 : ρ.re = 1 := by rw [h0, Complex.one_re]
    linarith
  have hr := hL (ρ - 1) (by rw [Complex.sub_re, Complex.one_re]; linarith)
  have hr' : -amRes d M (ρ - 1 + 1) = 0 := hr
  rw [sub_add_cancel] at hr'
  have hR : amRes d M ρ = 0 := neg_eq_zero.1 hr'
  have hq : ∀ ξ : DirichletCharacter ℂ M, entireL (quadTwist ξ d) ρ ≠ 0 :=
    fun ξ => hZ ξ ρ hρ.le le_rfl
  exact own_am_ord_zero d M hρ0 hρ1 hq hR χ hzero

/-! ## E500 (AM2) : le dépassement du porteur OFF -/

/-- Le choix externe du premier `d` de la classe dont aucune tordue ne s'annule sur `β ≤ Re s`, `|Im s| ≤ y`
(`exists_entireL_quadTwist_ne_zero`, théorème externe déclaré). -/
theorem own_twist_class (q : ℕ) [NeZero q] {β : ℝ} (y : ℝ) (hβ : 1 / 2 < β) :
    ∃ d : Nat.Primes, d = (9240 * q - 1 : ZMod (18480 * q)) ∧
      ∀ (ξ : DirichletCharacter ℂ (18480 * q)) (s : ℂ), β ≤ s.re → |s.im| ≤ y →
        entireL (quadTwist ξ d) s ≠ 0 := by
  have ha : IsUnit (9240 * q - 1 : ZMod (18480 * q)) :=
    .of_mul_eq_one (9240 * q - 1) (by grind [ZMod.natCast_self (18480 * q)])
  exact exists_entireL_quadTwist_ne_zero (N := 18480 * q) y hβ ha
    (fun d hd => class_prime_shape q d hd)

/-- **AM2.** Même énoncé que `offCarrier_forces_excess_beyond_junction`, sans appeler le critère de Landau externe :
le critère est redémontré par `own_no_zero_of_primeError_le`. -/
theorem offCarrier_forces_excess_own (K : RHV6Fresh.OffCarrier) :
    ∃ θ : ℝ, θ < 0 ∧ ∃ d : Nat.Primes, d = (9240 * 1 - 1 : ZMod (18480 * 1)) ∧
      ∀ C : ℝ, 0 < C → ∀ X : ℝ, ∃ x : ℝ, X ≤ x ∧ C * x ^ θ < primeError d (18480 * 1) x := by
  obtain ⟨hζ, hre, hlt⟩ := OffCarrier_mirror_zero K
  set ρ := RHV6Fresh.zeroPoint (RHV6Fresh.mirrorMember K.zero) with hρdef
  obtain ⟨β, β', hβ'half, hββ', hρβ⟩ : ∃ β β' : ℝ, 1 / 2 < β' ∧ β' < β ∧ β < ρ.re :=
    ⟨1 / 2 + (ρ.re - 1 / 2) / 2, 1 / 2 + (ρ.re - 1 / 2) / 4, by linarith, by linarith,
      by linarith⟩
  have hβ : (1 / 2 : ℝ) < β := lt_trans hβ'half hββ'
  have hβ1 : β < 1 := by linarith
  have h1 : ρ ≠ 1 := fun h ↦ by rw [h] at hlt; simp at hlt
  obtain ⟨d, hd, hz⟩ := own_twist_class 1 (|ρ.im|) hβ
  have hsh := class_prime_shape 1 d hd
  have hex : ¬ ∀ᶠ x in Filter.atTop, primeError d (18480 * 1) x ≤ x ^ (β - 1) := by
    intro hev
    exact own_no_zero_of_primeError_le (d : ℕ) (18480 * 1) hsh.1 hsh.2 hβ hβ1 hρβ hz hev _
      (entireL_zero_of_zeta_zero hζ h1)
  have hfreq : ∃ᶠ x in Filter.atTop, x ^ (β - 1) < primeError d (18480 * 1) x := by
    have := Filter.not_eventually.1 hex
    exact this.mono (fun x hx ↦ not_le.1 hx)
  refine ⟨β' - 1, by linarith, d, ?_, ?_⟩
  · first
      | exact hd
      | simpa using hd
  intro C hC X
  have hev : ∀ᶠ x : ℝ in Filter.atTop, X ≤ x ∧ 1 ≤ x ∧ C ≤ x ^ (β - β') := by
    filter_upwards [Filter.eventually_ge_atTop X, Filter.eventually_ge_atTop (1 : ℝ),
      (tendsto_rpow_atTop (sub_pos.2 hββ')).eventually_ge_atTop C] with x ha hb hc
    exact ⟨ha, hb, hc⟩
  obtain ⟨x, hxf, ha, hb, hc⟩ := (hfreq.and_eventually hev).exists
  refine ⟨x, ha, ?_⟩
  have hx0 : 0 < x := by linarith
  have hsplit : x ^ (β - 1) = x ^ (β - β') * x ^ (β' - 1) := by
    rw [← Real.rpow_add hx0]
    congr 1
    ring
  calc C * x ^ (β' - 1) ≤ x ^ (β - β') * x ^ (β' - 1) :=
        mul_le_mul_of_nonneg_right hc (Real.rpow_nonneg hx0.le _)
    _ = x ^ (β - 1) := hsplit.symm
    _ < _ := hxf

end RHClosure

assert_avoids RHClosure.own_no_zero_of_primeError_le : isPolar_primeError IsPolar.landau entireL_ne_zero_of_primeError_le New.grh riemannHypothesis eventually_primeError_le_rpow RHClosure.not_classCeiling_of_zero RHClosure.no_off_carrier_by_own_assembly RHClosure.riemannHypothesis_by_own_assembly LSeriesHasSum_mul_vonMangoldt tendsto_sub_mul_logDeriv_entireL analyticAt_entireL entireL_ne_zero exists_entireL_quadTwist_ne_zero
assert_avoids RHClosure.offCarrier_forces_excess_own : isPolar_primeError IsPolar.landau entireL_ne_zero_of_primeError_le New.grh riemannHypothesis eventually_primeError_le_rpow RHClosure.not_classCeiling_of_zero RHClosure.no_off_carrier_by_own_assembly RHClosure.riemannHypothesis_by_own_assembly RHClosure.offCarrier_forces_excess_beyond_junction LSeriesHasSum_mul_vonMangoldt tendsto_sub_mul_logDeriv_entireL analyticAt_entireL

#print axioms RHClosure.own_no_zero_of_primeError_le
#print axioms RHClosure.offCarrier_forces_excess_own

audit_external RHClosure.own_no_zero_of_primeError_le
audit_external RHClosure.offCarrier_forces_excess_own
