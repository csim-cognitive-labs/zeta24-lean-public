import Mathlib

/-!
# E502 (AS) : dérivées itérées de la transformée `∫₀^∞ E(v) e^{(1−s)v} dv` sous l'intégrale

Pré-enregistrement : `RHV6Fresh/PREENREGISTREMENT_E502_LA_FENETRE_LOINTAINE_PAR_NOTRE_CHAINE_20261204.md`.
Méthode de Levent Alpöge avec Claude (`IsPolar.eventually_moment_le`, paquet externe GRH, Apache 2.0) ; aucun
fichier de leur paquet n'est importé. Analyse sur Mathlib seul.
-/

open MeasureTheory Set Filter Topology

namespace RHClosure

/-- Intégrande de la `k`-ième dérivée : `(-v)^k E(v) e^{(1-z)v}`. -/
noncomputable def lapG (E : ℝ → ℝ) (k : ℕ) (z : ℂ) (v : ℝ) : ℂ :=
  ((-v : ℝ) : ℂ) ^ k * ((E v : ℝ) : ℂ) * Complex.exp ((1 - z) * (v : ℂ))

/-- `v ↦ v^k e^{-a v}` est intégrable sur `]0, ∞[` pour `a > 0`. -/
theorem as_int_pow_exp (k : ℕ) {a : ℝ} (ha : 0 < a) :
    IntegrableOn (fun v : ℝ ↦ v ^ k * Real.exp (-a * v)) (Ioi 0) := by
  have h := integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := (k : ℝ)) (b := a)
    (by have : (0 : ℝ) ≤ k := Nat.cast_nonneg k; linarith) one_pos ha
  refine h.congr_fun (fun v _ => ?_) measurableSet_Ioi
  simp [Real.rpow_natCast]

/-- Mesurabilité de l'intégrande. -/
theorem as_lapG_measurable {E : ℝ → ℝ} (hm : Measurable E) (k : ℕ) (z : ℂ) :
    Measurable (lapG E k z) := by
  unfold lapG
  have h1 : Measurable fun v : ℝ ↦ ((-v : ℝ) : ℂ) ^ k :=
    (by fun_prop : Continuous fun v : ℝ ↦ ((-v : ℝ) : ℂ) ^ k).measurable
  have h2 : Measurable fun v : ℝ ↦ ((E v : ℝ) : ℂ) := Complex.measurable_ofReal.comp hm
  have h3 : Measurable fun v : ℝ ↦ Complex.exp ((1 - z) * (v : ℂ)) :=
    (by fun_prop : Continuous fun v : ℝ ↦ Complex.exp ((1 - z) * (v : ℂ))).measurable
  exact (h1.mul h2).mul h3

/-- Norme de l'intégrande pour `v ≥ 0`. -/
theorem as_lapG_norm (E : ℝ → ℝ) (k : ℕ) (z : ℂ) {v : ℝ} (hv : 0 ≤ v) :
    ‖lapG E k z v‖ = v ^ k * |E v| * Real.exp ((1 - z.re) * v) := by
  unfold lapG
  have hre : ((1 - z) * (v : ℂ)).re = (1 - z.re) * v := by simp
  first
    | (rw [norm_mul, norm_mul, norm_pow, Complex.norm_real, Complex.norm_real, Complex.norm_exp,
        hre, Real.norm_eq_abs, Real.norm_eq_abs, abs_neg, abs_of_nonneg hv])
    | (simp [norm_mul, Complex.norm_exp, abs_of_nonneg hv, hre])

theorem as_C_nonneg {E : ℝ → ℝ} {C : ℝ} (hC : ∀ v : ℝ, 0 ≤ v → |E v| ≤ C * Real.exp v) :
    0 ≤ C := by
  have h := hC 0 le_rfl
  rw [Real.exp_zero, mul_one] at h
  exact (abs_nonneg _).trans h

/-- Intégrabilité de `(-v)^k E(v) e^{(1-s)v}` pour `re s > 2`. -/
theorem as_integrable_lapG {E : ℝ → ℝ} (hm : Measurable E) {C : ℝ}
    (hC : ∀ v : ℝ, 0 ≤ v → |E v| ≤ C * Real.exp v) (k : ℕ) {s : ℂ} (hs : 2 < s.re) :
    IntegrableOn (lapG E k s) (Ioi 0) := by
  have hC0 := as_C_nonneg hC
  have hint := (as_int_pow_exp k (by linarith : 0 < s.re - 2)).const_mul C
  refine hint.mono' (as_lapG_measurable hm k s).aestronglyMeasurable ?_
  refine MeasureTheory.ae_restrict_of_forall_mem measurableSet_Ioi (fun v hv => ?_)
  have hv0 : 0 < v := hv
  show ‖lapG E k s v‖ ≤ C * (v ^ k * Real.exp (-(s.re - 2) * v))
  rw [as_lapG_norm E k s hv0.le]
  have h1 : |E v| ≤ C * Real.exp v := hC v hv0.le
  have hX : 0 < Real.exp ((1 - s.re) * v) := Real.exp_pos _
  have hp : 0 ≤ v ^ k := pow_nonneg hv0.le _
  have h2 : Real.exp v * Real.exp ((1 - s.re) * v) = Real.exp (-(s.re - 2) * v) := by
    rw [← Real.exp_add]; congr 1; ring
  calc v ^ k * |E v| * Real.exp ((1 - s.re) * v)
      ≤ v ^ k * (C * Real.exp v) * Real.exp ((1 - s.re) * v) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 hp) hX.le
    _ = C * v ^ k * (Real.exp v * Real.exp ((1 - s.re) * v)) := by ring
    _ = C * (v ^ k * Real.exp (-(s.re - 2) * v)) := by rw [h2]; ring

/-- Dérivation sous l'intégrale d'un cran. -/
theorem as_hasDerivAt_step {E : ℝ → ℝ} (hm : Measurable E) {C : ℝ}
    (hC : ∀ v : ℝ, 0 ≤ v → |E v| ≤ C * Real.exp v) (k : ℕ) {s : ℂ} (hs : 2 < s.re) :
    HasDerivAt (fun z : ℂ ↦ ∫ v in Ioi (0 : ℝ), lapG E k z v)
      (∫ v in Ioi (0 : ℝ), lapG E (k + 1) s v) s := by
  have hC0 := as_C_nonneg hC
  obtain ⟨a, ha⟩ : ∃ a : ℝ, a = s.re - 2 := ⟨_, rfl⟩
  have hapos : 0 < a := by linarith
  have hhalf : 0 < a / 2 := by linarith
  have hball : Metric.ball s (a / 2) ∈ 𝓝 s := Metric.ball_mem_nhds s hhalf
  have hbound_int : Integrable (fun v : ℝ ↦ C * (v ^ (k + 1) * Real.exp (-(a / 2) * v)))
      (volume.restrict (Ioi (0 : ℝ))) :=
    (as_int_pow_exp (k + 1) hhalf).const_mul C
  have hmain := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := lapG E k) (F' := lapG E (k + 1))
    (bound := fun v : ℝ ↦ C * (v ^ (k + 1) * Real.exp (-(a / 2) * v)))
    (μ := volume.restrict (Ioi (0 : ℝ)))
    hball
    (Filter.Eventually.of_forall fun z ↦ (as_lapG_measurable hm k z).aestronglyMeasurable)
    (as_integrable_lapG hm hC k hs)
    (as_lapG_measurable hm (k + 1) s).aestronglyMeasurable
    (by
      refine MeasureTheory.ae_restrict_of_forall_mem measurableSet_Ioi (fun v hv z hz => ?_)
      have hv0 : 0 < v := hv
      have hz1 : dist z s < a / 2 := Metric.mem_ball.1 hz
      rw [dist_eq_norm] at hz1
      have hz2 : |(z - s).re| ≤ ‖z - s‖ := Complex.abs_re_le_norm _
      have hz3 : (z - s).re = z.re - s.re := Complex.sub_re z s
      have hz4 : -(a / 2) < z.re - s.re := by
        have := (abs_le.1 hz2).1
        rw [hz3] at this
        linarith
      have hzre : 2 + a / 2 < z.re := by linarith
      show ‖lapG E (k + 1) z v‖ ≤ C * (v ^ (k + 1) * Real.exp (-(a / 2) * v))
      rw [as_lapG_norm E (k + 1) z hv0.le]
      have h1 : |E v| ≤ C * Real.exp v := hC v hv0.le
      have hX : 0 < Real.exp ((1 - z.re) * v) := Real.exp_pos _
      have hp : 0 ≤ v ^ (k + 1) := pow_nonneg hv0.le _
      have h2 : Real.exp v * Real.exp ((1 - z.re) * v) ≤ Real.exp (-(a / 2) * v) := by
        rw [← Real.exp_add]
        apply Real.exp_le_exp.2
        nlinarith [mul_pos (sub_pos.2 hzre) hv0]
      calc v ^ (k + 1) * |E v| * Real.exp ((1 - z.re) * v)
          ≤ v ^ (k + 1) * (C * Real.exp v) * Real.exp ((1 - z.re) * v) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 hp) hX.le
        _ = C * v ^ (k + 1) * (Real.exp v * Real.exp ((1 - z.re) * v)) := by ring
        _ ≤ C * v ^ (k + 1) * Real.exp (-(a / 2) * v) :=
            mul_le_mul_of_nonneg_left h2 (mul_nonneg hC0 hp)
        _ = C * (v ^ (k + 1) * Real.exp (-(a / 2) * v)) := by ring)
    hbound_int
    (Filter.Eventually.of_forall fun v z _ ↦ by
      have h1 : HasDerivAt (fun w : ℂ ↦ (1 - w) * (v : ℂ)) (-(v : ℂ)) z := by
        have h0 := ((hasDerivAt_id' z : HasDerivAt (fun x : ℂ ↦ x) 1 z).const_sub (1 : ℂ)).mul_const
          (v : ℂ)
        first
          | exact h0.congr_deriv (by ring)
          | simpa using h0
      have h2 := h1.cexp
      have h3 := h2.const_mul (((-v : ℝ) : ℂ) ^ k * ((E v : ℝ) : ℂ))
      have e : ((-v : ℝ) : ℂ) ^ k * ((E v : ℝ) : ℂ) *
          (Complex.exp ((1 - z) * (v : ℂ)) * (-(v : ℂ))) = lapG E (k + 1) z v := by
        unfold lapG; push_cast; rw [pow_succ]; ring
      exact h3.congr_deriv e)
  exact hmain.2

/-- Récurrence : intégrabilité et formule pour les dérivées itérées. -/
theorem as_main {E : ℝ → ℝ} (hm : Measurable E) {C : ℝ}
    (hC : ∀ v : ℝ, 0 ≤ v → |E v| ≤ C * Real.exp v) (k : ℕ) :
    ∀ s : ℂ, 2 < s.re →
      IntegrableOn (lapG E k s) (Ioi 0) ∧
        iteratedDeriv k
          (fun z : ℂ ↦ ∫ v in Ioi (0 : ℝ), ((E v : ℝ) : ℂ) * Complex.exp ((1 - z) * (v : ℂ))) s =
        ∫ v in Ioi (0 : ℝ), lapG E k s v := by
  induction k with
  | zero =>
    intro s hs
    refine ⟨as_integrable_lapG hm hC 0 hs, ?_⟩
    simp only [iteratedDeriv_zero, lapG, pow_zero, one_mul]
  | succ k ih =>
    intro s hs
    refine ⟨as_integrable_lapG hm hC (k + 1) hs, ?_⟩
    have hnhd : {z : ℂ | 2 < z.re} ∈ 𝓝 s :=
      (isOpen_lt continuous_const Complex.continuous_re).mem_nhds hs
    have heq : iteratedDeriv k
        (fun z : ℂ ↦ ∫ v in Ioi (0 : ℝ), ((E v : ℝ) : ℂ) * Complex.exp ((1 - z) * (v : ℂ)))
        =ᶠ[𝓝 s] fun z : ℂ ↦ ∫ v in Ioi (0 : ℝ), lapG E k z v := by
      filter_upwards [hnhd] with z hz
      exact (ih z hz).2
    rw [iteratedDeriv_succ]
    exact heq.deriv_eq.trans (as_hasDerivAt_step hm hC k hs).deriv

/-- **AS1.** -/
theorem laplace_iteratedDeriv {E : ℝ → ℝ} (hm : Measurable E) {C : ℝ}
    (hC : ∀ v : ℝ, 0 ≤ v → |E v| ≤ C * Real.exp v) (k : ℕ) {s : ℂ} (hs : 2 < s.re) :
    IntegrableOn (fun v : ℝ ↦ ((-v : ℝ) : ℂ) ^ k * ((E v : ℝ) : ℂ) * Complex.exp ((1 - s) * (v : ℂ)))
        (Ioi 0) ∧
      iteratedDeriv k
          (fun z : ℂ ↦ ∫ v in Ioi (0 : ℝ), ((E v : ℝ) : ℂ) * Complex.exp ((1 - z) * (v : ℂ))) s =
        ∫ v in Ioi (0 : ℝ), ((-v : ℝ) : ℂ) ^ k * ((E v : ℝ) : ℂ) * Complex.exp ((1 - s) * (v : ℂ)) :=
  as_main hm hC k s hs

/-- **AS2.** -/
theorem laplace_iteratedDeriv_at_four {E : ℝ → ℝ} (hm : Measurable E) {C : ℝ}
    (hC : ∀ v : ℝ, 0 ≤ v → |E v| ≤ C * Real.exp v) (k : ℕ) :
    IntegrableOn (fun v : ℝ ↦ v ^ k * Real.exp (-3 * v) * E v) (Ioi 0) ∧
      iteratedDeriv k
          (fun z : ℂ ↦ ∫ v in Ioi (0 : ℝ), ((E v : ℝ) : ℂ) * Complex.exp ((1 - z) * (v : ℂ))) 4 =
        (((-1 : ℝ) ^ k * ∫ v in Ioi (0 : ℝ), v ^ k * Real.exp (-3 * v) * E v : ℝ) : ℂ) := by
  have hs4 : 2 < (4 : ℂ).re := by
    first | norm_num | (simp; norm_num) | simp
  refine ⟨?_, ?_⟩
  · refine ((as_int_pow_exp k (by norm_num : (0 : ℝ) < 2)).const_mul C).mono' ?_ ?_
    · first
        | exact (((measurable_id.pow_const k).mul
            (Real.measurable_exp.comp (measurable_const.mul measurable_id))).mul hm).aestronglyMeasurable
        | fun_prop
        | measurability
    · refine MeasureTheory.ae_restrict_of_forall_mem measurableSet_Ioi (fun v hv => ?_)
      have hv0 : 0 < v := hv
      show ‖v ^ k * Real.exp (-3 * v) * E v‖ ≤ C * (v ^ k * Real.exp (-2 * v))
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (pow_nonneg hv0.le k),
        abs_of_pos (Real.exp_pos _)]
      have h1 : |E v| ≤ C * Real.exp v := hC v hv0.le
      have h3 : 0 ≤ v ^ k * Real.exp (-3 * v) :=
        mul_nonneg (pow_nonneg hv0.le k) (Real.exp_pos _).le
      have h4 : Real.exp (-2 * v) = Real.exp (-3 * v) * Real.exp v := by
        rw [← Real.exp_add]; congr 1; ring
      calc v ^ k * Real.exp (-3 * v) * |E v|
          ≤ v ^ k * Real.exp (-3 * v) * (C * Real.exp v) := mul_le_mul_of_nonneg_left h1 h3
        _ = C * (v ^ k * Real.exp (-2 * v)) := by rw [h4]; ring
  · have hpt : ∀ v : ℝ, lapG E k 4 v =
        (((-1 : ℝ) ^ k * (v ^ k * Real.exp (-3 * v) * E v) : ℝ) : ℂ) := by
      intro v
      unfold lapG
      have e1 : (1 - (4 : ℂ)) * (v : ℂ) = -3 * (v : ℂ) := by ring
      rw [e1]
      push_cast
      first
        | (rw [neg_pow (v : ℂ) k]; ring)
        | ring
    rw [(as_main hm hC k 4 hs4).2]
    calc ∫ v in Ioi (0 : ℝ), lapG E k 4 v
        = ∫ v in Ioi (0 : ℝ), (((-1 : ℝ) ^ k * (v ^ k * Real.exp (-3 * v) * E v) : ℝ) : ℂ) := by
          first
            | exact setIntegral_congr_fun measurableSet_Ioi (fun v _ => hpt v)
            | (congr 1; funext v; exact hpt v)
            | simp_rw [hpt]
      _ = (((∫ v in Ioi (0 : ℝ), (-1 : ℝ) ^ k * (v ^ k * Real.exp (-3 * v) * E v) : ℝ)) : ℂ) := by
          first
            | exact integral_complex_ofReal
            | exact integral_ofReal
      _ = (((-1 : ℝ) ^ k * ∫ v in Ioi (0 : ℝ), v ^ k * Real.exp (-3 * v) * E v : ℝ) : ℂ) := by
          rw [integral_const_mul]

end RHClosure

#print axioms RHClosure.laplace_iteratedDeriv
#print axioms RHClosure.laplace_iteratedDeriv_at_four
