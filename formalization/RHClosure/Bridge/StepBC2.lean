import Bridge.StepBC
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.NumberTheory.LSeries.DirichletContinuation
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Complex.CauchyIntegral

/-!
# E505 (BC2) : borne, transformée de Mellin et intégrale de queue de la série thêta d'un caractère, par nos preuves

Les définitions `gaussianMonomial`, `gaussianTheta`, `thetaTailIntegral`, `gaussianMellin` sont de Levent Alpöge avec
Claude (paquet externe GRH, Apache 2.0) ; seules les 29 premières lignes de `MellinTheta.lean` ont été lues. Les trois
énoncés `own_*` sont ceux des lemmes de même nom (sans le préfixe) ; ces lemmes ne sont pas appelés et aucun corps de
preuve du dossier `Lib/Analytic` n'a été lu.

Route. (1) Borne : pour `t ≥ 1`, `own_summable_and_norm_gaussianTheta_le` ; pour `t < 1`, la sommation de Poisson
(`own_gaussianTheta_poisson_summation`) et `|𝓕⁻ χ| ≤ 1`. (2) Mellin : les deux membres sont holomorphes sur `Re s > 0`
(`own_mellin_differentiableOn_and_bounded`, `own_gaussianMellin_differentiableOn_and_bdd`, `LFunction` entière), égaux sur
`Re s > 1` (`own_mellin_gaussianTheta`), principe des zéros isolés sur le demi-plan convexe. (3) Queue : changement de
variable `t = 1/(q u)` (`integral_image_eq_integral_abs_deriv_smul`) et équation fonctionnelle
(`own_norm_gaussianTheta_functional_equation`), intégrabilité par la borne de (1) et l'intégrale Gamma en `1/2`.
-/

open Complex Filter MeasureTheory Real Set ZMod

namespace RHClosure

variable {j : Fin 2} {q : ℕ} {t : ℝ} {s : ℂ}

/-! ## Borne -/

theorem own_norm_gaussianTheta_char_le [NeZero q] {χ : DirichletCharacter ℂ q}
    (h1 : χ ≠ 1) (hp : χ (-1) = (-1) ^ j.1) (h : 0 < t) :
    ‖gaussianTheta j (χ ·) t‖ ≤ 3 * q * rexp 1 * rexp (-t) := by
  have hqpos : (0 : ℝ) < q := Nat.cast_pos.2 (NeZero.pos q)
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast NeZero.pos q
  have he1 : (1 : ℝ) ≤ rexp 1 := Real.one_le_exp (by norm_num)
  have hE : 0 < rexp (-t) := Real.exp_pos _
  have hqe : (1 : ℝ) ≤ (q : ℝ) * rexp 1 := by
    nlinarith [mul_nonneg (sub_nonneg.2 hq1) (sub_nonneg.2 he1)]
  by_cases ht1 : 1 ≤ t
  · have hb := (own_summable_and_norm_gaussianTheta_le (j := j) (c := fun n : ℕ => χ (n : ZMod q))
      (fun n => DirichletCharacter.norm_le_one χ _) h).2
    have hb2 : 3 * rexp (-t) / t ≤ 3 * rexp (-t) := by
      rw [div_le_iff₀ h]
      nlinarith [mul_nonneg hE.le (sub_nonneg.2 ht1)]
    have h3 : 3 * rexp (-t) ≤ 3 * q * rexp 1 * rexp (-t) := by
      nlinarith [mul_nonneg hE.le (sub_nonneg.2 hqe)]
    linarith
  · push_neg at ht1
    have hP := own_gaussianTheta_poisson_summation (j := j) (χ := χ) h1 hp h
    have hqt : 0 < (q : ℝ) * t := mul_pos hqpos h
    have hs : 0 < ((q : ℝ) * t)⁻¹ := inv_pos.2 hqt
    have hb := (own_summable_and_norm_gaussianTheta_le (j := j)
      (c := fun n : ℕ => (𝓕⁻ ⇑χ) (n : ZMod q)) (fun n => bc_norm_invDFT_le χ _) hs).2
    have hE1 : rexp (-((q : ℝ) * t)⁻¹) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    have hinv : (q : ℝ) * t * ((q : ℝ) * t)⁻¹ = 1 := mul_inv_cancel₀ hqt.ne'
    have h3 : 3 * rexp (-((q : ℝ) * t)⁻¹) / ((q : ℝ) * t)⁻¹ ≤ 3 * ((q : ℝ) * t) := by
      rw [div_le_iff₀ hs]
      nlinarith [hinv, hE1]
    have h4 : t * ‖gaussianTheta j (χ ·) t‖ ≤ t * (3 * q) := by
      calc t * ‖gaussianTheta j (χ ·) t‖ = ‖gaussianTheta j (𝓕⁻ χ ·) ((q : ℝ) * t)⁻¹‖ := hP
        _ ≤ 3 * ((q : ℝ) * t) := hb.trans h3
        _ = t * (3 * q) := by ring
    have h5 : ‖gaussianTheta j (χ ·) t‖ ≤ 3 * q := le_of_mul_le_mul_left h4 h
    have h6 : 1 ≤ rexp 1 * rexp (-t) := by
      rw [← Real.exp_add]
      exact Real.one_le_exp (by linarith)
    calc ‖gaussianTheta j (χ ·) t‖ ≤ 3 * q := h5
      _ = 3 * q * 1 := by ring
      _ ≤ 3 * q * (rexp 1 * rexp (-t)) := mul_le_mul_of_nonneg_left h6 (by positivity)
      _ = 3 * q * rexp 1 * rexp (-t) := by ring

/-! ## Mesurabilité et transformée de Mellin -/

lemma bc2_meas (χ : DirichletCharacter ℂ q) :
    Measurable (fun t : ℝ => gaussianTheta j (χ ·) t) := by
  unfold gaussianTheta
  refine Measurable.tsum (fun n : ℕ+ => ?_)
  exact measurable_const.mul (Complex.measurable_ofReal.comp
    ((bb_cont (j := j)).measurable.comp (measurable_const.mul measurable_id)))

theorem own_mellin_gaussianTheta_char [NeZero q] {χ : DirichletCharacter ℂ q}
    (h1 : χ ≠ 1) (hp : χ (-1) = (-1) ^ j.1) (hs : 0 < s.re) :
    mellin (gaussianTheta j (χ ·)) s = gaussianMellin j s * χ.LFunction s := by
  have hb : ∀ {t : ℝ}, 0 < t →
      ‖gaussianTheta j (χ ·) t‖ ≤ (3 * (q : ℝ) * rexp 1) * rexp (-t) := by
    intro t ht
    exact own_norm_gaussianTheta_char_le (j := j) (χ := χ) h1 hp ht
  have hm : AEStronglyMeasurable (gaussianTheta j (fun n : ℕ => χ (n : ZMod q))) volume :=
    (bc2_meas (j := j) χ).aestronglyMeasurable
  have hdiff := (own_mellin_differentiableOn_and_bounded (D := 3 * (q : ℝ) * rexp 1)
    (f := gaussianTheta j (fun n : ℕ => χ (n : ZMod q))) hb hm).1
  have hG : DifferentiableOn ℂ (fun z => gaussianMellin j z * χ.LFunction z) {z : ℂ | 0 < z.re} :=
    (own_gaussianMellin_differentiableOn_and_bdd (j := j)).1.mul
      ((DirichletCharacter.differentiable_LFunction h1).differentiableOn)
  have hU : IsOpen {z : ℂ | 0 < z.re} := isOpen_lt continuous_const Complex.continuous_re
  have hpre : IsPreconnected {z : ℂ | 0 < z.re} := (convex_halfSpace_re_gt 0).isPreconnected
  have h2mem : (2 : ℂ) ∈ {z : ℂ | 0 < z.re} := by
    show (0 : ℝ) < (2 : ℂ).re
    norm_num
  have hev : (mellin (gaussianTheta j (fun n : ℕ => χ (n : ZMod q)))) =ᶠ[nhds (2 : ℂ)]
      (fun z => gaussianMellin j z * χ.LFunction z) := by
    have hopen : IsOpen {z : ℂ | 1 < z.re} := isOpen_lt continuous_const Complex.continuous_re
    have hmem : (2 : ℂ) ∈ {z : ℂ | 1 < z.re} := by
      show (1 : ℝ) < (2 : ℂ).re
      norm_num
    filter_upwards [hopen.mem_nhds hmem] with z hz
    have hz' : 1 < z.re := hz
    rw [own_mellin_gaussianTheta (j := j) (c := fun n : ℕ => χ (n : ZMod q))
      (fun n => DirichletCharacter.norm_le_one χ _) hz', DirichletCharacter.LFunction_eq_LSeries χ hz']
  have heq := AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq (hdiff.analyticOnNhd hU)
    (hG.analyticOnNhd hU) hpre h2mem hev
  exact heq (show s ∈ {z : ℂ | 0 < z.re} from hs)

/-! ## Intégrale de queue -/

lemma bc2_alg (Q U A a r : ℝ) (ha : 0 < a) (hr : 0 < r) (hQ : Q = a ^ 2) (hU : U = r ^ 2) :
    Q⁻¹ * (U ^ 2)⁻¹ * (a * U * A / (a⁻¹ * r⁻¹)) = A / r := by
  subst hQ hU
  have ha' : a ≠ 0 := ha.ne'
  have hr' : r ≠ 0 := hr.ne'
  first
  | (field_simp; done)
  | (field_simp; ring)

lemma bc2_tail {φ : ℝ → ℝ} {Q T : ℝ} (hQ : 0 < Q) (hT : 0 < T) (hQT : Q ≤ T ^ 2)
    (hnn : ∀ t, 0 ≤ φ t) (hint : IntegrableOn φ (Ioi 0))
    (hsym : ∀ u : ℝ, 0 < u → (Q⁻¹ * (u ^ 2)⁻¹) * φ (Q⁻¹ * u⁻¹) = φ u) :
    ∫ t in Ioi (0 : ℝ), φ t ≤ 2 * ∫ t in Ioi T⁻¹, φ t := by
  have hTi : 0 < T⁻¹ := inv_pos.2 hT
  have hle : T⁻¹ ≤ T / Q := by
    rw [inv_eq_one_div, div_le_div_iff₀ hT hQ]
    nlinarith
  have hsplit : ∫ t in Ioi (0 : ℝ), φ t =
      (∫ t in Ioo (0 : ℝ) T⁻¹, φ t) + ∫ t in Ici T⁻¹, φ t := by
    have hU : Ioo (0 : ℝ) T⁻¹ ∪ Ici T⁻¹ = Ioi 0 := Set.Ioo_union_Ici_eq_Ioi hTi
    have hdisj : Disjoint (Ioo (0 : ℝ) T⁻¹) (Ici T⁻¹) :=
      Set.disjoint_left.2 fun x hx hx' => (not_lt.2 hx') hx.2
    have hi1 : IntegrableOn φ (Ioo 0 T⁻¹) := hint.mono_set (fun x hx => hx.1)
    have hi2 : IntegrableOn φ (Ici T⁻¹) := hint.mono_set (fun x hx => lt_of_lt_of_le hTi hx)
    rw [← hU]
    exact setIntegral_union hdisj measurableSet_Ici hi1 hi2
  have hsub : ∫ t in Ioo (0 : ℝ) T⁻¹, φ t = ∫ u in Ioi (T / Q), φ u := by
    have himg : (fun u : ℝ => Q⁻¹ * u⁻¹) '' Ioi (T / Q) = Ioo (0 : ℝ) T⁻¹ := by
      ext x
      constructor
      · rintro ⟨u, hu, rfl⟩
        have hu' : T / Q < u := hu
        have hu0 : 0 < u := lt_trans (div_pos hT hQ) hu'
        show Q⁻¹ * u⁻¹ ∈ Ioo (0 : ℝ) T⁻¹
        refine ⟨mul_pos (inv_pos.2 hQ) (inv_pos.2 hu0), ?_⟩
        have h3 : T < Q * u := by
          rw [div_lt_iff₀ hQ] at hu'
          linarith
        calc Q⁻¹ * u⁻¹ = (Q * u)⁻¹ := (mul_inv Q u).symm
          _ < T⁻¹ := inv_strictAnti₀ hT h3
      · rintro ⟨hx0, hxT⟩
        have hQx : 0 < Q * x := mul_pos hQ hx0
        refine ⟨(Q * x)⁻¹, ?_, ?_⟩
        · show T / Q < (Q * x)⁻¹
          have h3 : x * T < 1 := by
            have := mul_lt_mul_of_pos_right hxT hT
            rwa [inv_mul_cancel₀ hT.ne'] at this
          rw [← one_div, div_lt_div_iff₀ hQ hQx]
          nlinarith [mul_lt_mul_of_pos_left h3 hQ]
        · show Q⁻¹ * ((Q * x)⁻¹)⁻¹ = x
          rw [inv_inv, inv_mul_cancel_left₀ hQ.ne']
    have hderiv : ∀ u ∈ Ioi (T / Q), HasDerivWithinAt (fun u : ℝ => Q⁻¹ * u⁻¹)
        (Q⁻¹ * (-(u ^ 2)⁻¹)) (Ioi (T / Q)) u := by
      intro u hu
      have hu0 : 0 < u := lt_trans (div_pos hT hQ) hu
      exact ((hasDerivAt_inv hu0.ne').const_mul Q⁻¹).hasDerivWithinAt
    have hinj : InjOn (fun u : ℝ => Q⁻¹ * u⁻¹) (Ioi (T / Q)) := by
      intro u _ v _ huv
      exact inv_injective (mul_left_cancel₀ (inv_pos.2 hQ).ne' huv)
    have hcov := integral_image_eq_integral_abs_deriv_smul (s := Ioi (T / Q))
      (f := fun u : ℝ => Q⁻¹ * u⁻¹) (f' := fun u : ℝ => Q⁻¹ * (-(u ^ 2)⁻¹))
      measurableSet_Ioi hderiv hinj φ
    rw [himg] at hcov
    rw [hcov]
    refine setIntegral_congr_fun measurableSet_Ioi fun u hu => ?_
    have hu0 : 0 < u := lt_trans (div_pos hT hQ) hu
    show |Q⁻¹ * (-(u ^ 2)⁻¹)| • φ (Q⁻¹ * u⁻¹) = φ u
    have hpos : 0 < Q⁻¹ * (u ^ 2)⁻¹ := by positivity
    have habs : |Q⁻¹ * (-(u ^ 2)⁻¹)| = Q⁻¹ * (u ^ 2)⁻¹ := by
      rw [mul_neg, abs_neg, abs_of_pos hpos]
    rw [habs, smul_eq_mul]
    exact hsym u hu0
  have hmono : ∫ u in Ioi (T / Q), φ u ≤ ∫ u in Ioi T⁻¹, φ u := by
    refine setIntegral_mono_set (hint.mono_set (Ioi_subset_Ioi hTi.le)) ?_ ?_
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      exact hnn x
    · exact (Ioi_subset_Ioi hle).eventuallyLE
  have hIci : ∫ t in Ici T⁻¹, φ t = ∫ t in Ioi T⁻¹, φ t := integral_Ici_eq_integral_Ioi
  linarith [hsplit, hsub, hmono, hIci]

theorem own_thetaTailIntegral_zero_le_two_mul [NeZero q] {χ : DirichletCharacter ℂ q}
    (h1 : χ ≠ 1) (hp : χ (-1) = (-1) ^ j.1) (hχ : χ.IsPrimitive) {T : ℝ} (hT : 0 < T)
    (h : q ≤ T ^ 2) :
    thetaTailIntegral j (χ ·) 0 ≤ 2 * thetaTailIntegral j (χ ·) T⁻¹ := by
  have hq : (0 : ℝ) < q := Nat.cast_pos.2 (NeZero.pos q)
  have hD : ∀ t : ℝ, 0 < t → ‖gaussianTheta j (χ ·) t‖ / √t ≤
      (3 * (q : ℝ) * rexp 1) * (rexp (-t) * t ^ ((1 / 2 : ℝ) - 1)) := by
    intro t ht
    have hb := own_norm_gaussianTheta_char_le (j := j) (χ := χ) h1 hp ht
    have e : t ^ ((1 / 2 : ℝ) - 1) = (√t)⁻¹ := by
      rw [show (1 / 2 : ℝ) - 1 = -(1 / 2) by norm_num, Real.rpow_neg ht.le, ← Real.sqrt_eq_rpow]
    rw [e, div_eq_mul_inv]
    calc ‖gaussianTheta j (χ ·) t‖ * (√t)⁻¹ ≤ (3 * (q : ℝ) * rexp 1 * rexp (-t)) * (√t)⁻¹ :=
          mul_le_mul_of_nonneg_right hb (inv_nonneg.2 (Real.sqrt_nonneg t))
      _ = (3 * (q : ℝ) * rexp 1) * (rexp (-t) * (√t)⁻¹) := by ring
  have hmφ : Measurable (fun t : ℝ => ‖gaussianTheta j (χ ·) t‖ / √t) := by
    first
    | exact (bc2_meas (j := j) χ).norm.div Real.continuous_sqrt.measurable
    | (have := bc2_meas (j := j) χ; fun_prop)
  have hint : IntegrableOn (fun t : ℝ => ‖gaussianTheta j (χ ·) t‖ / √t) (Ioi 0) := by
    have hg : IntegrableOn (fun t : ℝ =>
        (3 * (q : ℝ) * rexp 1) * (rexp (-t) * t ^ ((1 / 2 : ℝ) - 1))) (Ioi 0) :=
      (Real.GammaIntegral_convergent (by norm_num : (0 : ℝ) < 1 / 2)).const_mul _
    refine Integrable.mono' hg hmφ.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht' : 0 < t := ht
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (norm_nonneg _) (Real.sqrt_nonneg _))]
    exact hD t ht'
  have hsym : ∀ u : ℝ, 0 < u → (((q : ℝ))⁻¹ * (u ^ 2)⁻¹) *
      (‖gaussianTheta j (χ ·) (((q : ℝ))⁻¹ * u⁻¹)‖ / √(((q : ℝ))⁻¹ * u⁻¹)) =
      ‖gaussianTheta j (χ ·) u‖ / √u := by
    intro u hu0
    have hFE := own_norm_gaussianTheta_functional_equation (j := j) (χ := χ) h1 hp hχ hu0
    have hB : ‖gaussianTheta j (χ ·) (((q : ℝ))⁻¹ * u⁻¹)‖ =
        √(q : ℝ) * u * ‖gaussianTheta j (χ ·) u‖ := by
      rw [← mul_inv]
      exact hFE.symm
    have hsq : √(((q : ℝ))⁻¹ * u⁻¹) = (√(q : ℝ))⁻¹ * (√u)⁻¹ := by
      rw [Real.sqrt_mul (inv_nonneg.2 hq.le), Real.sqrt_inv, Real.sqrt_inv]
    have ha : 0 < √(q : ℝ) := Real.sqrt_pos.2 hq
    have hr : 0 < √u := Real.sqrt_pos.2 hu0
    rw [hB, hsq]
    exact bc2_alg _ _ _ _ _ ha hr (Real.sq_sqrt hq.le).symm (Real.sq_sqrt hu0.le).symm
  exact bc2_tail (φ := fun t : ℝ => ‖gaussianTheta j (χ ·) t‖ / √t) (Q := (q : ℝ)) hq hT h
    (fun t => div_nonneg (norm_nonneg _) (Real.sqrt_nonneg _)) hint hsym

end RHClosure

assert_avoids RHClosure.own_norm_gaussianTheta_char_le : two_mul_gaussianTheta poisson_summation_gaussianMonomial gaussianTheta_poisson_summation norm_gaussianTheta_functional_equation norm_gaussianTheta_char_le mellin_gaussianTheta_char thetaTailIntegral_zero_le_two_mul norm_gaussSum_of_isPrimitive polya_vinogradov norm_gaussianMonomial_le summable_and_norm_gaussianTheta_le mellin_differentiableOn_and_bounded gaussianMellin_eq gaussianMellin_differentiableOn_and_bdd exists_pos_le_norm_gaussianMellin mellin_gaussianTheta New.grh riemannHypothesis eventually_primeError_le_rpow
assert_avoids RHClosure.own_mellin_gaussianTheta_char : two_mul_gaussianTheta poisson_summation_gaussianMonomial gaussianTheta_poisson_summation norm_gaussianTheta_functional_equation norm_gaussianTheta_char_le mellin_gaussianTheta_char thetaTailIntegral_zero_le_two_mul norm_gaussSum_of_isPrimitive polya_vinogradov norm_gaussianMonomial_le summable_and_norm_gaussianTheta_le mellin_differentiableOn_and_bounded gaussianMellin_eq gaussianMellin_differentiableOn_and_bdd exists_pos_le_norm_gaussianMellin mellin_gaussianTheta New.grh riemannHypothesis eventually_primeError_le_rpow
assert_avoids RHClosure.own_thetaTailIntegral_zero_le_two_mul : two_mul_gaussianTheta poisson_summation_gaussianMonomial gaussianTheta_poisson_summation norm_gaussianTheta_functional_equation norm_gaussianTheta_char_le mellin_gaussianTheta_char thetaTailIntegral_zero_le_two_mul norm_gaussSum_of_isPrimitive polya_vinogradov norm_gaussianMonomial_le summable_and_norm_gaussianTheta_le mellin_differentiableOn_and_bounded gaussianMellin_eq gaussianMellin_differentiableOn_and_bdd exists_pos_le_norm_gaussianMellin mellin_gaussianTheta New.grh riemannHypothesis eventually_primeError_le_rpow

#print axioms RHClosure.own_norm_gaussianTheta_char_le
#print axioms RHClosure.own_mellin_gaussianTheta_char
#print axioms RHClosure.own_thetaTailIntegral_zero_le_two_mul
