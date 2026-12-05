import Bridge.StepBC2
import Mathlib.Analysis.Complex.Hadamard
import Mathlib.NumberTheory.LSeries.Dirichlet

/-!
# E505 (BD) : borne des trois droites en un zéro de `L(·, χ)`, par nos preuves

Les définitions `gaussianMonomial`, `gaussianTheta`, `thetaTailIntegral`, `gaussianMellin` sont de Levent Alpöge avec
Claude (paquet externe GRH, Apache 2.0) ; seules les 29 premières lignes de `MellinTheta.lean` ont été lues. Aucun corps
de preuve du dossier `Lib/Analytic` n'a été lu ; seuls Mathlib et nos modules `own_*` sont utilisés.

Route. Soit `Γ = gaussianMellin j`, `Λ = mellin θ_χ` (`= Γ · L(·, χ)`), `M = mellin (1_{t > 1/T} θ_{χμ})` et
`F = Γ² − Λ M`, holomorphe et bornée sur la bande `1/2 ≤ Re ≤ 2`. En `Re = 1/2` : `|F| ≤ G² + 2AB ≤ (9 + G²) P²`
(`P = T^{2η}`, `A + B ≤ P`). En `Re = 2` : `Λ · mellin θ_{χμ} = Γ²` (`L(·,χ) · L(·,χμ) = 1`), donc
`F = Λ · mellin (1_{t ≤ 1/T} θ_{χμ})`, `|F| ≤ 9/T`. Hadamard (trois droites, Mathlib) donne en un zéro `s` de `L(·, χ)`
(où `F s = Γ(s)²`) : `|Γ(s)|² ≤ a · T^{−θ}`, `θ ≥ 6η`.
-/

open Complex Filter MeasureTheory Real Set ZMod
open scoped ArithmeticFunction.Moebius

namespace RHClosure

variable {j : Fin 2}

/-! ## Mesurabilité et bornes sur la droite `Re = 2` -/

lemma bd_meas (c : ℕ → ℂ) : Measurable (fun t : ℝ => gaussianTheta j c t) := by
  unfold gaussianTheta
  refine Measurable.tsum (fun n : ℕ+ => ?_)
  exact measurable_const.mul (Complex.measurable_ofReal.comp
    ((bb_cont (j := j)).measurable.comp (measurable_const.mul measurable_id)))

lemma bd_integrand_meas (c : ℕ → ℂ) (z : ℂ) :
    Measurable (fun t : ℝ => (t : ℂ) ^ (z - 1) • gaussianTheta j c t) := by
  simp only [smul_eq_mul]
  exact (Complex.measurable_ofReal.pow_const (z - 1)).mul (bd_meas (j := j) c)

lemma bd_right_pt {c : ℕ → ℂ} (hc : ∀ n, ‖c n‖ ≤ 1) {z : ℂ} (hz : z.re = 2) {t : ℝ} (ht : 0 < t) :
    ‖(t : ℂ) ^ (z - 1) • gaussianTheta j c t‖ ≤ 3 * rexp (-t) := by
  have hre : (z - 1).re = z.re - 1 := by simp
  rw [norm_smul, Complex.norm_cpow_eq_rpow_re_of_pos ht, hre, hz]
  have h := (own_summable_and_norm_gaussianTheta_le (j := j) hc ht).2
  have e : t ^ ((2 : ℝ) - 1) = t := by norm_num
  rw [e]
  calc t * ‖gaussianTheta j c t‖ ≤ t * (3 * rexp (-t) / t) := mul_le_mul_of_nonneg_left h ht.le
    _ = 3 * rexp (-t) := by field_simp

lemma bd_right_int {c : ℕ → ℂ} (hc : ∀ n, ‖c n‖ ≤ 1) {z : ℂ} (hz : z.re = 2) :
    IntegrableOn (fun t : ℝ => (t : ℂ) ^ (z - 1) • gaussianTheta j c t) (Ioi 0) := by
  have hexp0 : IntegrableOn (fun x : ℝ => rexp (-x)) (Ioi 0) := by
    simpa using exp_neg_integrableOn_Ioi 0 one_pos
  have hexp := hexp0.const_mul 3
  refine Integrable.mono' hexp (bd_integrand_meas (j := j) c z).aestronglyMeasurable.restrict ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  exact bd_right_pt hc hz (show (0 : ℝ) < t from ht)

lemma bd_right_bound {c : ℕ → ℂ} (hc : ∀ n, ‖c n‖ ≤ 1) {z : ℂ} (hz : z.re = 2) :
    ‖mellin (gaussianTheta j c) z‖ ≤ 3 := by
  have hexp0 : IntegrableOn (fun x : ℝ => rexp (-x)) (Ioi 0) := by
    simpa using exp_neg_integrableOn_Ioi 0 one_pos
  have hexp := hexp0.const_mul 3
  unfold mellin
  refine (norm_integral_le_of_norm_le hexp ?_).trans (le_of_eq ?_)
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact bd_right_pt hc hz (show (0 : ℝ) < t from ht)
  · rw [integral_const_mul, integral_exp_neg_Ioi_zero]
    norm_num

/-! ## Découpage en `1/T` -/

lemma bd_split {g : ℝ → ℂ} {a : ℝ} (ha : 0 < a) (hint : IntegrableOn g (Ioi 0)) (C : ℝ)
    (hC : ∀ t ∈ Ioc (0 : ℝ) a, ‖g t‖ ≤ C) :
    ‖(∫ t in Ioi (0 : ℝ), g t) - ∫ t in Ioi (0 : ℝ), (Ioi a).indicator g t‖ ≤ C * a := by
  have h1 : ∫ t in Ioi (0 : ℝ), (Ioi a).indicator g t = ∫ t in Ioi a, g t := by
    rw [setIntegral_indicator measurableSet_Ioi, Set.inter_eq_right.2 (Ioi_subset_Ioi ha.le)]
  have hs : Ioc (0 : ℝ) a ∪ Ioi a = Ioi 0 := Ioc_union_Ioi_eq_Ioi ha.le
  have hdisj : Disjoint (Ioc (0 : ℝ) a) (Ioi a) :=
    Set.disjoint_left.2 fun x hx hx' => (not_lt.2 hx.2) hx'
  have hI1 : IntegrableOn g (Ioc 0 a) := hint.mono_set Ioc_subset_Ioi_self
  have hI2 : IntegrableOn g (Ioi a) := hint.mono_set (Ioi_subset_Ioi ha.le)
  have h2 : ∫ t in Ioi (0 : ℝ), g t = (∫ t in Ioc 0 a, g t) + ∫ t in Ioi a, g t := by
    rw [← setIntegral_union hdisj measurableSet_Ioi hI1 hI2, hs]
  have h3 : ‖∫ t in Ioc (0 : ℝ) a, g t‖ ≤ C * volume.real (Ioc (0 : ℝ) a) :=
    norm_setIntegral_le_of_norm_le_const measure_Ioc_lt_top hC
  rw [Real.volume_real_Ioc_of_le ha.le, sub_zero] at h3
  rw [h1, h2, add_sub_cancel_right]
  exact h3

lemma bd_tail {c : ℕ → ℂ} (hc : ∀ n, ‖c n‖ ≤ 1) {z : ℂ} (hz : z.re = 2) {T : ℝ} (hT : 0 < T) :
    ‖mellin (gaussianTheta j c) z - mellin ((Ioi T⁻¹).indicator (gaussianTheta j c)) z‖ ≤ 3 / T := by
  have hTi : 0 < T⁻¹ := inv_pos.2 hT
  obtain ⟨g, hg⟩ : ∃ g : ℝ → ℂ, ∀ t, g t = (t : ℂ) ^ (z - 1) • gaussianTheta j c t :=
    ⟨_, fun _ => rfl⟩
  have hint : IntegrableOn g (Ioi 0) := by
    have : g = fun t : ℝ => (t : ℂ) ^ (z - 1) • gaussianTheta j c t := funext hg
    rw [this]
    exact bd_right_int hc hz
  have hm1 : mellin (gaussianTheta j c) z = ∫ t in Ioi (0 : ℝ), g t := by
    unfold mellin
    exact setIntegral_congr_fun measurableSet_Ioi (fun t _ => (hg t).symm)
  have hm2 : mellin ((Ioi T⁻¹).indicator (gaussianTheta j c)) z
      = ∫ t in Ioi (0 : ℝ), (Ioi T⁻¹).indicator g t := by
    unfold mellin
    refine setIntegral_congr_fun measurableSet_Ioi (fun t _ => ?_)
    by_cases h : t ∈ Ioi T⁻¹
    · simp only [Set.indicator_of_mem h, hg]
    · simp only [Set.indicator_of_notMem h, smul_zero]
  rw [hm1, hm2]
  have hC : ∀ t ∈ Ioc (0 : ℝ) T⁻¹, ‖g t‖ ≤ 3 := by
    intro t ht
    have ht0 : 0 < t := ht.1
    rw [hg]
    calc _ ≤ 3 * rexp (-t) := bd_right_pt hc hz ht0
      _ ≤ 3 * 1 := mul_le_mul_of_nonneg_left (Real.exp_le_one_iff.2 (by linarith)) (by norm_num)
      _ = 3 := mul_one 3
  have := bd_split hTi hint 3 hC
  calc _ ≤ 3 * T⁻¹ := this
    _ = 3 / T := by rw [div_eq_mul_inv]

/-! ## Bornes sur la droite `Re = 1/2` -/

lemma bd_left_norm (g : ℝ → ℂ) {z : ℂ} (hz : z.re = 2⁻¹) :
    ‖mellin g z‖ ≤ ∫ t in Ioi (0 : ℝ), ‖g t‖ / √t := by
  unfold mellin
  refine (norm_integral_le_integral_norm _).trans (le_of_eq ?_)
  refine setIntegral_congr_fun measurableSet_Ioi (fun t ht => ?_)
  have ht' : 0 < t := ht
  have hre : (z - 1).re = 2⁻¹ - 1 := by simp [hz]
  beta_reduce
  rw [norm_smul, Complex.norm_cpow_eq_rpow_re_of_pos ht', hre]
  have e : t ^ ((2⁻¹ : ℝ) - 1) = (√t)⁻¹ := by
    rw [show (2⁻¹ : ℝ) - 1 = -(1 / 2) by norm_num, Real.rpow_neg ht'.le, ← Real.sqrt_eq_rpow]
  rw [e, div_eq_inv_mul]

lemma bd_left_cut (g : ℝ → ℂ) {a : ℝ} (ha : 0 < a) {z : ℂ} (hz : z.re = 2⁻¹) :
    ‖mellin ((Ioi a).indicator g) z‖ ≤ ∫ t in Ioi a, ‖g t‖ / √t := by
  refine (bd_left_norm _ hz).trans (le_of_eq ?_)
  have hfun : ∀ t : ℝ, ‖(Ioi a).indicator g t‖ / √t = (Ioi a).indicator (fun t => ‖g t‖ / √t) t := by
    intro t
    by_cases h : t ∈ Ioi a
    · simp only [Set.indicator_of_mem h]
    · simp only [Set.indicator_of_notMem h, norm_zero, zero_div]
  calc ∫ t in Ioi (0 : ℝ), ‖(Ioi a).indicator g t‖ / √t
      = ∫ t in Ioi (0 : ℝ), (Ioi a).indicator (fun t => ‖g t‖ / √t) t :=
        setIntegral_congr_fun measurableSet_Ioi (fun t _ => hfun t)
    _ = ∫ t in Ioi a, ‖g t‖ / √t := by
        rw [setIntegral_indicator measurableSet_Ioi, Set.inter_eq_right.2 (Ioi_subset_Ioi ha.le)]

lemma bd_tail_nonneg (c : ℕ → ℂ) (r : ℝ) : 0 ≤ thetaTailIntegral j c r :=
  integral_nonneg fun t => div_nonneg (norm_nonneg _) (Real.sqrt_nonneg _)

/-! ## Le lemme principal, avec une suite `c₂` abstraite -/

lemma bd_main (j : Fin 2) {G : ℝ} (hG0 : 0 ≤ G)
    (hG : ∀ z : ℂ, re z ∈ Icc (2⁻¹ : ℝ) 2 → ‖gaussianMellin j z‖ ≤ G)
    (hGd : DifferentiableOn ℂ (gaussianMellin j) {z : ℂ | 0 < z.re})
    {η T : ℝ} {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q} {s : ℂ} {c₂ : ℕ → ℂ}
    (hη : 0 < η) (hprim : χ.IsPrimitive) (h1 : χ ≠ 1) (hpar : χ (-1) = (-1) ^ j.1)
    (hT : 0 < T) (hq : (q : ℝ) ≤ T ^ 2)
    (hc₂ : ∀ n, ‖c₂ n‖ ≤ 1)
    (hinv : ∀ z : ℂ, 1 < z.re → LSeries (χ ·) z * LSeries c₂ z = 1)
    (hJ : thetaTailIntegral j (χ ·) T⁻¹ + thetaTailIntegral j c₂ T⁻¹ ≤ T ^ (2 * η))
    (hL : χ.LFunction s = 0) (hs1 : 1 / 2 + 9 * η ≤ s.re) (hs2 : s.re ≤ 1) :
    ‖gaussianMellin j s‖ ^ 2 ≤ (9 + G ^ 2) / T ^ (2 * η) := by
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast NeZero.pos q
  have hT1 : 1 ≤ T := by
    by_contra h
    push_neg at h
    nlinarith
  have hTi : 0 < T⁻¹ := inv_pos.2 hT
  have hc₁ : ∀ n : ℕ, ‖χ (n : ZMod q)‖ ≤ 1 := fun n => DirichletCharacter.norm_le_one χ _
  obtain ⟨P, hP⟩ : ∃ P : ℝ, P = T ^ (2 * η) := ⟨_, rfl⟩
  have hP1 : 1 ≤ P := by rw [hP]; exact Real.one_le_rpow hT1 (by linarith)
  have hPpos : 0 < P := by linarith
  have hP2 : 1 ≤ P ^ 2 := by nlinarith
  rw [← hP] at hJ ⊢
  -- la fonction tronquée f
  obtain ⟨f, hf⟩ : ∃ f : ℝ → ℂ, f = (Ioi T⁻¹).indicator (gaussianTheta j c₂) := ⟨_, rfl⟩
  have hfb : ∀ {t : ℝ}, 0 < t → ‖f t‖ ≤ (3 * T) * rexp (-t) := by
    intro t ht
    rw [hf]
    by_cases h : t ∈ Ioi T⁻¹
    · rw [Set.indicator_of_mem h]
      have h1' := (own_summable_and_norm_gaussianTheta_le (j := j) hc₂ ht).2
      have hTt : 1 ≤ T * t := by
        have : T⁻¹ < t := h
        calc (1 : ℝ) = T * T⁻¹ := (mul_inv_cancel₀ hT.ne').symm
          _ ≤ T * t := mul_le_mul_of_nonneg_left this.le hT.le
      calc ‖gaussianTheta j c₂ t‖ ≤ 3 * rexp (-t) / t := h1'
        _ ≤ (3 * T) * rexp (-t) := by
          rw [div_le_iff₀ ht]
          nlinarith [mul_nonneg (Real.exp_pos (-t)).le (sub_nonneg.2 hTt)]
    · rw [Set.indicator_of_notMem h, norm_zero]
      exact mul_nonneg (by positivity) (Real.exp_pos _).le
  have hfm : AEStronglyMeasurable f volume := by
    rw [hf]
    exact ((bd_meas (j := j) c₂).indicator measurableSet_Ioi).aestronglyMeasurable
  obtain ⟨hMd, GM, hGM⟩ := own_mellin_differentiableOn_and_bounded (D := 3 * T) (f := f) hfb hfm
  -- la série thêta du caractère
  have hb1 : ∀ {t : ℝ}, 0 < t →
      ‖gaussianTheta j (χ ·) t‖ ≤ (3 * (q : ℝ) * rexp 1) * rexp (-t) := by
    intro t ht
    exact own_norm_gaussianTheta_char_le (j := j) (χ := χ) h1 hpar ht
  obtain ⟨hΛd, GΛ, hGΛ⟩ := own_mellin_differentiableOn_and_bounded (D := 3 * (q : ℝ) * rexp 1)
    (f := gaussianTheta j (χ ·)) hb1 (bd_meas (j := j) _).aestronglyMeasurable
  -- F
  obtain ⟨F, hF⟩ : ∃ F : ℂ → ℂ, ∀ z, F z = gaussianMellin j z * gaussianMellin j z
      - mellin (gaussianTheta j (χ ·)) z * mellin f z := ⟨_, fun _ => rfl⟩
  have hFfun : F = fun z => gaussianMellin j z * gaussianMellin j z
      - mellin (gaussianTheta j (χ ·)) z * mellin f z := funext hF
  have hFd : DifferentiableOn ℂ F {z : ℂ | 0 < z.re} := by
    rw [hFfun]
    exact (hGd.mul hGd).sub (hΛd.mul hMd)
  have hFle : ∀ z, ‖F z‖ ≤ ‖gaussianMellin j z‖ * ‖gaussianMellin j z‖
      + ‖mellin (gaussianTheta j (χ ·)) z‖ * ‖mellin f z‖ := by
    intro z
    rw [hF]
    refine (norm_sub_le _ _).trans (le_of_eq ?_)
    simp only [norm_mul]
  have hdc : DiffContOnCl ℂ F (Complex.HadamardThreeLines.verticalStrip 2⁻¹ 2) := by
    apply DifferentiableOn.diffContOnCl
    refine hFd.mono ?_
    have hcl : closure (Complex.HadamardThreeLines.verticalStrip 2⁻¹ 2) ⊆ {z : ℂ | 2⁻¹ ≤ z.re} := by
      refine closure_minimal (fun z hz => ?_) (isClosed_le continuous_const Complex.continuous_re)
      have h : (2⁻¹ : ℝ) < z.re ∧ z.re < 2 := hz
      exact h.1.le
    intro z hz
    have h : (2⁻¹ : ℝ) ≤ z.re := hcl hz
    show 0 < z.re
    have h2 : (2⁻¹ : ℝ) = 1 / 2 := by norm_num
    linarith
  have hBdd : BddAbove ((norm ∘ F) '' Complex.HadamardThreeLines.verticalClosedStrip 2⁻¹ 2) := by
    refine ⟨G * G + GΛ * GM, ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    have hz' : z.re ∈ Icc (2⁻¹ : ℝ) 2 := hz
    have a1 := hG z hz'
    have a2 := hGΛ z hz'
    have a3 := hGM z hz'
    have e1 := hFle z
    have b1 : ‖gaussianMellin j z‖ * ‖gaussianMellin j z‖ ≤ G * G :=
      mul_le_mul a1 a1 (norm_nonneg _) hG0
    have b2 : ‖mellin (gaussianTheta j (χ ·)) z‖ * ‖mellin f z‖ ≤ GΛ * GM :=
      mul_le_mul a2 a3 (norm_nonneg _) (le_trans (norm_nonneg _) a2)
    show ‖F z‖ ≤ _
    linarith
  -- bornes
  obtain ⟨a, ha_def⟩ : ∃ a : ℝ, a = (9 + G ^ 2) * P ^ 2 := ⟨_, rfl⟩
  have ha9 : 9 ≤ a := by
    rw [ha_def]
    nlinarith [mul_nonneg (sq_nonneg G) (sq_nonneg P)]
  have ha0 : 0 < a := by linarith
  have ha : ∀ z ∈ Complex.re ⁻¹' {(2⁻¹ : ℝ)}, ‖F z‖ ≤ a := by
    intro z hz
    have hzre : z.re = 2⁻¹ := hz
    have hz' : z.re ∈ Icc (2⁻¹ : ℝ) 2 := by
      rw [hzre]
      exact ⟨le_refl _, by norm_num⟩
    have e1 := hFle z
    have a1 : ‖gaussianMellin j z‖ * ‖gaussianMellin j z‖ ≤ G * G :=
      mul_le_mul (hG z hz') (hG z hz') (norm_nonneg _) hG0
    have hA := bd_tail_nonneg (j := j) (χ ·) T⁻¹
    have hB := bd_tail_nonneg (j := j) c₂ T⁻¹
    have a2 : ‖mellin (gaussianTheta j (χ ·)) z‖ ≤ 2 * thetaTailIntegral j (χ ·) T⁻¹ :=
      (bd_left_norm _ hzre).trans
        (own_thetaTailIntegral_zero_le_two_mul h1 hpar hprim hT hq)
    have a3 : ‖mellin f z‖ ≤ thetaTailIntegral j c₂ T⁻¹ := by
      rw [hf]
      exact bd_left_cut _ hTi hzre
    have a4 : ‖mellin (gaussianTheta j (χ ·)) z‖ * ‖mellin f z‖
        ≤ (2 * thetaTailIntegral j (χ ·) T⁻¹) * thetaTailIntegral j c₂ T⁻¹ :=
      mul_le_mul a2 a3 (norm_nonneg _) (by linarith)
    have hAB2 : (thetaTailIntegral j (χ ·) T⁻¹ + thetaTailIntegral j c₂ T⁻¹) ^ 2 ≤ P ^ 2 :=
      pow_le_pow_left₀ (add_nonneg hA hB) hJ 2
    have h2AB : (2 * thetaTailIntegral j (χ ·) T⁻¹) * thetaTailIntegral j c₂ T⁻¹ ≤ P ^ 2 := by
      nlinarith [sq_nonneg (thetaTailIntegral j (χ ·) T⁻¹), sq_nonneg (thetaTailIntegral j c₂ T⁻¹)]
    have hGG : G * G ≤ G ^ 2 * P ^ 2 := by
      nlinarith [mul_nonneg (sq_nonneg G) (sub_nonneg.2 hP2)]
    have hexp : a = 9 * P ^ 2 + G ^ 2 * P ^ 2 := by rw [ha_def]; ring
    nlinarith
  have hb : ∀ z ∈ Complex.re ⁻¹' {(2 : ℝ)}, ‖F z‖ ≤ a / T := by
    intro z hz
    have hzre : z.re = 2 := hz
    have hz1 : 1 < z.re := by rw [hzre]; norm_num
    have hΛ_eq : mellin (gaussianTheta j (χ ·)) z = gaussianMellin j z * χ.LFunction z :=
      own_mellin_gaussianTheta_char h1 hpar (by linarith)
    have hL_eq : χ.LFunction z = LSeries (χ ·) z := DirichletCharacter.LFunction_eq_LSeries χ hz1
    have h2eq : mellin (gaussianTheta j c₂) z = gaussianMellin j z * LSeries c₂ z :=
      own_mellin_gaussianTheta hc₂ hz1
    have hprod := hinv z hz1
    have key : mellin (gaussianTheta j (χ ·)) z * mellin (gaussianTheta j c₂) z
        = gaussianMellin j z * gaussianMellin j z := by
      rw [hΛ_eq, hL_eq, h2eq]
      linear_combination (gaussianMellin j z * gaussianMellin j z) * hprod
    have hFz : F z = mellin (gaussianTheta j (χ ·)) z
        * (mellin (gaussianTheta j c₂) z - mellin f z) := by
      rw [hF]
      linear_combination (-1 : ℂ) * key
    have t1 := bd_right_bound (j := j) hc₁ hzre
    have t2 : ‖mellin (gaussianTheta j c₂) z - mellin f z‖ ≤ 3 / T := by
      rw [hf]
      exact bd_tail hc₂ hzre hT
    rw [hFz, norm_mul]
    calc ‖mellin (gaussianTheta j (χ ·)) z‖ * ‖mellin (gaussianTheta j c₂) z - mellin f z‖
        ≤ 3 * (3 / T) := mul_le_mul t1 t2 (norm_nonneg _) (by norm_num)
      _ = 9 / T := by ring
      _ ≤ a / T := div_le_div_of_nonneg_right ha9 hT.le
  -- Hadamard
  have hs_mem : s.re ∈ Icc (2⁻¹ : ℝ) 2 := by
    have h2 : (2⁻¹ : ℝ) = 1 / 2 := by norm_num
    rw [h2]
    exact ⟨by linarith, by linarith⟩
  have hHad := Complex.HadamardThreeLines.norm_le_interp_of_mem_verticalClosedStrip'
    (f := F) (z := s) (a := a) (b := a / T) (l := 2⁻¹) (u := 2) (by norm_num) hs_mem hdc hBdd ha hb
  obtain ⟨θ, hθdef⟩ : ∃ θ : ℝ, θ = (s.re - 2⁻¹) / (2 - 2⁻¹) := ⟨_, rfl⟩
  have hHad' : ‖F s‖ ≤ a ^ (1 - θ) * (a / T) ^ θ := by
    rw [hθdef]
    exact hHad
  have hθ : 6 * η ≤ θ := by
    have e1 : (2 : ℝ) - 2⁻¹ = 3 / 2 := by norm_num
    have e2 : (2⁻¹ : ℝ) = 1 / 2 := by norm_num
    rw [hθdef, e1, e2, le_div_iff₀ (by norm_num)]
    linarith
  have hcalc : a ^ (1 - θ) * (a / T) ^ θ = a / T ^ θ := by
    rw [Real.div_rpow ha0.le hT.le, ← mul_div_assoc, ← Real.rpow_add ha0, sub_add_cancel,
      Real.rpow_one]
  have hP3 : T ^ (6 * η) = P ^ 3 := by
    rw [hP, ← Real.rpow_mul_natCast hT.le]
    congr 1
    push_cast
    ring
  have hPT : P ^ 3 ≤ T ^ θ := by
    rw [← hP3]
    exact Real.rpow_le_rpow_of_exponent_le hT1 hθ
  have hTθ : 0 < T ^ θ := Real.rpow_pos_of_pos hT θ
  -- F s = Γ(s)²
  have hΛs : mellin (gaussianTheta j (χ ·)) s = 0 := by
    rw [own_mellin_gaussianTheta_char h1 hpar (by linarith), hL, mul_zero]
  have hFs : ‖F s‖ = ‖gaussianMellin j s‖ ^ 2 := by
    rw [hF, hΛs, zero_mul, sub_zero, norm_mul, sq]
  have hX : ‖gaussianMellin j s‖ ^ 2 * T ^ θ ≤ a := by
    rw [← hFs, ← le_div_iff₀ hTθ, ← hcalc]
    exact hHad'
  have h5 : (‖gaussianMellin j s‖ ^ 2 * P) * P ^ 2 ≤ (9 + G ^ 2) * P ^ 2 := by
    calc (‖gaussianMellin j s‖ ^ 2 * P) * P ^ 2 = ‖gaussianMellin j s‖ ^ 2 * P ^ 3 := by ring
      _ ≤ ‖gaussianMellin j s‖ ^ 2 * T ^ θ :=
          mul_le_mul_of_nonneg_left hPT (sq_nonneg _)
      _ ≤ a := hX
      _ = (9 + G ^ 2) * P ^ 2 := ha_def
  have h6 := le_of_mul_le_mul_right h5 (pow_pos hPpos 2)
  rw [le_div_iff₀ hPpos]
  exact h6

/-! ## Énoncé -/

theorem own_three_lines_bound_of_LFunction_eq_zero (j : Fin 2) : ∃ C : ℝ,
  ∀ {η T : ℝ} {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q} {s : ℂ}, 0 < η → χ.IsPrimitive → χ ≠ 1 →
  χ (-1) = (-1) ^ j.1 → 0 < T → (q : ℝ) ≤ T ^ 2 →
  thetaTailIntegral j (χ ·) T⁻¹ + thetaTailIntegral j (fun n ↦ χ n * μ n) T⁻¹ ≤ T ^ (2 * η) →
  χ.LFunction s = 0 → 1 / 2 + 9 * η ≤ s.re → s.re ≤ 1 →
  ‖gaussianMellin j s‖ ^ 2 ≤ C / T ^ (2 * η) := by
  obtain ⟨hGd, G, hG⟩ := own_gaussianMellin_differentiableOn_and_bdd (j := j)
  have hG0 : 0 ≤ G := by
    refine le_trans (norm_nonneg _) (hG 1 ?_)
    rw [Complex.one_re]
    exact ⟨by norm_num, by norm_num⟩
  refine ⟨9 + G ^ 2, ?_⟩
  intro η T q _ χ s hη hprim h1 hpar hT hq hJ hL hs1 hs2
  have hc₂ : ∀ n : ℕ, ‖χ (n : ZMod q) * ((μ n : ℤ) : ℂ)‖ ≤ 1 := by
    intro n
    rw [norm_mul, Complex.norm_intCast]
    have h3 : |((μ n : ℤ) : ℝ)| ≤ 1 := by
      exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := n))
    calc ‖χ (n : ZMod q)‖ * |((μ n : ℤ) : ℝ)| ≤ 1 * 1 :=
          mul_le_mul (DirichletCharacter.norm_le_one χ _) h3 (abs_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  have hinv : ∀ z : ℂ, 1 < z.re →
      LSeries (χ ·) z * LSeries (fun n : ℕ => χ (n : ZMod q) * ((μ n : ℤ) : ℂ)) z = 1 :=
    fun z hz => DirichletCharacter.LSeries.mul_mu_eq_one χ hz
  exact bd_main j hG0 hG hGd (c₂ := fun n : ℕ => χ (n : ZMod q) * ((μ n : ℤ) : ℂ))
    hη hprim h1 hpar hT hq hc₂ hinv hJ hL hs1 hs2

end RHClosure

#print axioms RHClosure.own_three_lines_bound_of_LFunction_eq_zero
assert_avoids RHClosure.own_three_lines_bound_of_LFunction_eq_zero : three_lines_bound_of_LFunction_eq_zero two_mul_gaussianTheta poisson_summation_gaussianMonomial gaussianTheta_poisson_summation norm_gaussianTheta_functional_equation norm_gaussianTheta_char_le mellin_gaussianTheta_char thetaTailIntegral_zero_le_two_mul norm_gaussSum_of_isPrimitive polya_vinogradov norm_gaussianMonomial_le summable_and_norm_gaussianTheta_le mellin_differentiableOn_and_bounded gaussianMellin_eq gaussianMellin_differentiableOn_and_bdd exists_pos_le_norm_gaussianMellin mellin_gaussianTheta New.grh riemannHypothesis eventually_primeError_le_rpow
