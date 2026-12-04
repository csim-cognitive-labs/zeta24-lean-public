import Mathlib

/-!
# E502 (AR) : une petite valeur dans toute fenêtre longue, à partir des moments

Pré-enregistrement : `RHV6Fresh/PREENREGISTREMENT_E502_LA_FENETRE_LOINTAINE_PAR_NOTRE_CHAINE_20261204.md`.
Méthode de Levent Alpöge avec Claude (`IsPolar.exists_window_sub_mul_le`, paquet externe GRH, Apache 2.0) ; aucun
fichier de leur paquet n'est importé. Analyse réelle sur Mathlib seul.
-/

open MeasureTheory Set Real

namespace RHClosure

/-- `x ^ k = exp (k log x)` pour `x > 0`. -/
lemma pow_eq_exp_AR {x : ℝ} (hx : 0 < x) (k : ℕ) : x ^ k = Real.exp ((k : ℝ) * Real.log x) := by
  rw [Real.exp_nat_mul, Real.exp_log hx]

/-- Transformée de Laplace d'une puissance : intégrabilité et valeur. -/
lemma integral_pow_mul_exp_neg_AR (a : ℝ) (ha : 0 < a) (k : ℕ) :
    Integrable (fun v : ℝ => v ^ k * Real.exp (-a * v)) (volume.restrict (Ioi (0 : ℝ))) ∧
    ∫ v in Ioi (0 : ℝ), v ^ k * Real.exp (-a * v) = (k.factorial : ℝ) / a ^ (k + 1) := by
  have hk : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have key := Real.integral_rpow_mul_exp_neg_mul_Ioi hk ha
  have hfun : ∀ v : ℝ, v ^ k * Real.exp (-a * v)
      = v ^ (((k : ℝ) + 1) - 1) * Real.exp (-(a * v)) := fun v => by
    rw [add_sub_cancel_right, Real.rpow_natCast, neg_mul]
  have hval : ∫ v in Ioi (0 : ℝ), v ^ (((k : ℝ) + 1) - 1) * Real.exp (-(a * v))
      = (k.factorial : ℝ) / a ^ (k + 1) := by
    rw [key, Real.Gamma_nat_eq_factorial]
    have h' : ((k : ℝ) + 1) = ((k + 1 : ℕ) : ℝ) := (Nat.cast_succ k).symm
    rw [h', Real.rpow_natCast, one_div, inv_pow]
    ring
  have hint : Integrable (fun v : ℝ => v ^ (((k : ℝ) + 1) - 1) * Real.exp (-(a * v)))
      (volume.restrict (Ioi (0 : ℝ))) :=
    .of_integral_ne_zero (by
      rw [key]
      exact (mul_pos (Real.rpow_pos_of_pos (one_div_pos.mpr ha) _) (Real.Gamma_pos_of_pos hk)).ne')
  simp only [hfun]
  exact ⟨hint, hval⟩

/-- `t + t X + 1 ≤ exp (2 t)`. -/
lemma xle_AR {t X : ℝ} (ht0 : 0 ≤ t) (hX : X ≤ Real.exp t) :
    t + t * X + 1 ≤ Real.exp (2 * t) := by
  have h1 := Real.add_one_le_exp t
  have he : Real.exp (2 * t) = Real.exp t * Real.exp t := by
    rw [← Real.exp_add]; congr 1; ring
  rw [he]
  nlinarith [mul_le_mul_of_nonneg_left hX ht0, mul_le_mul_of_nonneg_right h1 (Real.exp_pos t).le]

/-- Positivité de l'intégrande sous l'hypothèse de contradiction. -/
lemma pointwise_nonneg_AR {E E' : ℝ → ℝ} {R t X : ℝ} (hR : 3 < R) (hR4 : R < 4) (ht9 : 9 ≤ t)
    (hE : ∀ v : ℝ, 0 ≤ v → |E v| ≤ t * Real.exp v)
    (hE' : ∀ v : ℝ, 0 ≤ v → |E' v| ≤ t * Real.exp v)
    (hX0 : 0 ≤ X) (hX : X ≤ Real.exp t)
    (hcontra : ∀ u ∈ Icc t (t ^ 2), Real.exp (-t) < E u - X * E' u) {v : ℝ} (hv : 0 < v) :
    0 ≤ Real.exp (-R * v) * Real.exp (7 * t) + Real.exp (-1 * v) * Real.exp (2 * t - t ^ 2)
      + Real.exp (-3 * v) * (E v - X * E' v - Real.exp (-t)) := by
  have hp1 : 0 ≤ Real.exp (-R * v) * Real.exp (7 * t) := by positivity
  have hp2 : 0 ≤ Real.exp (-1 * v) * Real.exp (2 * t - t ^ 2) := by positivity
  by_cases hmem : v ∈ Icc t (t ^ 2)
  · have h := hcontra v hmem
    have h3 : 0 ≤ Real.exp (-3 * v) * (E v - X * E' v - Real.exp (-t)) :=
      mul_nonneg (Real.exp_pos _).le (by linarith)
    linarith
  · have ht0 : 0 ≤ t := by linarith
    have hXle := xle_AR ht0 hX
    have hv1 : 1 ≤ Real.exp v := Real.one_le_exp hv.le
    have ht1 : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have hEb := (abs_le.mp (hE v hv.le)).1
    have hE'b := (abs_le.mp (hE' v hv.le)).2
    have hXE : X * E' v ≤ X * (t * Real.exp v) := mul_le_mul_of_nonneg_left hE'b hX0
    have hmul : (t + t * X + 1) * Real.exp v ≤ Real.exp (2 * t) * Real.exp v :=
      mul_le_mul_of_nonneg_right hXle (Real.exp_pos v).le
    have hlow : -(Real.exp (2 * t) * Real.exp v) ≤ E v - X * E' v - Real.exp (-t) := by
      nlinarith
    have hsc : Real.exp (-3 * v) * (Real.exp (2 * t) * Real.exp v) = Real.exp (2 * t - 2 * v) := by
      rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    have h3 : -Real.exp (2 * t - 2 * v) ≤ Real.exp (-3 * v) * (E v - X * E' v - Real.exp (-t)) := by
      have := mul_le_mul_of_nonneg_left hlow (Real.exp_pos (-3 * v)).le
      rw [← hsc]
      nlinarith
    by_cases hvt : v < t
    · have h1 : Real.exp (2 * t - 2 * v) ≤ Real.exp (-R * v) * Real.exp (7 * t) := by
        rw [← Real.exp_add]
        apply Real.exp_le_exp.mpr
        nlinarith [mul_pos (sub_pos.2 hR4) hv]
      linarith
    · have hgt : t ^ 2 < v := by
        by_contra h
        exact hmem ⟨not_lt.mp hvt, not_lt.mp h⟩
      have h1 : Real.exp (2 * t - 2 * v) ≤ Real.exp (-1 * v) * Real.exp (2 * t - t ^ 2) := by
        rw [← Real.exp_add]
        apply Real.exp_le_exp.mpr
        linarith
      linarith

/-- **AR1.** -/
theorem window_of_moments {E E' : ℝ → ℝ} {R t : ℝ} (hR : 3 < R) (hR4 : R < 4) (ht9 : 9 ≤ t)
    (htR : 99 / (Real.log R - Real.log 3) ≤ t)
    (hE : ∀ v : ℝ, 0 ≤ v → |E v| ≤ t * Real.exp v)
    (hE' : ∀ v : ℝ, 0 ≤ v → |E' v| ≤ t * Real.exp v)
    (hint : ∀ k : ℕ, IntegrableOn (fun v : ℝ ↦ v ^ k * Real.exp (-3 * v) * E v) (Ioi 0))
    (hint' : ∀ k : ℕ, IntegrableOn (fun v : ℝ ↦ v ^ k * Real.exp (-3 * v) * E' v) (Ioi 0))
    (hmom : ∀ k : ℕ, |∫ v in Ioi (0 : ℝ), v ^ k * Real.exp (-3 * v) * E v| ≤ (k.factorial : ℝ) * t / R ^ k)
    (hmom' : ∀ k : ℕ, |∫ v in Ioi (0 : ℝ), v ^ k * Real.exp (-3 * v) * E' v| ≤ (k.factorial : ℝ) * t / R ^ k)
    {X : ℝ} (hX0 : 0 ≤ X) (hX : X ≤ Real.exp t) :
    ∃ u ∈ Icc t (t ^ 2), E u - X * E' u ≤ Real.exp (-t) := by
  by_contra hno
  have hcontra : ∀ u ∈ Icc t (t ^ 2), Real.exp (-t) < E u - X * E' u := by
    intro u hu
    by_contra h
    exact hno ⟨u, hu, not_lt.mp h⟩
  have ht0 : 0 < t := by linarith
  have hR0 : 0 < R := by linarith
  obtain ⟨k, hk⟩ : ∃ k : ℕ, k = ⌈t ^ 2 / 9⌉₊ := ⟨_, rfl⟩
  have hk1 : t ^ 2 / 9 ≤ (k : ℝ) := by rw [hk]; exact Nat.le_ceil _
  have hk2 : (k : ℝ) < t ^ 2 / 9 + 1 := by rw [hk]; exact Nat.ceil_lt_add_one (by positivity)
  have hlogR : Real.log 3 < Real.log R := Real.log_lt_log (by norm_num) hR
  have hδ : 0 < Real.log R - Real.log 3 := by linarith
  have htδ : 99 ≤ t * (Real.log R - Real.log 3) := (div_le_iff₀ hδ).mp htR
  have hkδ : 11 * t ≤ (k : ℝ) * (Real.log R - Real.log 3) := by
    have h1 := mul_le_mul_of_nonneg_right hk1 hδ.le
    have h2 := mul_le_mul_of_nonneg_left htδ ht0.le
    nlinarith
  have hlog3 : Real.log 3 ≤ 2 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3)
    linarith
  have hlog3p : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hA : 0 < R ^ k := pow_pos hR0 k
  have hB : 0 < (3 : ℝ) ^ k := pow_pos (by norm_num) k
  have hL : 0 < (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos k
  have hAB : Real.exp (11 * t) * (3 : ℝ) ^ k ≤ R ^ k := by
    rw [pow_eq_exp_AR hR0 k, pow_eq_exp_AR (by norm_num : (0 : ℝ) < 3) k, ← Real.exp_add,
      Real.exp_le_exp]
    nlinarith [hkδ]
  have hXle := xle_AR ht0.le hX
  have hQ := Real.exp_pos (-t)
  have hP := Real.exp_pos (7 * t)
  -- (i)
  have h10 : Real.exp (-t) * Real.exp (11 * t) = Real.exp (7 * t) * Real.exp (3 * t) := by
    rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
  have h3 : 3 ≤ Real.exp (3 * t) := by
    have := Real.add_one_le_exp (3 * t); linarith
  have hi : Real.exp (7 * t) / (R ^ k * R) ≤ Real.exp (-t) / ((3 : ℝ) ^ k * 9) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hlower : Real.exp (-t) * (Real.exp (11 * t) * (3 : ℝ) ^ k * R) ≤ Real.exp (-t) * (R ^ k * R) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hAB hR0.le) hQ.le
    have s2 : Real.exp (-t) * (Real.exp (11 * t) * (3 : ℝ) ^ k * 3)
        ≤ Real.exp (-t) * (Real.exp (11 * t) * (3 : ℝ) ^ k * R) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hR.le (by positivity)) hQ.le
    have s3 : Real.exp (-t) * (Real.exp (11 * t) * (3 : ℝ) ^ k * 3)
        = Real.exp (7 * t) * Real.exp (3 * t) * (3 : ℝ) ^ k * 3 := by
      linear_combination ((3 : ℝ) ^ k * 3) * h10
    have s4 : 0 ≤ (Real.exp (3 * t) - 3) * Real.exp (7 * t) * (3 : ℝ) ^ k :=
      mul_nonneg (mul_nonneg (sub_nonneg.2 h3) hP.le) hB.le
    first | linarith | nlinarith [s2, s3, s4, hlower]
  -- (ii)
  have hB9 : (3 : ℝ) ^ k * 9 = Real.exp (((k + 2 : ℕ) : ℝ) * Real.log 3) := by
    rw [← pow_eq_exp_AR (by norm_num : (0 : ℝ) < 3) (k + 2), pow_add]
    norm_num
  have hexpo : ((k + 2 : ℕ) : ℝ) * Real.log 3 ≤ t ^ 2 - 3 * t := by
    push_cast
    have h1 : ((k : ℝ) + 2) * Real.log 3 ≤ ((k : ℝ) + 2) * 2 :=
      mul_le_mul_of_nonneg_left hlog3 (by positivity)
    nlinarith [mul_nonneg ht0.le (sub_nonneg.2 ht9)]
  have hB9le : (3 : ℝ) ^ k * 9 ≤ Real.exp (t ^ 2 - 3 * t) := by
    rw [hB9]; exact Real.exp_le_exp.mpr hexpo
  have hc2 : Real.exp (2 * t - t ^ 2) * ((3 : ℝ) ^ k * 9) ≤ Real.exp (-t) := by
    calc Real.exp (2 * t - t ^ 2) * ((3 : ℝ) ^ k * 9)
        ≤ Real.exp (2 * t - t ^ 2) * Real.exp (t ^ 2 - 3 * t) :=
          mul_le_mul_of_nonneg_left hB9le (Real.exp_pos _).le
      _ = Real.exp (-t) := by rw [← Real.exp_add]; congr 1; ring
  have hii : Real.exp (2 * t - t ^ 2) ≤ Real.exp (-t) / ((3 : ℝ) ^ k * 9) :=
    (le_div_iff₀ (by positivity)).mpr hc2
  -- (iii)
  have hexp2 := Real.exp_pos (2 * t)
  have h8 : 9 < Real.exp (8 * t) := by
    have := Real.add_one_le_exp (8 * t); linarith
  have h11 : Real.exp (-t) * Real.exp (11 * t) = Real.exp (2 * t) * Real.exp (8 * t) := by
    rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
  have hM : t * (1 + X) ≤ Real.exp (2 * t) := by nlinarith [hXle]
  have hiii : t * (1 + X) / R ^ k < Real.exp (-t) / ((3 : ℝ) ^ k * 9) := by
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    have u1 : Real.exp (-t) * (Real.exp (11 * t) * (3 : ℝ) ^ k) ≤ Real.exp (-t) * R ^ k :=
      mul_le_mul_of_nonneg_left hAB hQ.le
    have u2 : t * (1 + X) * ((3 : ℝ) ^ k * 9) ≤ Real.exp (2 * t) * ((3 : ℝ) ^ k * 9) :=
      mul_le_mul_of_nonneg_right hM (by positivity)
    have u3 : 0 < (Real.exp (8 * t) - 9) * Real.exp (2 * t) * (3 : ℝ) ^ k :=
      mul_pos (mul_pos (sub_pos.2 h8) hexp2) hB
    have u4 : Real.exp (-t) * (Real.exp (11 * t) * (3 : ℝ) ^ k)
        = Real.exp (2 * t) * Real.exp (8 * t) * (3 : ℝ) ^ k := by
      linear_combination ((3 : ℝ) ^ k) * h11
    first | linarith | nlinarith [u1, u2, u3, u4]
  have hs : Real.exp (7 * t) / (R ^ k * R) + Real.exp (2 * t - t ^ 2) + t * (1 + X) / R ^ k
      < Real.exp (-t) / ((3 : ℝ) ^ k * 3) := by
    have hW : Real.exp (-t) / ((3 : ℝ) ^ k * 3) = 3 * (Real.exp (-t) / ((3 : ℝ) ^ k * 9)) := by
      first | ring | (field_simp; ring) | field_simp
    linarith
  -- intégrales
  obtain ⟨i1, hv1⟩ := integral_pow_mul_exp_neg_AR R hR0 k
  obtain ⟨i2, hv2⟩ := integral_pow_mul_exp_neg_AR 1 one_pos k
  obtain ⟨i3, hv3⟩ := integral_pow_mul_exp_neg_AR 3 (by norm_num) k
  rw [pow_succ] at hv1 hv3
  rw [one_pow, div_one] at hv2
  have i1c : Integrable (fun v : ℝ => Real.exp (7 * t) * (v ^ k * Real.exp (-R * v)))
      (volume.restrict (Ioi (0 : ℝ))) := i1.const_mul _
  have i2c : Integrable (fun v : ℝ => Real.exp (2 * t - t ^ 2) * (v ^ k * Real.exp (-1 * v)))
      (volume.restrict (Ioi (0 : ℝ))) := i2.const_mul _
  have i3c : Integrable (fun v : ℝ => Real.exp (-t) * (v ^ k * Real.exp (-3 * v)))
      (volume.restrict (Ioi (0 : ℝ))) := i3.const_mul _
  have iE : Integrable (fun v : ℝ => v ^ k * Real.exp (-3 * v) * E v)
      (volume.restrict (Ioi (0 : ℝ))) := hint k
  have iE'c : Integrable (fun v : ℝ => X * (v ^ k * Real.exp (-3 * v) * E' v))
      (volume.restrict (Ioi (0 : ℝ))) := (hint' k).const_mul X
  have h12 : Integrable (fun v : ℝ => Real.exp (7 * t) * (v ^ k * Real.exp (-R * v))
      + Real.exp (2 * t - t ^ 2) * (v ^ k * Real.exp (-1 * v)))
      (volume.restrict (Ioi (0 : ℝ))) := i1c.add i2c
  have hs1 : Integrable (fun v : ℝ => v ^ k * Real.exp (-3 * v) * E v
      - X * (v ^ k * Real.exp (-3 * v) * E' v)) (volume.restrict (Ioi (0 : ℝ))) := iE.sub iE'c
  have h3int : Integrable (fun v : ℝ => v ^ k * Real.exp (-3 * v) * E v
      - X * (v ^ k * Real.exp (-3 * v) * E' v) - Real.exp (-t) * (v ^ k * Real.exp (-3 * v)))
      (volume.restrict (Ioi (0 : ℝ))) := hs1.sub i3c
  have hInt : 0 ≤ ∫ v in Ioi (0 : ℝ), (Real.exp (7 * t) * (v ^ k * Real.exp (-R * v))
      + Real.exp (2 * t - t ^ 2) * (v ^ k * Real.exp (-1 * v))
      + (v ^ k * Real.exp (-3 * v) * E v - X * (v ^ k * Real.exp (-3 * v) * E' v)
        - Real.exp (-t) * (v ^ k * Real.exp (-3 * v)))) := by
    refine setIntegral_nonneg measurableSet_Ioi (fun v hv => ?_)
    have hv' : 0 < v := hv
    have hp := pointwise_nonneg_AR hR hR4 ht9 hE hE' hX0 hX hcontra hv'
    have := mul_nonneg (pow_nonneg hv'.le k) hp
    refine le_of_le_of_eq this ?_
    ring
  have hcalc : ∫ v in Ioi (0 : ℝ), (Real.exp (7 * t) * (v ^ k * Real.exp (-R * v))
      + Real.exp (2 * t - t ^ 2) * (v ^ k * Real.exp (-1 * v))
      + (v ^ k * Real.exp (-3 * v) * E v - X * (v ^ k * Real.exp (-3 * v) * E' v)
        - Real.exp (-t) * (v ^ k * Real.exp (-3 * v))))
      = Real.exp (7 * t) * (∫ v in Ioi (0 : ℝ), v ^ k * Real.exp (-R * v))
        + Real.exp (2 * t - t ^ 2) * (∫ v in Ioi (0 : ℝ), v ^ k * Real.exp (-1 * v))
        + ((∫ v in Ioi (0 : ℝ), v ^ k * Real.exp (-3 * v) * E v)
          - X * (∫ v in Ioi (0 : ℝ), v ^ k * Real.exp (-3 * v) * E' v)
          - Real.exp (-t) * (∫ v in Ioi (0 : ℝ), v ^ k * Real.exp (-3 * v))) := by
    rw [integral_add h12 h3int, integral_add i1c i2c, integral_sub hs1 i3c, integral_sub iE iE'c]
    simp only [integral_const_mul]
  rw [hcalc, hv1, hv2, hv3] at hInt
  have hIa := (abs_le.mp (hmom k)).2
  have hIb := (abs_le.mp (hmom' k)).1
  have hXI := mul_le_mul_of_nonneg_left hIb hX0
  have heq : Real.exp (7 * t) * ((k.factorial : ℝ) / (R ^ k * R)) + Real.exp (2 * t - t ^ 2) * (k.factorial : ℝ)
      + ((k.factorial : ℝ) * t / R ^ k + X * ((k.factorial : ℝ) * t / R ^ k)
        - Real.exp (-t) * ((k.factorial : ℝ) / ((3 : ℝ) ^ k * 3)))
      = (k.factorial : ℝ) * (Real.exp (7 * t) / (R ^ k * R) + Real.exp (2 * t - t ^ 2)
        + t * (1 + X) / R ^ k - Real.exp (-t) / ((3 : ℝ) ^ k * 3)) := by
    ring
  have hfin : 0 ≤ (k.factorial : ℝ) * (Real.exp (7 * t) / (R ^ k * R) + Real.exp (2 * t - t ^ 2)
        + t * (1 + X) / R ^ k - Real.exp (-t) / ((3 : ℝ) ^ k * 3)) := by
    first | linarith [hInt, hIa, hXI, heq] | nlinarith [hInt, hIa, hXI, heq]
  have hneg := mul_pos hL (sub_pos.2 hs)
  have hrw : (k.factorial : ℝ) * (Real.exp (-t) / ((3 : ℝ) ^ k * 3)
        - (Real.exp (7 * t) / (R ^ k * R) + Real.exp (2 * t - t ^ 2) + t * (1 + X) / R ^ k))
      = -((k.factorial : ℝ) * (Real.exp (7 * t) / (R ^ k * R) + Real.exp (2 * t - t ^ 2)
        + t * (1 + X) / R ^ k - Real.exp (-t) / ((3 : ℝ) ^ k * 3))) := by ring
  linarith

end RHClosure

#print axioms RHClosure.window_of_moments
