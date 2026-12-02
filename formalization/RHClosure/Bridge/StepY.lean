import Mathlib

/-!
# E494, notre part : l'assemblage à deux échelles, sur des réels

Pré-enregistrement : `RHV6Fresh/PREENREGISTREMENT_E494_METHODE_D_ALPOGE_AU_PREMIER_PARTAGE_20261202.md`.
Aucun objet du paquet externe : seulement des réels.
Y1 résout le reste exact, Y2 y met l'inégalité (⋆) et la fenêtre, Y3 majore le terme de budget,
Y4 ferme l'exposant, Y5 réunit Y2 et Y3.
-/

namespace RHClosure

/-- **Y1.** Le reste exact à deux échelles, résolu en `R₀`. -/
theorem two_scale_remainder_solve {a T S R₀ R₁ Q rem : ℝ} (ha : 0 < a) (hT : 0 < T)
    (h : rem = a * (T * (R₀ - R₁) + S * Q)) : R₀ = rem / (a * T) + (R₁ - S / T * Q) := by
  have ha' : a ≠ 0 := ha.ne'
  have hT' : T ≠ 0 := hT.ne'
  subst h
  first
    | (field_simp; ring)
    | field_simp

/-- **Y2.** Assemblage : (⋆) et la fenêtre donnent `R₀ ≤ B / (m a T) + δ`. -/
theorem two_scale_assembly {a T S R₀ R₁ Q rem m B δ : ℝ} (ha : 0 < a) (hT : 0 < T)
    (h : rem = a * (T * (R₀ - R₁) + S * Q)) (hm : 0 < m) (hB : m * rem ≤ B)
    (hδ : R₁ - S / T * Q ≤ δ) : R₀ ≤ B / (m * a * T) + δ := by
  have h1 := two_scale_remainder_solve ha hT h
  have hat : 0 < a * T := mul_pos ha hT
  have hmat : 0 < m * a * T := by positivity
  have h2 : rem / (a * T) ≤ B / (m * a * T) := by
    rw [div_le_div_iff₀ hat hmat]
    have h3 := mul_le_mul_of_nonneg_right hB hat.le
    nlinarith [h3]
  linarith

/-- **Y3.** Le terme de budget : `B / (m a T) ≤ φ L⁶ / r`. -/
theorem budget_term_le {φ S a L T r m : ℝ} (hφ : 0 ≤ φ) (hS : 0 < S) (ha : 0 < a) (hL : 0 < L)
    (hT : S / L ≤ T) (hr : 0 < r) (hrm : r ≤ m) :
    L ^ 2 * ((φ * S) * a * L ^ 3) / (m * a * T) ≤ φ * L ^ 6 / r := by
  have hS' : S ≤ T * L := (div_le_iff₀ hL).1 hT
  have hTpos : 0 < T := by
    have : 0 < S / L := div_pos hS hL
    linarith
  have hm : 0 < m := lt_of_lt_of_le hr hrm
  have hden : 0 < m * a * T := by positivity
  rw [div_le_div_iff₀ hden hr]
  have h1 : S * r ≤ T * L * m := mul_le_mul hS' hrm hr.le (by positivity)
  have hK : 0 ≤ φ * a * L ^ 5 := by positivity
  have h2 := mul_le_mul_of_nonneg_left h1 hK
  nlinarith [h2]

/-- **Y4.** Fermeture de l'exposant : `φ (x^ε)⁶ / √x + x^{-10⁶} ≤ x^{8ε + 1/2 - 1}` pour `x` grand. -/
theorem exponent_closing {φ ε : ℝ} (hφ : 0 ≤ φ) (hε : 0 < ε) :
    ∀ᶠ x : ℝ in Filter.atTop,
      φ * (x ^ ε) ^ 6 / Real.sqrt x + x ^ (-(1e6 : ℝ)) ≤ x ^ (8 * ε + 2⁻¹ - 1) := by
  have h6 : (1e6 : ℝ) = 1000000 := by norm_num
  have hc : 0 < 8 * ε + 2⁻¹ - 1 + (1e6 : ℝ) := by rw [h6]; linarith
  have e1 : ∀ᶠ x : ℝ in Filter.atTop, 2 * φ ≤ x ^ (2 * ε) :=
    (tendsto_rpow_atTop (by linarith : 0 < 2 * ε)).eventually_ge_atTop _
  have e2 : ∀ᶠ x : ℝ in Filter.atTop, 2 ≤ x ^ (8 * ε + 2⁻¹ - 1 + (1e6 : ℝ)) :=
    (tendsto_rpow_atTop hc).eventually_ge_atTop _
  filter_upwards [e1, e2, Filter.eventually_gt_atTop (0 : ℝ)] with x h1 h2 hx0
  have hA : (x ^ ε) ^ (6 : ℕ) = x ^ (6 * ε) := by
    first
      | (rw [← Real.rpow_natCast, ← Real.rpow_mul hx0.le]; congr 1; push_cast; ring)
      | (rw [← Real.rpow_natCast, ← Real.rpow_mul hx0.le]; congr 1; norm_num; ring)
      | (rw [mul_comm, Real.rpow_mul hx0.le]; norm_num)
  have hB : φ * (x ^ ε) ^ 6 / Real.sqrt x = φ * x ^ (6 * ε - 1 / 2) := by
    rw [hA, Real.sqrt_eq_rpow, mul_div_assoc, ← Real.rpow_sub hx0]
  have hC : x ^ (6 * ε - 1 / 2) * x ^ (2 * ε) = x ^ (8 * ε + 2⁻¹ - 1) := by
    rw [← Real.rpow_add hx0]
    congr 1
    ring
  have hD : x ^ (-(1e6 : ℝ)) * x ^ (8 * ε + 2⁻¹ - 1 + (1e6 : ℝ)) = x ^ (8 * ε + 2⁻¹ - 1) := by
    rw [← Real.rpow_add hx0]
    congr 1
    ring
  have hy : 0 < x ^ (6 * ε - 1 / 2) := Real.rpow_pos_of_pos hx0 _
  have hz : 0 < x ^ (-(1e6 : ℝ)) := Real.rpow_pos_of_pos hx0 _
  have U1 : x ^ (6 * ε - 1 / 2) * (2 * φ) ≤ x ^ (8 * ε + 2⁻¹ - 1) := by
    rw [← hC]
    exact mul_le_mul_of_nonneg_left h1 hy.le
  have U2 : x ^ (-(1e6 : ℝ)) * 2 ≤ x ^ (8 * ε + 2⁻¹ - 1) := by
    rw [← hD]
    exact mul_le_mul_of_nonneg_left h2 hz.le
  rw [hB]
  linarith

/-- **Y5.** Y2 et Y3 réunis : `R₀ ≤ φ L⁶ / r + δ`, avec `B = L² ((φ S) a L³)`. -/
theorem two_scale_ceiling {a T S R₀ R₁ Q rem m δ φ L r : ℝ} (ha : 0 < a) (hT : 0 < T) (hS : 0 < S)
    (hφ : 0 ≤ φ) (hL : 0 < L) (hm : 0 < m) (hr : 0 < r) (hrm : r ≤ m) (hTS : S / L ≤ T)
    (h : rem = a * (T * (R₀ - R₁) + S * Q)) (hB : m * rem ≤ L ^ 2 * ((φ * S) * a * L ^ 3))
    (hδ : R₁ - S / T * Q ≤ δ) : R₀ ≤ φ * L ^ 6 / r + δ := by
  have h1 := two_scale_assembly ha hT h hm hB hδ
  have h2 := budget_term_le hφ hS ha hL hTS hr hrm
  linarith

end RHClosure

#print axioms RHClosure.two_scale_remainder_solve
#print axioms RHClosure.two_scale_assembly
#print axioms RHClosure.budget_term_le
#print axioms RHClosure.exponent_closing
#print axioms RHClosure.two_scale_ceiling
