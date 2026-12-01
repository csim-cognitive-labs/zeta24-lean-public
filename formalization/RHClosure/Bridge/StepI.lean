import Bridge.StepH
import RHV6Fresh.Terminal.RemainderRepresentation
import RHV6Fresh.Terminal.RemainderExponent
import RHV6Fresh.Terminal.SpectralIdentity

/-!
# E486, module H2 : différence de la somme lissée pondérée, décroissance des zéros triviaux

Différence de la somme lissée pondérée `x·R(x)` entre `x` et `x+h`, terme à terme sur les zéros, sous
l'hypothèse explicite que tous les zéros non triviaux sont sur la ligne `Re = 1/2` (hypothèse de théorème,
jamais utilisée comme prémisse globale) : `‖(x+h)R(x+h) − xR(x)‖ ≤ K h^{1−s} (x+h)^{1/2+s}`.
Preuve : primitive `g_ρ(t) = t^{ρ+1}/(ρ+1)`, inégalité des accroissements finis (borne en `h (x+h)^{1/2}`),
borne triviale `2 (x+h)^{3/2}/‖ρ‖`, interpolation réelle, sommation avec `∑ m(ρ)‖ρ‖^{−(1+s)} < ∞` (module H1).
Décroissance du terme des zéros triviaux : `‖∑ n, trivialZeroResidueTerm x n‖ ≤ (∑ 1/(n+1)²)/x`.
Aucun appel à la preuve externe.
-/

namespace RHClosure

open RHV3Lean

/-! ## Primitive -/

/-- Primitive `t ↦ t^{ρ+1}/(ρ+1)` de `t^ρ`. -/
noncomputable def gAnti (ρ : ℂ) (t : ℝ) : ℂ := (t : ℂ) ^ (ρ + 1) / (ρ + 1)

/-- `t · terme(t) = −(m/ρ) · g_ρ(t)`. -/
theorem t_mul_term {t : ℝ} (ht : 0 < t) (ρ : RHV6Fresh.ExplicitIndex) :
    (t : ℂ) * nontrivialZeroResidueTerm t ρ =
      -(zetaZeroMultiplicity (ρ : ℂ) : ℂ) / (ρ : ℂ) * gAnti (ρ : ℂ) t := by
  have ht0 : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
  obtain ⟨h0, h1⟩ := RHV6Fresh.explicitIndex_ne_zero ρ
  unfold gAnti
  show (t : ℂ) * (-(zetaZeroMultiplicity (ρ : ℂ) : ℂ) *
      ((t : ℂ) ^ (ρ : ℂ) / ((ρ : ℂ) * ((ρ : ℂ) + 1)))) =
    -(zetaZeroMultiplicity (ρ : ℂ) : ℂ) / (ρ : ℂ) * ((t : ℂ) ^ ((ρ : ℂ) + 1) / ((ρ : ℂ) + 1))
  rw [Complex.cpow_add _ _ ht0, Complex.cpow_one]
  first
    | (field_simp; ring)
    | field_simp

/-! ## Borne (A) : accroissements finis -/

theorem gAnti_diff_le_lin {ρ : ℂ} (hre : ρ.re = 1 / 2) {x h : ℝ} (hx : 0 < x) (hh : 0 < h) :
    ‖gAnti ρ (x + h) - gAnti ρ x‖ ≤ h * (x + h) ^ (1 / 2 : ℝ) := by
  have hr : ρ ≠ -1 := by
    intro h'
    have := congrArg Complex.re h'
    simp only [Complex.neg_re, Complex.one_re] at this
    linarith
  have hderiv : ∀ t ∈ Set.Icc x (x + h),
      HasDerivWithinAt (fun y : ℝ => (y : ℂ) ^ (ρ + 1) / (ρ + 1)) ((fun y : ℝ => (y : ℂ) ^ ρ) t)
        (Set.Icc x (x + h)) t := by
    intro t ht
    have ht0 : t ≠ 0 := by linarith [ht.1]
    exact (hasDerivAt_ofReal_cpow_const' ht0 hr).hasDerivWithinAt
  have hbound : ∀ t ∈ Set.Icc x (x + h), ‖(fun y : ℝ => (y : ℂ) ^ ρ) t‖ ≤ (x + h) ^ (1 / 2 : ℝ) := by
    intro t ht
    have htpos : 0 < t := by linarith [ht.1]
    show ‖(t : ℂ) ^ ρ‖ ≤ _
    rw [Complex.norm_cpow_eq_rpow_re_of_pos htpos, hre]
    exact Real.rpow_le_rpow htpos.le ht.2 (by norm_num)
  have key := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun y : ℝ => (y : ℂ) ^ (ρ + 1) / (ρ + 1)) (f' := fun y : ℝ => (y : ℂ) ^ ρ)
    (s := Set.Icc x (x + h)) (x := x) (y := x + h) (C := (x + h) ^ (1 / 2 : ℝ))
    hderiv hbound (convex_Icc _ _) (Set.left_mem_Icc.mpr (by linarith))
    (Set.right_mem_Icc.mpr (by linarith))
  have hn : ‖(x + h) - x‖ = h := by
    rw [add_sub_cancel_left, Real.norm_of_nonneg hh.le]
  calc ‖gAnti ρ (x + h) - gAnti ρ x‖
      ≤ (x + h) ^ (1 / 2 : ℝ) * ‖(x + h) - x‖ := key
    _ = h * (x + h) ^ (1 / 2 : ℝ) := by rw [hn]; ring

/-! ## Borne (B) : borne triviale -/

theorem norm_le_norm_add_one {ρ : ℂ} (hre : 0 ≤ ρ.re) : ‖ρ‖ ≤ ‖ρ + 1‖ := by
  by_contra hlt
  push Not at hlt
  have e1 : ‖ρ‖ ^ 2 = ρ.re * ρ.re + ρ.im * ρ.im := by
    rw [Complex.sq_norm, Complex.normSq_apply]
  have e2 : ‖ρ + 1‖ ^ 2 = (ρ.re + 1) * (ρ.re + 1) + ρ.im * ρ.im := by
    rw [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.one_re,
      Complex.one_im]
    ring
  have hpos : 0 < ‖ρ‖ + ‖ρ + 1‖ := by linarith [norm_nonneg (ρ + 1), norm_nonneg ρ]
  nlinarith [mul_pos (sub_pos.mpr hlt) hpos]

theorem gAnti_norm_le {ρ : ℂ} (hre : ρ.re = 1 / 2) (hy : 0 < ‖ρ‖) {t : ℝ} (ht : 0 < t) :
    ‖gAnti ρ t‖ ≤ t ^ (3 / 2 : ℝ) / ‖ρ‖ := by
  have hre1 : (ρ + 1).re = 3 / 2 := by
    rw [Complex.add_re, Complex.one_re, hre]; norm_num
  have hle : ‖ρ‖ ≤ ‖ρ + 1‖ := norm_le_norm_add_one (by rw [hre]; norm_num)
  unfold gAnti
  rw [norm_div, Complex.norm_cpow_eq_rpow_re_of_pos ht, hre1]
  exact div_le_div_of_nonneg_left (Real.rpow_nonneg ht.le _) hy hle

theorem gAnti_diff_le_triv {ρ : ℂ} (hre : ρ.re = 1 / 2) (hy : 0 < ‖ρ‖) {x h : ℝ} (hx : 0 < x)
    (hh : 0 < h) :
    ‖gAnti ρ (x + h) - gAnti ρ x‖ ≤ 2 * (x + h) ^ (3 / 2 : ℝ) / ‖ρ‖ := by
  have h1 := gAnti_norm_le hre hy (show 0 < x + h by linarith)
  have h2 := gAnti_norm_le hre hy hx
  have h3 : x ^ (3 / 2 : ℝ) ≤ (x + h) ^ (3 / 2 : ℝ) :=
    Real.rpow_le_rpow hx.le (by linarith) (by norm_num)
  have h4 : x ^ (3 / 2 : ℝ) / ‖ρ‖ ≤ (x + h) ^ (3 / 2 : ℝ) / ‖ρ‖ :=
    div_le_div_of_nonneg_right h3 hy.le
  have h5 : 2 * (x + h) ^ (3 / 2 : ℝ) / ‖ρ‖ =
      (x + h) ^ (3 / 2 : ℝ) / ‖ρ‖ + (x + h) ^ (3 / 2 : ℝ) / ‖ρ‖ := by ring
  calc ‖gAnti ρ (x + h) - gAnti ρ x‖ ≤ ‖gAnti ρ (x + h)‖ + ‖gAnti ρ x‖ := norm_sub_le _ _
    _ ≤ (x + h) ^ (3 / 2 : ℝ) / ‖ρ‖ + x ^ (3 / 2 : ℝ) / ‖ρ‖ := add_le_add h1 h2
    _ ≤ 2 * (x + h) ^ (3 / 2 : ℝ) / ‖ρ‖ := by rw [h5]; linarith

/-! ## Borne (C) : interpolation réelle -/

theorem interp_rpow {T a b y s : ℝ} (hT : 0 ≤ T) (hy : 0 < y) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hs0 : 0 < s) (hs1 : s ≤ 1) (hTa : T ≤ a) (hTb : T ≤ b / y) :
    T ≤ a ^ (1 - s) * b ^ s * y⁻¹ ^ s := by
  have hsplit : T = T ^ (1 - s) * T ^ s := by
    have h := Real.rpow_add' hT (show (1 - s) + s ≠ 0 by rw [sub_add_cancel]; exact one_ne_zero)
    rw [sub_add_cancel, Real.rpow_one] at h
    exact h
  have h1 : T ^ (1 - s) ≤ a ^ (1 - s) := Real.rpow_le_rpow hT hTa (by linarith)
  have h2 : T ^ s ≤ b ^ s * y⁻¹ ^ s := by
    have h3 : T ^ s ≤ (b / y) ^ s := Real.rpow_le_rpow hT hTb hs0.le
    rw [div_eq_mul_inv, Real.mul_rpow hb (inv_nonneg.mpr hy.le)] at h3
    exact h3
  have h4 : 0 ≤ T ^ (1 - s) := Real.rpow_nonneg hT _
  have h5 : 0 ≤ b ^ s * y⁻¹ ^ s :=
    mul_nonneg (Real.rpow_nonneg hb _) (Real.rpow_nonneg (inv_nonneg.mpr hy.le) _)
  calc T = T ^ (1 - s) * T ^ s := hsplit
    _ ≤ a ^ (1 - s) * (b ^ s * y⁻¹ ^ s) :=
        mul_le_mul h1 h2 (Real.rpow_nonneg hT _) (Real.rpow_nonneg ha _)
    _ = a ^ (1 - s) * b ^ s * y⁻¹ ^ s := by ring

/-! ## Borne (D) : algèbre des exposants -/

theorem exponent_algebra {h u s : ℝ} (hh : 0 < h) (hu : 0 < u) (hs0 : 0 < s) (hs1 : s ≤ 1) :
    (h * u ^ (1 / 2 : ℝ)) ^ (1 - s) * (2 * u ^ (3 / 2 : ℝ)) ^ s ≤
      2 * h ^ (1 - s) * u ^ (1 / 2 + s) := by
  have e1 : (h * u ^ (1 / 2 : ℝ)) ^ (1 - s) = h ^ (1 - s) * u ^ ((1 / 2 : ℝ) * (1 - s)) := by
    rw [Real.mul_rpow hh.le (Real.rpow_nonneg hu.le _), ← Real.rpow_mul hu.le]
  have e2 : (2 * u ^ (3 / 2 : ℝ)) ^ s = (2 : ℝ) ^ s * u ^ ((3 / 2 : ℝ) * s) := by
    rw [Real.mul_rpow (by norm_num) (Real.rpow_nonneg hu.le _), ← Real.rpow_mul hu.le]
  have e3 : u ^ ((1 / 2 : ℝ) * (1 - s)) * u ^ ((3 / 2 : ℝ) * s) = u ^ (1 / 2 + s) := by
    rw [← Real.rpow_add hu]
    congr 1
    ring
  have h2s : (2 : ℝ) ^ s ≤ 2 := by
    have := Real.rpow_le_rpow_of_exponent_le (show (1 : ℝ) ≤ 2 by norm_num) hs1
    rwa [Real.rpow_one] at this
  have hP : 0 < h ^ (1 - s) := Real.rpow_pos_of_pos hh _
  have hQ : 0 < u ^ (1 / 2 + s) := Real.rpow_pos_of_pos hu _
  have e4 : h ^ (1 - s) * u ^ ((1 / 2 : ℝ) * (1 - s)) *
      ((2 : ℝ) ^ s * u ^ ((3 / 2 : ℝ) * s)) =
      (2 : ℝ) ^ s * h ^ (1 - s) *
        (u ^ ((1 / 2 : ℝ) * (1 - s)) * u ^ ((3 / 2 : ℝ) * s)) := by ring
  rw [e1, e2, e4, e3]
  have := mul_nonneg (sub_nonneg.mpr h2s) (mul_nonneg hP.le hQ.le)
  nlinarith [this]

/-! ## Borne ponctuelle -/

theorem gAnti_diff_interp {ρ : ℂ} (hre : ρ.re = 1 / 2) (hy : 0 < ‖ρ‖) {s : ℝ} (hs0 : 0 < s)
    (hs1 : s ≤ 1) {x h : ℝ} (hx : 0 < x) (hh : 0 < h) :
    ‖gAnti ρ (x + h) - gAnti ρ x‖ ≤
      2 * h ^ (1 - s) * (x + h) ^ (1 / 2 + s) * ‖ρ‖⁻¹ ^ s := by
  have hu : 0 < x + h := by linarith
  have hA := gAnti_diff_le_lin hre hx hh
  have hB := gAnti_diff_le_triv hre hy hx hh
  have hI := interp_rpow (norm_nonneg _) hy
    (mul_nonneg hh.le (Real.rpow_nonneg hu.le _))
    (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (Real.rpow_nonneg hu.le _)) hs0 hs1 hA hB
  have hD := exponent_algebra hh hu hs0 hs1
  exact hI.trans (mul_le_mul_of_nonneg_right hD
    (Real.rpow_nonneg (inv_nonneg.mpr hy.le) _))

/-- Borne terme à terme du poids-différence d'un zéro de la ligne. -/
theorem term_diff_bound (ρ : RHV6Fresh.ExplicitIndex) (hre : (ρ : ℂ).re = 1 / 2) {s : ℝ}
    (hs0 : 0 < s) (hs1 : s ≤ 1) {x h : ℝ} (hx : 1 < x) (hh : 0 < h) :
    ‖((x + h : ℝ) : ℂ) * nontrivialZeroResidueTerm (x + h) ρ -
        (x : ℂ) * nontrivialZeroResidueTerm x ρ‖ ≤
      2 * h ^ (1 - s) * (x + h) ^ (1 / 2 + s) *
        ((zetaZeroMultiplicity (ρ : ℂ) : ℝ) * ‖(ρ : ℂ)‖⁻¹ ^ (1 + s)) := by
  have hx0 : 0 < x := by linarith
  have hu : 0 < x + h := by linarith
  have hy : 0 < ‖(ρ : ℂ)‖ := norm_pos_iff.mpr (RHV6Fresh.explicitIndex_ne_zero ρ).1
  have hT := gAnti_diff_interp hre hy hs0 hs1 hx0 hh
  rw [t_mul_term hu, t_mul_term hx0, ← mul_sub, norm_mul]
  have hc : ‖-(zetaZeroMultiplicity (ρ : ℂ) : ℂ) / (ρ : ℂ)‖ =
      (zetaZeroMultiplicity (ρ : ℂ) : ℝ) / ‖(ρ : ℂ)‖ := by
    rw [norm_div, norm_neg, Complex.norm_natCast]
  rw [hc]
  have hm : (0 : ℝ) ≤ (zetaZeroMultiplicity (ρ : ℂ) : ℝ) := Nat.cast_nonneg _
  have hpow : ‖(ρ : ℂ)‖⁻¹ ^ (1 + s) = ‖(ρ : ℂ)‖⁻¹ * ‖(ρ : ℂ)‖⁻¹ ^ s := by
    rw [Real.rpow_add (inv_pos.mpr hy), Real.rpow_one]
  calc (zetaZeroMultiplicity (ρ : ℂ) : ℝ) / ‖(ρ : ℂ)‖ * ‖gAnti (ρ : ℂ) (x + h) - gAnti (ρ : ℂ) x‖
      ≤ (zetaZeroMultiplicity (ρ : ℂ) : ℝ) / ‖(ρ : ℂ)‖ *
          (2 * h ^ (1 - s) * (x + h) ^ (1 / 2 + s) * ‖(ρ : ℂ)‖⁻¹ ^ s) :=
        mul_le_mul_of_nonneg_left hT (div_nonneg hm hy.le)
    _ = 2 * h ^ (1 - s) * (x + h) ^ (1 / 2 + s) *
          ((zetaZeroMultiplicity (ρ : ℂ) : ℝ) * ‖(ρ : ℂ)‖⁻¹ ^ (1 + s)) := by
        rw [hpow]; ring

/-! ## I1 -/

/-- Le poids-différence se réécrit en série de différences. -/
theorem weighted_diff_eq_tsum {x h : ℝ} (hx : 1 < x) (hh : 0 < h) :
    ((x + h : ℝ) : ℂ) * RHV6Fresh.smoothedRemainder (x + h) -
        (x : ℂ) * RHV6Fresh.smoothedRemainder x =
      ∑' ρ : RHV6Fresh.ExplicitIndex,
        (((x + h : ℝ) : ℂ) * nontrivialZeroResidueTerm (x + h) ρ -
          (x : ℂ) * nontrivialZeroResidueTerm x ρ) := by
  have hx1 : 1 < x + h := by linarith
  have ha := (nontrivial_zero_residue_series_summable hx).mul_left (x : ℂ)
  have hb := (nontrivial_zero_residue_series_summable hx1).mul_left ((x + h : ℝ) : ℂ)
  rw [RHV6Fresh.smoothedRemainder_eq_tsum_residueTerm hx1,
    RHV6Fresh.smoothedRemainder_eq_tsum_residueTerm hx]
  have e1 : ((x + h : ℝ) : ℂ) * ∑' ρ : RHV6Fresh.ExplicitIndex, nontrivialZeroResidueTerm (x + h) ρ =
      ∑' ρ : RHV6Fresh.ExplicitIndex, ((x + h : ℝ) : ℂ) * nontrivialZeroResidueTerm (x + h) ρ :=
    tsum_mul_left.symm
  have e2 : (x : ℂ) * ∑' ρ : RHV6Fresh.ExplicitIndex, nontrivialZeroResidueTerm x ρ =
      ∑' ρ : RHV6Fresh.ExplicitIndex, (x : ℂ) * nontrivialZeroResidueTerm x ρ :=
    tsum_mul_left.symm
  rw [e1, e2]
  exact (hb.tsum_sub ha).symm

theorem weighted_smoothedRemainder_diff_le
    (hline : ∀ ρ : RHV6Fresh.ExplicitIndex, (ρ : ℂ).re = 1 / 2) {s : ℝ} (hs0 : 0 < s)
    (hs1 : s ≤ 1) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ x h : ℝ, 1 < x → 0 < h →
      ‖((x + h : ℝ) : ℂ) * RHV6Fresh.smoothedRemainder (x + h) -
          (x : ℂ) * RHV6Fresh.smoothedRemainder x‖
        ≤ K * h ^ (1 - s) * (x + h) ^ (1 / 2 + s) := by
  have hS := summable_explicitIndex_mult_rpow hs0
  have hS0 : 0 ≤ ∑' ρ : RHV6Fresh.ExplicitIndex,
      (zetaZeroMultiplicity (ρ : ℂ) : ℝ) * ‖(ρ : ℂ)‖⁻¹ ^ (1 + s) :=
    tsum_nonneg fun ρ => mul_nonneg (Nat.cast_nonneg _)
      (Real.rpow_nonneg (inv_nonneg.mpr (norm_nonneg _)) _)
  refine ⟨2 * ∑' ρ : RHV6Fresh.ExplicitIndex,
      (zetaZeroMultiplicity (ρ : ℂ) : ℝ) * ‖(ρ : ℂ)‖⁻¹ ^ (1 + s), by positivity, ?_⟩
  intro x h hx hh
  have hu : 0 < x + h := by linarith
  have hG : Summable fun ρ : RHV6Fresh.ExplicitIndex =>
      2 * h ^ (1 - s) * (x + h) ^ (1 / 2 + s) *
        ((zetaZeroMultiplicity (ρ : ℂ) : ℝ) * ‖(ρ : ℂ)‖⁻¹ ^ (1 + s)) := hS.mul_left _
  have hbd := fun ρ : RHV6Fresh.ExplicitIndex => term_diff_bound ρ (hline ρ) hs0 hs1 hx hh
  have hN : Summable fun ρ : RHV6Fresh.ExplicitIndex =>
      ‖((x + h : ℝ) : ℂ) * nontrivialZeroResidueTerm (x + h) ρ -
        (x : ℂ) * nontrivialZeroResidueTerm x ρ‖ :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hbd hG
  rw [weighted_diff_eq_tsum hx hh]
  calc ‖∑' ρ : RHV6Fresh.ExplicitIndex,
        (((x + h : ℝ) : ℂ) * nontrivialZeroResidueTerm (x + h) ρ -
          (x : ℂ) * nontrivialZeroResidueTerm x ρ)‖
      ≤ ∑' ρ : RHV6Fresh.ExplicitIndex,
        ‖((x + h : ℝ) : ℂ) * nontrivialZeroResidueTerm (x + h) ρ -
          (x : ℂ) * nontrivialZeroResidueTerm x ρ‖ := norm_tsum_le_tsum_norm hN
    _ ≤ ∑' ρ : RHV6Fresh.ExplicitIndex,
        2 * h ^ (1 - s) * (x + h) ^ (1 / 2 + s) *
          ((zetaZeroMultiplicity (ρ : ℂ) : ℝ) * ‖(ρ : ℂ)‖⁻¹ ^ (1 + s)) :=
        hN.tsum_le_tsum hbd hG
    _ = 2 * h ^ (1 - s) * (x + h) ^ (1 / 2 + s) *
          ∑' ρ : RHV6Fresh.ExplicitIndex,
            (zetaZeroMultiplicity (ρ : ℂ) : ℝ) * ‖(ρ : ℂ)‖⁻¹ ^ (1 + s) := tsum_mul_left
    _ = (2 * ∑' ρ : RHV6Fresh.ExplicitIndex,
          (zetaZeroMultiplicity (ρ : ℂ) : ℝ) * ‖(ρ : ℂ)‖⁻¹ ^ (1 + s)) * h ^ (1 - s) *
          (x + h) ^ (1 / 2 + s) := by ring

/-! ## I2 -/

theorem trivialZeroResidueTerm_norm_le_inv {x : ℝ} (hx : 1 < x) (n : ℕ) :
    ‖trivialZeroResidueTerm x n‖ ≤ (1 / ((n : ℝ) + 1) ^ 2) / x := by
  have hx0 : 0 < x := lt_trans one_pos hx
  rw [trivial_zero_residue_term_eq hx, norm_neg]
  have hden : trivialZetaZeroAt n * (trivialZetaZeroAt n + 1) =
      (((2 * ((n : ℝ) + 1)) * (2 * (n : ℝ) + 1) : ℝ) : ℂ) := by
    simp only [trivialZetaZeroAt]; push_cast; ring
  have hre : (trivialZetaZeroAt n).re = -(2 * ((n : ℝ) + 1)) := by
    simp [trivialZetaZeroAt]
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hpow : x ^ (-(2 * ((n : ℝ) + 1))) ≤ x⁻¹ := by
    have h1 : x ^ (-(2 * ((n : ℝ) + 1))) ≤ x ^ (-1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hx.le (by linarith)
    rwa [Real.rpow_neg_one] at h1
  have hd : ((n : ℝ) + 1) ^ 2 ≤ (2 * ((n : ℝ) + 1)) * (2 * (n : ℝ) + 1) := by nlinarith
  have hdpos : 0 < ((n : ℝ) + 1) ^ 2 := by positivity
  show ‖(x : ℂ) ^ trivialZetaZeroAt n / (trivialZetaZeroAt n * (trivialZetaZeroAt n + 1))‖ ≤ _
  rw [norm_div, hden, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity),
    Complex.norm_cpow_eq_rpow_re_of_pos hx0, hre]
  calc x ^ (-(2 * ((n : ℝ) + 1))) / ((2 * ((n : ℝ) + 1)) * (2 * (n : ℝ) + 1))
      ≤ x⁻¹ / ((2 * ((n : ℝ) + 1)) * (2 * (n : ℝ) + 1)) :=
        div_le_div_of_nonneg_right hpow (by positivity)
    _ = x⁻¹ * (1 / ((2 * ((n : ℝ) + 1)) * (2 * (n : ℝ) + 1))) := by ring
    _ ≤ x⁻¹ * (1 / ((n : ℝ) + 1) ^ 2) :=
        mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le hdpos hd) (inv_nonneg.mpr hx0.le)
    _ = (1 / ((n : ℝ) + 1) ^ 2) / x := by ring

theorem trivialZeroSum_norm_le_inv {x : ℝ} (hx : 1 < x) :
    ‖∑' n : ℕ, trivialZeroResidueTerm x n‖ ≤ (∑' n : ℕ, 1 / ((n : ℝ) + 1) ^ 2) / x := by
  have hsum : Summable fun n : ℕ => (1 / ((n : ℝ) + 1) ^ 2) / x :=
    RHV6Fresh.summable_one_div_succ_sq.div_const x
  have hs : Summable fun n : ℕ => ‖trivialZeroResidueTerm x n‖ :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (trivialZeroResidueTerm_norm_le_inv hx) hsum
  calc ‖∑' n : ℕ, trivialZeroResidueTerm x n‖
      ≤ ∑' n : ℕ, ‖trivialZeroResidueTerm x n‖ := norm_tsum_le_tsum_norm hs
    _ ≤ ∑' n : ℕ, (1 / ((n : ℝ) + 1) ^ 2) / x :=
        hs.tsum_le_tsum (trivialZeroResidueTerm_norm_le_inv hx) hsum
    _ = (∑' n : ℕ, 1 / ((n : ℝ) + 1) ^ 2) / x := tsum_div_const

end RHClosure

assert_avoids RHClosure.weighted_smoothedRemainder_diff_le : New.grh riemannHypothesis
assert_avoids RHClosure.trivialZeroSum_norm_le_inv : New.grh riemannHypothesis
#print axioms RHClosure.weighted_smoothedRemainder_diff_le
#print axioms RHClosure.trivialZeroSum_norm_le_inv
