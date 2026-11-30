/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Complex.ExponentialBounds
import RHV2Fresh.Zeta.ZeroDomain

/-!
# RHV2 Fresh — real-segment nonvanishing

Mathlib-only proof of the orthogonal analytic fact required by the final
universalization: zeta has no zero on the real open interval (0,1).
This is copied into the Fresh namespace so the master path does not import any
historical project ontology.
-/

namespace RHV2Fresh

open Real HurwitzZeta MeasureTheory Set Complex

open Real HurwitzZeta

/-- `exp (-π) < 1/2`. -/
theorem exp_neg_pi_lt_half : Real.exp (-Real.pi) < 1 / 2 := by
  have hpi : (1 : ℝ) < Real.pi := by linarith [Real.pi_gt_three]
  have h1 : Real.exp (-Real.pi) < Real.exp (-1) := Real.exp_lt_exp.mpr (by linarith)
  have h2 : Real.exp (-1) = (Real.exp 1)⁻¹ := by rw [Real.exp_neg]
  have h3 : (2 : ℝ) < Real.exp 1 := Real.exp_one_gt_two
  have h4 : (Real.exp 1)⁻¹ < 1 / 2 := by
    rw [inv_eq_one_div]
    exact one_div_lt_one_div_of_lt (by norm_num) h3
  linarith [h1, h2 ▸ h4]

/-- Somme explicite du noyau pair en `a = 0`, écrite sans le cosinus trivial. -/
theorem hasSum_evenKernel_zero_sub_one {t : ℝ} (ht : 0 < t) :
    HasSum (fun n : ℕ ↦ 2 * Real.exp (-Real.pi * ((n : ℝ) + 1) ^ 2 * t))
      (evenKernel 0 t - 1) := by
  have h := HurwitzZeta.hasSum_nat_cosKernel₀ (0 : ℝ) ht
  have hek : evenKernel (0 : UnitAddCircle) t = cosKernel (0 : UnitAddCircle) t := by
    rw [evenKernel_eq_cosKernel_of_zero]
  rw [hek]
  have hzero : ((0 : ℝ) : UnitAddCircle) = (0 : UnitAddCircle) := by simp
  rw [hzero] at h
  refine h.congr_fun fun n ↦ ?_
  simp

/-- La partie non constante du noyau est positive. -/
theorem evenKernel_zero_sub_one_nonneg {t : ℝ} (ht : 0 < t) :
    0 ≤ evenKernel 0 t - 1 := by
  refine (hasSum_evenKernel_zero_sub_one ht).nonneg fun n ↦ ?_
  positivity

/-- **Décroissance explicite du noyau thêta.** -/
theorem evenKernel_zero_sub_one_le {t : ℝ} (ht : 1 ≤ t) :
    evenKernel 0 t - 1 ≤ 4 * Real.exp (-Real.pi * t) := by
  have htpos : (0 : ℝ) < t := lt_of_lt_of_le zero_lt_one ht
  have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
  set r : ℝ := Real.exp (-Real.pi * t) with hr
  have hrpos : 0 < r := Real.exp_pos _
  have hrhalf : r < 1 / 2 := by
    have : Real.exp (-Real.pi * t) ≤ Real.exp (-Real.pi) := by
      refine Real.exp_le_exp.mpr ?_
      nlinarith
    exact lt_of_le_of_lt this exp_neg_pi_lt_half
  have hrlt : r < 1 := by linarith
  -- somme géométrique majorante
  have hgeom : HasSum (fun n : ℕ ↦ 2 * r * r ^ n) (2 * r * (1 - r)⁻¹) :=
    (hasSum_geometric_of_lt_one hrpos.le hrlt).mul_left (2 * r)
  have hle : evenKernel 0 t - 1 ≤ 2 * r * (1 - r)⁻¹ := by
    refine hasSum_le (fun n ↦ ?_) (hasSum_evenKernel_zero_sub_one htpos) hgeom
    have hexp : 2 * r * r ^ n = 2 * Real.exp (-Real.pi * ((n : ℝ) + 1) * t) := by
      rw [hr, ← Real.exp_nat_mul, mul_assoc, ← Real.exp_add]
      ring_nf
    rw [hexp]
    have hmono : -Real.pi * ((n : ℝ) + 1) ^ 2 * t ≤ -Real.pi * ((n : ℝ) + 1) * t := by
      have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      have hsq : ((n : ℝ) + 1) ≤ ((n : ℝ) + 1) ^ 2 := by nlinarith
      have hkey : 0 ≤ (Real.pi * t) * (((n : ℝ) + 1) ^ 2 - ((n : ℝ) + 1)) :=
        mul_nonneg (mul_pos hpi htpos).le (by linarith)
      nlinarith [hkey]
    have := Real.exp_le_exp.mpr hmono
    linarith
  have hinv : (1 - r)⁻¹ < 2 := by
    have h1 : 0 < 1 - r := by linarith
    rw [inv_lt_comm₀ h1 (by norm_num)]
    linarith
  nlinarith [hrpos, hle, hinv]


/-! ## 2. Le noyau modifié de la paire fonctionnelle de zêta -/

open MeasureTheory Set Complex

/-- Au-dessus de `1`, le noyau modifié est la partie non constante du thêta. -/
theorem zetaFEPair_f_modif_of_one_lt {t : ℝ} (ht : 1 < t) :
    (hurwitzEvenFEPair 0).f_modif t = ((evenKernel 0 t - 1 : ℝ) : ℂ) := by
  unfold WeakFEPair.f_modif
  simp only [hurwitzEvenFEPair]
  rw [Pi.add_apply, Set.indicator_of_mem (mem_Ioi.mpr ht),
    Set.indicator_of_notMem (by simp; intro _; linarith)]
  simp

/-- En dessous de `1`, le noyau modifié est la partie non constante du thêta réfléchi. -/
theorem zetaFEPair_f_modif_of_lt_one {t : ℝ} (h0 : 0 < t) (h1 : t < 1) :
    (hurwitzEvenFEPair 0).f_modif t
      = ((t ^ (-(1 / 2) : ℝ) * (evenKernel 0 (1 / t) - 1) : ℝ) : ℂ) := by
  unfold WeakFEPair.f_modif
  simp only [hurwitzEvenFEPair]
  rw [Pi.add_apply, Set.indicator_of_notMem (by simp; linarith),
    Set.indicator_of_mem (mem_Ioo.mpr ⟨h0, h1⟩)]
  have hfe : evenKernel 0 t = t ^ (-(1 / 2) : ℝ) * evenKernel 0 (1 / t) := by
    rw [evenKernel_functional_equation 0 t, ← evenKernel_eq_cosKernel_of_zero,
      Real.rpow_neg h0.le]
    ring
  simp only [Function.comp_apply, one_mul, smul_eq_mul, mul_one, zero_add]
  rw [← Complex.ofReal_sub]
  norm_cast
  rw [hfe]
  ring

/-- Majoration du noyau modifié au-dessus de `1`. -/
theorem norm_zetaFEPair_f_modif_of_one_lt {t : ℝ} (ht : 1 < t) :
    ‖(hurwitzEvenFEPair 0).f_modif t‖ ≤ 4 * Real.exp (-Real.pi * t) := by
  rw [zetaFEPair_f_modif_of_one_lt ht, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (evenKernel_zero_sub_one_nonneg (by linarith))]
  exact evenKernel_zero_sub_one_le ht.le

/-- Majoration du noyau modifié en dessous de `1`. -/
theorem norm_zetaFEPair_f_modif_of_lt_one {t : ℝ} (h0 : 0 < t) (h1 : t < 1) :
    ‖(hurwitzEvenFEPair 0).f_modif t‖
      ≤ 4 * t ^ (-(1 / 2) : ℝ) * Real.exp (-Real.pi * (1 / t)) := by
  have hinv0 : (0 : ℝ) < 1 / t := by positivity
  have hinv1 : (1 : ℝ) ≤ 1 / t := by rw [le_div_iff₀ h0]; linarith
  have hnn : 0 ≤ evenKernel 0 (1 / t) - 1 := evenKernel_zero_sub_one_nonneg hinv0
  have hrp : (0 : ℝ) < t ^ (-(1 / 2) : ℝ) := Real.rpow_pos_of_pos h0 _
  rw [zetaFEPair_f_modif_of_lt_one h0 h1, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (by positivity)]
  have := evenKernel_zero_sub_one_le hinv1
  nlinarith [hrp, hnn, this]

/-! ## 3. Majoration de l'intégrande de Mellin -/

/-- `exp (-u) ≤ 4 / u ^ 2` pour `u > 0`, par `exp (u/2) ≥ 1 + u/2`. -/
theorem exp_neg_le_four_div_sq {u : ℝ} (hu : 0 < u) : Real.exp (-u) ≤ 4 / u ^ 2 := by
  have hpos : (0 : ℝ) < u ^ 2 := by positivity
  have h1 : u / 2 + 1 ≤ Real.exp (u / 2) := Real.add_one_le_exp _
  have hsq : (Real.exp (u / 2)) ^ 2 = Real.exp u := by
    rw [sq, ← Real.exp_add]; ring_nf
  have h2 : u ^ 2 / 4 ≤ Real.exp u := by
    rw [← hsq]
    nlinarith [Real.exp_pos (u / 2), h1]
  rw [Real.exp_neg, inv_eq_one_div, div_le_div_iff₀ (Real.exp_pos u) hpos]
  linarith

/-- Le noyau modifié s'annule exactement en `1`. -/
theorem zetaFEPair_f_modif_one : (hurwitzEvenFEPair 0).f_modif 1 = 0 := by
  unfold WeakFEPair.f_modif
  simp only [hurwitzEvenFEPair]
  rw [Pi.add_apply, Set.indicator_of_notMem (by simp),
    Set.indicator_of_notMem (by simp)]
  simp

/-- Norme de l'intégrande de Mellin. -/
theorem norm_mellin_integrand {t : ℝ} (h0 : 0 < t) (w : ℂ) :
    ‖(t : ℂ) ^ (w - 1) • (hurwitzEvenFEPair 0).f_modif t‖
      = t ^ (w.re - 1) * ‖(hurwitzEvenFEPair 0).f_modif t‖ := by
  rw [norm_smul, Complex.norm_cpow_eq_rpow_re_of_pos h0]
  simp

/-- **Majoration uniforme sur `(0,1]` : l'intégrande de Mellin y est bornée par `2`.** -/
theorem mellin_integrand_le_of_mem_Ioc {x t : ℝ} (hx0 : 0 < x) (hx1 : x < 1)
    (h0 : 0 < t) (h1 : t ≤ 1) :
    ‖(t : ℂ) ^ ((((x / 2 : ℝ) : ℂ)) - 1) • (hurwitzEvenFEPair 0).f_modif t‖ ≤ 2 := by
  have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
  rcases eq_or_lt_of_le h1 with rfl | hlt
  · rw [zetaFEPair_f_modif_one]
    simp
  · rw [norm_mellin_integrand h0]
    simp only [Complex.ofReal_re]
    have hrp : (0 : ℝ) < t ^ (x / 2 - 1) := Real.rpow_pos_of_pos h0 _
    -- majoration du noyau
    have hker := norm_zetaFEPair_f_modif_of_lt_one h0 hlt
    -- majoration de l'exponentielle réfléchie
    have hu : (0 : ℝ) < Real.pi / t := by positivity
    have hexp : Real.exp (-Real.pi * (1 / t)) ≤ 4 * t ^ 2 / Real.pi ^ 2 := by
      have h := exp_neg_le_four_div_sq hu
      have heq : -Real.pi * (1 / t) = -(Real.pi / t) := by ring
      rw [heq]
      refine le_trans h (le_of_eq ?_)
      field_simp
    have ht2 : t ^ (2 : ℝ) = t ^ 2 := by
      rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    have hrpow : t ^ (x / 2 - 1) * t ^ (-(1 / 2) : ℝ) * t ^ (2 : ℝ) = t ^ (x / 2 + 1 / 2) := by
      rw [← Real.rpow_add h0, ← Real.rpow_add h0]; ring_nf
    have hle1 : t ^ (x / 2 + 1 / 2) ≤ 1 := Real.rpow_le_one h0.le h1 (by linarith)
    have hrpneg : (0 : ℝ) < t ^ (-(1 / 2) : ℝ) := Real.rpow_pos_of_pos h0 _
    have hstep : t ^ (x / 2 - 1) * ‖(hurwitzEvenFEPair 0).f_modif t‖
        ≤ t ^ (x / 2 - 1) * (4 * t ^ (-(1 / 2) : ℝ) * (4 * t ^ 2 / Real.pi ^ 2)) := by
      refine mul_le_mul_of_nonneg_left (le_trans hker ?_) hrp.le
      have : (0 : ℝ) ≤ 4 * t ^ (-(1 / 2) : ℝ) := by positivity
      nlinarith [hexp, hrpneg]
    have hfinal : t ^ (x / 2 - 1) * (4 * t ^ (-(1 / 2) : ℝ) * (4 * t ^ 2 / Real.pi ^ 2))
        = (16 / Real.pi ^ 2) * (t ^ (x / 2 + 1 / 2)) := by
      rw [← hrpow, ← ht2]; field_simp; ring
    rw [hfinal] at hstep
    have hcoef : (16 : ℝ) / Real.pi ^ 2 ≤ 2 := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith [hpi]
    nlinarith [hstep, hle1, hcoef, Real.rpow_pos_of_pos h0 (x / 2 + 1 / 2)]

/-- **Majoration sur `(1,∞)` : l'intégrande de Mellin y est dominée par `4 exp (-t)`.** -/
theorem mellin_integrand_le_of_mem_Ioi {x t : ℝ} (hx0 : 0 < x) (hx1 : x < 1) (ht : 1 < t) :
    ‖(t : ℂ) ^ ((((x / 2 : ℝ) : ℂ)) - 1) • (hurwitzEvenFEPair 0).f_modif t‖
      ≤ 4 * Real.exp (-t) := by
  have h0 : (0 : ℝ) < t := lt_trans zero_lt_one ht
  have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
  rw [norm_mellin_integrand h0]
  simp only [Complex.ofReal_re]
  have hrp : t ^ (x / 2 - 1) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos ht.le (by linarith)
  have hrppos : (0 : ℝ) < t ^ (x / 2 - 1) := Real.rpow_pos_of_pos h0 _
  have hker := norm_zetaFEPair_f_modif_of_one_lt ht
  have hexp : Real.exp (-Real.pi * t) ≤ Real.exp (-t) := by
    refine Real.exp_le_exp.mpr ?_
    nlinarith
  have hnn : 0 ≤ ‖(hurwitzEvenFEPair 0).f_modif t‖ := norm_nonneg _
  nlinarith [hker, hexp, hrp, hrppos, hnn, Real.exp_pos (-t)]

/-! ## 4. La borne finie sur `completedRiemannZeta₀` -/

/-- **BORNE FINIE, DÉMONTRÉE.** Sur le segment réel ouvert `(0,1)`, la fonction entière
`completedRiemannZeta₀` reste de module strictement inférieur à `4`.

C'est exactement l'hypothèse consommée par
`noRealZetaZeroInOpenUnitSegment_of_completedZeta₀_norm_lt_four`. -/
theorem norm_completedRiemannZeta₀_lt_four {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    ‖completedRiemannZeta₀ (x : ℂ)‖ < 4 := by
  set w : ℂ := (((x / 2 : ℝ)) : ℂ) with hw
  set F : ℝ → ℂ := fun t ↦ (t : ℂ) ^ (w - 1) • (hurwitzEvenFEPair 0).f_modif t with hF
  have hint : IntegrableOn F (Set.Ioi (0 : ℝ)) :=
    ((hurwitzEvenFEPair 0).isStrongFEPair_toStrongFEPair.hasMellin w).1
  have hnorm : IntegrableOn (fun t ↦ ‖F t‖) (Set.Ioi (0 : ℝ)) := hint.norm
  have hsplit : Set.Ioc (0 : ℝ) 1 ∪ Set.Ioi (1 : ℝ) = Set.Ioi (0 : ℝ) :=
    Set.Ioc_union_Ioi_eq_Ioi zero_le_one
  have hdisj : Disjoint (Set.Ioc (0 : ℝ) 1) (Set.Ioi (1 : ℝ)) := by
    rw [Set.disjoint_left]
    intro a ha hb
    simp only [Set.mem_Ioc, Set.mem_Ioi] at ha hb
    linarith [ha.2]
  have hi1 : IntegrableOn (fun t ↦ ‖F t‖) (Set.Ioc (0 : ℝ) 1) :=
    hnorm.mono_set (by rw [← hsplit]; exact Set.subset_union_left)
  have hi2 : IntegrableOn (fun t ↦ ‖F t‖) (Set.Ioi (1 : ℝ)) :=
    hnorm.mono_set (by rw [← hsplit]; exact Set.subset_union_right)
  have heq : (∫ t in Set.Ioi (0 : ℝ), ‖F t‖)
      = (∫ t in Set.Ioc (0 : ℝ) 1, ‖F t‖) + ∫ t in Set.Ioi (1 : ℝ), ‖F t‖ := by
    rw [← hsplit, MeasureTheory.setIntegral_union hdisj measurableSet_Ioi hi1 hi2]
  -- morceau `(0,1]`
  have hconst : IntegrableOn (fun _ : ℝ ↦ (2 : ℝ)) (Set.Ioc (0 : ℝ) 1) :=
    integrableOn_const (by simp)
  have hb1 : (∫ t in Set.Ioc (0 : ℝ) 1, ‖F t‖) ≤ 2 := by
    have hmono : (∫ t in Set.Ioc (0 : ℝ) 1, ‖F t‖) ≤ ∫ _t in Set.Ioc (0 : ℝ) 1, (2 : ℝ) := by
      refine MeasureTheory.setIntegral_mono_on hi1 hconst measurableSet_Ioc fun t ht ↦ ?_
      exact mellin_integrand_le_of_mem_Ioc hx0 hx1 ht.1 ht.2
    have hval : (∫ _t in Set.Ioc (0 : ℝ) 1, (2 : ℝ)) = 2 := by
      rw [MeasureTheory.setIntegral_const]
      simp
    linarith [hmono, hval.le, hval.ge]
  -- morceau `(1,∞)`
  have hexpint : IntegrableOn (fun t : ℝ ↦ 4 * Real.exp (-t)) (Set.Ioi (1 : ℝ)) :=
    (integrableOn_exp_neg_Ioi 1).const_mul 4
  have hb2 : (∫ t in Set.Ioi (1 : ℝ), ‖F t‖) ≤ 4 * Real.exp (-1) := by
    have hmono : (∫ t in Set.Ioi (1 : ℝ), ‖F t‖)
        ≤ ∫ t in Set.Ioi (1 : ℝ), 4 * Real.exp (-t) := by
      refine MeasureTheory.setIntegral_mono_on hi2 hexpint measurableSet_Ioi fun t ht ↦ ?_
      exact mellin_integrand_le_of_mem_Ioi hx0 hx1 ht
    have hval : (∫ t in Set.Ioi (1 : ℝ), 4 * Real.exp (-t)) = 4 * Real.exp (-1) := by
      rw [MeasureTheory.integral_const_mul, integral_exp_neg_Ioi]
    linarith [hmono, hval.le, hval.ge]
  -- assemblage
  have hexp1 : Real.exp (-1) < 1 / 2 := by
    have h3 : (2 : ℝ) < Real.exp 1 := Real.exp_one_gt_two
    rw [Real.exp_neg, inv_eq_one_div]
    exact one_div_lt_one_div_of_lt (by norm_num) h3
  have hLambda : ‖(hurwitzEvenFEPair 0).Λ₀ w‖ ≤ ∫ t in Set.Ioi (0 : ℝ), ‖F t‖ := by
    show ‖mellin (hurwitzEvenFEPair 0).f_modif w‖ ≤ _
    exact MeasureTheory.norm_integral_le_integral_norm _
  have hbound : ‖(hurwitzEvenFEPair 0).Λ₀ w‖ < 4 := by
    rw [heq] at hLambda
    linarith [hb1, hb2, hexp1]
  have hzeta : completedRiemannZeta₀ (x : ℂ) = ((hurwitzEvenFEPair 0).Λ₀ w) / 2 := by
    show ((hurwitzEvenFEPair 0).Λ₀ (((x : ℂ)) / 2)) / 2 = _
    congr 2
    rw [hw]
    push_cast
    ring
  rw [hzeta, norm_div]
  simp only [Complex.norm_ofNat]
  linarith [hbound, norm_nonneg ((hurwitzEvenFEPair 0).Λ₀ w)]

/-- No genuine zeta zero can lie on the real open segment (0,1). -/
def PNoRealZetaZeroInOpenUnitSegment : Prop :=
  ∀ s : ℂ, riemannZeta s = 0 → 0 < s.re → s.re < 1 → s.im ≠ 0

theorem four_le_one_div_add_one_div_one_sub {x : ℝ} (h0 : 0 < x) (h1 : x < 1) :
    4 ≤ 1 / x + 1 / (1 - x) := by
  have h1x : 0 < 1 - x := by linarith
  rw [div_add_div _ _ (ne_of_gt h0) (ne_of_gt h1x), le_div_iff₀ (by positivity)]
  nlinarith [sq_nonneg (2 * x - 1)]

/-- **Réduction du lemme réel orthogonal à une borne finie.**

Si la fonction entière `completedRiemannZeta₀` reste de module `< 4` sur le segment réel
ouvert `(0,1)`, alors zêta ne s'annule en aucun point de ce segment.

Preuve : en un tel zéro, `Gammaℝ` ne s'annule pas (partie réelle positive), donc la fonction
complétée s'annule ; l'équation `Λ = Λ₀ - 1/s - 1/(1-s)` force alors
`Λ₀(x) = 1/x + 1/(1-x) ≥ 4`, en contradiction avec la borne. -/
theorem thm_noRealZetaZeroInOpenUnitSegment_of_completedZeta₀_norm_lt_four
    (hbound : ∀ x : ℝ, 0 < x → x < 1 → ‖completedRiemannZeta₀ (x : ℂ)‖ < 4) :
    PNoRealZetaZeroInOpenUnitSegment := by
  intro s hzero h0 h1 him
  have hsr : s = ((s.re : ℝ) : ℂ) := by
    apply Complex.ext <;> simp [him]
  set x : ℝ := s.re with hx
  have hx0 : 0 < x := h0
  have hx1 : x < 1 := h1
  have hsne : s ≠ 0 := by
    intro hc
    have hxz : x = 0 := by rw [hx, hc]; simp
    linarith
  have hGamma : Gammaℝ s ≠ 0 := Gammaℝ_ne_zero_of_re_pos h0
  have hdiv : completedRiemannZeta s / Gammaℝ s = 0 := by
    rw [← riemannZeta_def_of_ne_zero hsne]; exact hzero
  have hLambda : completedRiemannZeta s = 0 := by
    rcases div_eq_zero_iff.mp hdiv with h | h
    · exact h
    · exact absurd h hGamma
  have hkey : completedRiemannZeta₀ s = 1 / s + 1 / (1 - s) := by
    have h := completedRiemannZeta_eq s
    rw [hLambda] at h
    linear_combination -h
  have hRHS : (1 : ℂ) / s + 1 / (1 - s) = (((1 / x + 1 / (1 - x) : ℝ)) : ℂ) := by
    rw [hsr]; push_cast; ring
  rw [hRHS] at hkey
  have hnorm : ‖completedRiemannZeta₀ s‖ = |1 / x + 1 / (1 - x)| := by
    rw [hkey, Complex.norm_real, Real.norm_eq_abs]
  have hge : (4 : ℝ) ≤ |1 / x + 1 / (1 - x)| :=
    le_trans (four_le_one_div_add_one_div_one_sub hx0 hx1) (le_abs_self _)
  have hlt : ‖completedRiemannZeta₀ s‖ < 4 := by
    rw [hsr]; exact hbound x hx0 hx1
  rw [hnorm] at hlt
  linarith

/-- **THÉORÈME — zêta n'a aucun zéro réel dans le segment ouvert `(0,1)`.**

Le petit lemme classique orthogonal de `RH_STRATEGIE_MATHEMATIQUE.md` §18 n'est donc plus une
proposition libre : il est démontré ici, sans axiome, en composant la réduction ci-dessus avec
la borne finie `norm_completedRiemannZeta₀_lt_four`.

Ce fait est absent de Mathlib v4.31.0. Il est orthogonal au cœur sémantique de la
démonstration : il ne dit rien sur la position radiale des vrais zéros non triviaux. -/
theorem thm_noRealZetaZeroInOpenUnitSegment : PNoRealZetaZeroInOpenUnitSegment :=
  thm_noRealZetaZeroInOpenUnitSegment_of_completedZeta₀_norm_lt_four
    fun _ hx0 hx1 => norm_completedRiemannZeta₀_lt_four hx0 hx1

end RHV2Fresh
