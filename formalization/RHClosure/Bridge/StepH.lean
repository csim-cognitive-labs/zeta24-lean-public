import Bridge.StepG
import RHV3Lean.Objects.ZetaQuantitativeGoodHeightsP4_4b
import RHV6Fresh.Terminal.FrequencyCap
import RHV6Fresh.Terminal.SpectralUniqueness
import RHV6Fresh.Zeta23Port.RvM.LocalCount

/-!
# E486, module H1 : sommabilité de `m(ρ)‖ρ‖^{−(1+s)}` sur les zéros non triviaux

Pour `s > 0`, la famille `ρ ↦ m(ρ)·‖ρ‖^{−(1+s)}` est sommable sur les indices de la formule explicite
(zéros non triviaux de ζ). Preuve : les zéros distincts de ξ vérifient `∑ ‖ρ‖^{−τ} < ∞` pour `τ > 1`
(bibliothèque de Hadamard portée, ξ d'ordre au plus 1, injection des zéros de ζ dans l'indice de
diviseur de ξ) ; la multiplicité est bornée par le comptage local de Riemann–von Mangoldt
(port Zeta23) : `m(ρ) ≤ A₀·log(‖ρ‖+4)`, donc `≪ ‖ρ‖^{s/2}`. Comparaison hors d'un ensemble fini.
Aucun appel à la preuve externe.
-/

open Complex

namespace RHClosure

/-- Choix d'un indice de diviseur de ξ de valeur `ρ`. -/
noncomputable def xiIdx (ρ : RHV6Fresh.ExplicitIndex) :
    Complex.Hadamard.divisorZeroIndex₀ Complex.riemannXi (Set.univ : Set ℂ) :=
  Classical.choose
    (RHV3Lean.P4_4b.exists_riemannXi_divisorZeroIndex₀_val_eq_of_isNontrivialZetaZero ρ.2)

theorem xiIdx_val (ρ : RHV6Fresh.ExplicitIndex) :
    Complex.Hadamard.divisorZeroIndex₀_val (xiIdx ρ) = (ρ : ℂ) :=
  Classical.choose_spec
    (RHV3Lean.P4_4b.exists_riemannXi_divisorZeroIndex₀_val_eq_of_isNontrivialZetaZero ρ.2)

theorem xiIdx_injective : Function.Injective xiIdx := by
  intro a b h
  apply Subtype.ext
  rw [← xiIdx_val a, ← xiIdx_val b, h]

/-- Zéros distincts : `∑ ‖ρ‖^{−τ} < ∞` pour `τ > 1`. -/
theorem summable_explicitIndex_rpow {τ : ℝ} (hτ : 1 < τ) :
    Summable fun ρ : RHV6Fresh.ExplicitIndex => ‖(ρ : ℂ)‖⁻¹ ^ τ := by
  have h1 : (1 : ℝ) < (1 + τ) / 2 := by linarith
  have h2 : (1 + τ) / 2 < τ := by linarith
  obtain ⟨C, hC, hgrowth⟩ :=
    Complex.Hadamard.EntireOfOrderAtMost.exists_log_growth
      (ρ := (1 : ℝ)) (τ := (1 + τ) / 2) (f := Complex.riemannXi)
      riemannXi_entireOfOrderAtMost_one h1 (by linarith)
  have hS := Complex.Hadamard.summable_norm_inv_rpow_divisorZeroIndex₀_of_growth
    (f := Complex.riemannXi) (ρ := (1 + τ) / 2) (τ := τ) (by linarith) h2
    Complex.differentiable_riemannXi Complex.riemannXi_nontrivial ⟨C, hC, hgrowth⟩
  have hS' := hS.comp_injective xiIdx_injective
  refine hS'.congr ?_
  intro ρ
  simp only [Function.comp]
  rw [xiIdx_val]

/-- Multiplicité bornée par le comptage local. -/
theorem exists_mult_le_log :
    ∃ A₀ : ℝ, 1 ≤ A₀ ∧ ∀ ρ : RHV6Fresh.ExplicitIndex,
      (RHV3Lean.zetaZeroMultiplicity (ρ : ℂ) : ℝ) ≤ A₀ * Real.log (‖(ρ : ℂ)‖ + 4) := by
  obtain ⟨A₀, hA₀, hA⟩ := Zeta23.RvM.zeta_local_zero_count
  refine ⟨A₀, hA₀, ?_⟩
  intro ρ
  have hstrip := RHV3Lean.isNontrivialZetaZero_re_mem_Ioo ρ.2
  have hmem : (ρ : ℂ) ∈ Zeta23.zerosIn (ρ.1.im - 1) (ρ.1.im - 1 + 1) := by
    refine ⟨⟨?_, hstrip.1, hstrip.2⟩, by linarith, by linarith⟩
    exact ρ.2.1
  have hle : Zeta23.zeroMult (ρ : ℂ) ≤ Zeta23.Ncount (ρ.1.im - 1) (ρ.1.im - 1 + 1) :=
    RHV6Fresh.zeroMult_le_Ncount hmem
  have hle' : (RHV3Lean.zetaZeroMultiplicity (ρ : ℂ) : ℝ) ≤
      (Zeta23.Ncount (ρ.1.im - 1) (ρ.1.im - 1 + 1) : ℝ) := by
    have : RHV3Lean.zetaZeroMultiplicity (ρ : ℂ) ≤
        Zeta23.Ncount (ρ.1.im - 1) (ρ.1.im - 1 + 1) := hle
    exact_mod_cast this
  have hcount := hA (ρ.1.im - 1)
  have him : |ρ.1.im| ≤ ‖(ρ : ℂ)‖ := Complex.abs_im_le_norm _
  have habs : |ρ.1.im - 1| ≤ |ρ.1.im| + 1 := by
    calc |ρ.1.im - 1| ≤ |ρ.1.im| + |(1 : ℝ)| := abs_sub _ _
      _ = |ρ.1.im| + 1 := by rw [abs_one]
  have hpos : 0 < |ρ.1.im - 1| + 3 := by positivity
  have hlog : Real.log (|ρ.1.im - 1| + 3) ≤ Real.log (‖(ρ : ℂ)‖ + 4) :=
    Real.log_le_log hpos (by linarith)
  have hA0 : 0 ≤ A₀ := by linarith
  calc (RHV3Lean.zetaZeroMultiplicity (ρ : ℂ) : ℝ)
      ≤ (Zeta23.Ncount (ρ.1.im - 1) (ρ.1.im - 1 + 1) : ℝ) := hle'
    _ ≤ A₀ * Real.log (|ρ.1.im - 1| + 3) := hcount
    _ ≤ A₀ * Real.log (‖(ρ : ℂ)‖ + 4) := mul_le_mul_of_nonneg_left hlog hA0

/-- `log (y+4) ≤ K y^a` pour `y ≥ 1`. -/
theorem log_add_four_le {a : ℝ} (ha : 0 < a) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ y : ℝ, 1 ≤ y → Real.log (y + 4) ≤ K * y ^ a := by
  have h5 : 0 ≤ Real.log 5 := Real.log_nonneg (by norm_num)
  refine ⟨Real.log 5 + 1 / a, by positivity, ?_⟩
  intro y hy
  have hy0 : 0 < y := by linarith
  have hy1 : 1 ≤ y ^ a := Real.one_le_rpow hy ha.le
  have hle1 : Real.log (y + 4) ≤ Real.log (5 * y) :=
    Real.log_le_log (by linarith) (by linarith)
  have hmul : Real.log (5 * y) = Real.log 5 + Real.log y :=
    Real.log_mul (by norm_num) hy0.ne'
  have hlogy : Real.log y ≤ y ^ a / a := Real.log_le_rpow_div hy0.le ha
  have hdiv : y ^ a / a = (1 / a) * y ^ a := by ring
  have hK : Real.log 5 ≤ Real.log 5 * y ^ a := by nlinarith
  calc Real.log (y + 4) ≤ Real.log (5 * y) := hle1
    _ = Real.log 5 + Real.log y := hmul
    _ ≤ Real.log 5 * y ^ a + (1 / a) * y ^ a := by linarith
    _ = (Real.log 5 + 1 / a) * y ^ a := by ring

/-- Identité de puissances réelles. -/
theorem rpow_inv_identity {y : ℝ} (hy : 0 < y) (s : ℝ) :
    y ^ (s / 2) * y⁻¹ ^ (1 + s) = y⁻¹ ^ (1 + s / 2) := by
  have hu : 0 < y⁻¹ := inv_pos.mpr hy
  have hsplit : y⁻¹ ^ (1 + s) = y⁻¹ ^ (s / 2) * y⁻¹ ^ (1 + s / 2) := by
    rw [← Real.rpow_add hu]
    congr 1
    ring
  have hinv : y⁻¹ ^ (s / 2) = (y ^ (s / 2))⁻¹ := Real.inv_rpow hy.le _
  have hne : y ^ (s / 2) ≠ 0 := (Real.rpow_pos_of_pos hy _).ne'
  rw [hsplit, hinv, ← mul_assoc, mul_inv_cancel₀ hne, one_mul]

/-- Borne ponctuelle. -/
theorem pointwise_bound {y s M B : ℝ} (hy : 0 < y)
    (hM : M ≤ B * y ^ (s / 2)) :
    M * y⁻¹ ^ (1 + s) ≤ B * y⁻¹ ^ (1 + s / 2) := by
  have hu : 0 < y⁻¹ ^ (1 + s) := Real.rpow_pos_of_pos (inv_pos.mpr hy) _
  calc M * y⁻¹ ^ (1 + s) ≤ (B * y ^ (s / 2)) * y⁻¹ ^ (1 + s) :=
        mul_le_mul_of_nonneg_right hM hu.le
    _ = B * (y ^ (s / 2) * y⁻¹ ^ (1 + s)) := by ring
    _ = B * y⁻¹ ^ (1 + s / 2) := by rw [rpow_inv_identity hy]

/-- **H1.** -/
theorem summable_explicitIndex_mult_rpow {s : ℝ} (hs : 0 < s) :
    Summable fun ρ : RHV6Fresh.ExplicitIndex =>
      (RHV3Lean.zetaZeroMultiplicity (ρ : ℂ) : ℝ) * ‖(ρ : ℂ)‖⁻¹ ^ (1 + s) := by
  obtain ⟨A₀, hA₀, hmult⟩ := exists_mult_le_log
  obtain ⟨K, hK, hlog⟩ := log_add_four_le (a := s / 2) (by linarith)
  have hg : Summable fun ρ : RHV6Fresh.ExplicitIndex =>
      (A₀ * K) * ‖(ρ : ℂ)‖⁻¹ ^ (1 + s / 2) :=
    (summable_explicitIndex_rpow (τ := 1 + s / 2) (by linarith)).mul_left _
  refine Summable.of_norm_bounded_eventually hg ?_
  rw [Filter.eventually_cofinite]
  refine (RHV6Fresh.explicitIndex_locallyFinite 1).subset ?_
  intro ρ hρ
  by_cases h : ‖(ρ : ℂ)‖ ≤ 1
  · exact h
  · exfalso
    apply hρ
    have hy1 : 1 ≤ ‖(ρ : ℂ)‖ := (not_le.mp h).le
    have hy : 0 < ‖(ρ : ℂ)‖ := by linarith
    have hnn : 0 ≤ (RHV3Lean.zetaZeroMultiplicity (ρ : ℂ) : ℝ) *
        ‖(ρ : ℂ)‖⁻¹ ^ (1 + s) :=
      mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg (inv_nonneg.mpr hy.le) _)
    rw [Real.norm_of_nonneg hnn]
    have hm := hmult ρ
    have hl := hlog ‖(ρ : ℂ)‖ hy1
    have hA0 : 0 ≤ A₀ := by linarith
    have hM : (RHV3Lean.zetaZeroMultiplicity (ρ : ℂ) : ℝ) ≤
        (A₀ * K) * ‖(ρ : ℂ)‖ ^ (s / 2) := by
      calc (RHV3Lean.zetaZeroMultiplicity (ρ : ℂ) : ℝ)
          ≤ A₀ * Real.log (‖(ρ : ℂ)‖ + 4) := hm
        _ ≤ A₀ * (K * ‖(ρ : ℂ)‖ ^ (s / 2)) := mul_le_mul_of_nonneg_left hl hA0
        _ = (A₀ * K) * ‖(ρ : ℂ)‖ ^ (s / 2) := by ring
    exact pointwise_bound hy hM

end RHClosure

assert_avoids RHClosure.summable_explicitIndex_mult_rpow : New.grh riemannHypothesis
#print axioms RHClosure.summable_explicitIndex_mult_rpow
