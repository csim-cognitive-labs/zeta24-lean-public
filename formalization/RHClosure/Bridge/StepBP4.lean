import Bridge.StepAK
import Bridge.StepBK1
import Bridge.StepBJ1
import New.Endgame.LongForms

/-!
# E515 (BP4) : `Data.heightLe_volume_ratio_sq` par notre calcul des hauteurs

`own_heightLe_volume_ratio_sq` a l'énoncé de `Data.heightLe_volume_ratio_sq` (New/Endgame/LongForms.lean, paquet
externe GRH, Levent Alpöge avec Claude, Apache 2.0), sans l'appeler. Calcul des hauteurs : `own_HeightLe_mono/_prod/
_mul/_pow` (StepBK1) et `own_le_of_hasLogBound` (StepBJ1). Appelés (externes) : `Data.volume_iota_eq_prod_liftVolume`
(autre agent) et `Data.heightLe_liftVolume_ratio`. Non obtenu : `Data.heightLe_liftVolume_ratio`.
-/

set_option maxHeartbeats 400000
set_option maxSynthPendingDepth 3

section E515BP4

open Finset LinearMap Real Submodule LevelPlaces.LevelForm Data

namespace RHClosure

theorem own_heightLe_volume_ratio_sq {P} {D : Data P} {θ} (o : D.IsFitFamily θ) :
    HeightLe (2 * D.rowDim * (2 * (D.logB * D.budget) - D.mainHeight))
      fun ι ↦ D.𝔷 (1 : D.MFoldTwist) ^ 2 / D.𝔷 (θ ι) ^ 2 := by
  obtain ⟨c, const, vol⟩ := D.volume_iota_eq_prod_liftVolume
  have hm : (0 : ℝ) < D.m := by exact_mod_cast Nat.pos_of_neZero D.m
  have hk : (0 : ℝ) < D.k := by exact_mod_cast D.k_pos
  set C : ℝ := D.rowDim * (D.k * (D.logB * D.B₀ - D.dirCost)) with hC
  have hsum : ∑ _j ∈ Icc 1 D.m, C = D.rowDim * (D.logB * D.budget - D.mainHeight) := by
    rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, hC]
    simp only [Data.mainHeight, Data.B₀]
    field_simp
  have hl : ∀ j ∈ Icc 1 D.m, HeightLe C
      (fun ι : PrimePadicIso ↦ D.liftVolume 1 j / D.liftVolume (θ ι) j) :=
    fun j h => heightLe_liftVolume_ratio o ⟨j, mem_Icc.1 h⟩
  have hprod := own_HeightLe_prod (s := Icc 1 D.m) (c := fun _ => C)
    (y := fun j ι => D.liftVolume 1 j / D.liftVolume (θ ι) j) hl
  have lifts : HeightLe (D.rowDim * (D.logB * D.budget - D.mainHeight))
      (∏ j ∈ Icc 1 D.m, fun ι ↦ D.liftVolume 1 j / D.liftVolume (θ ι) j) :=
    own_HeightLe_mono hprod hsum.le fun _ => le_rfl
  have hcap : (D.m * D.m : ℕ) * (2 * D.t * D.x ^ 999 : ℝ) ≤ 2 * (D.logB * D.budget) := by
    exact own_le_of_hasLogBound D
  have consts : HeightLe (2 * (D.logB * D.budget)) fun ι ↦ (‖c (θ ι) / c 1‖ ^ 2 :)⁻¹ :=
    own_HeightLe_mono (const θ o) hcap fun _ => le_rfl
  have key : ∀ ι : PrimePadicIso, D.𝔷 (1 : D.MFoldTwist) ^ 2 / D.𝔷 (θ ι) ^ 2 =
      (((∏ j ∈ Icc 1 D.m, fun ι ↦ D.liftVolume 1 j / D.liftVolume (θ ι) j) ^ 2) *
        ((fun ι ↦ ((‖c (θ ι) / c 1‖ ^ 2 :)⁻¹ : ℂ)) ^ D.rowDim)) ι := by
    intro ι
    obtain ⟨n1, e1⟩ := vol 1
    obtain ⟨n2, e2⟩ := vol (θ ι)
    simp only [Pi.mul_apply, Pi.pow_apply, Finset.prod_apply]
    rw [e1] at n1
    rw [e2] at n2
    rw [e1, e2]
    have hP2 : ∏ j ∈ Icc 1 D.m, D.liftVolume (θ ι) j ≠ 0 := right_ne_zero_of_mul n2
    have hP1 : ∏ j ∈ Icc 1 D.m, D.liftVolume 1 j ≠ 0 := right_ne_zero_of_mul n1
    have hc2 : ((‖c (θ ι)‖ : ℝ) : ℂ) ≠ 0 := left_ne_zero_of_mul n2 |> fun h h0 => h (by rw [h0, zero_pow (by have := D.finrank_rows_ne_zero; omega)])
    have hc1 : ((‖c 1‖ : ℝ) : ℂ) ≠ 0 := left_ne_zero_of_mul n1 |> fun h h0 => h (by rw [h0, zero_pow (by have := D.finrank_rows_ne_zero; omega)])
    rw [Finset.prod_div_distrib]
    simp only [norm_div, Complex.ofReal_div, Complex.ofReal_pow]
    field_simp
    rw [div_pow, ← pow_mul, ← pow_mul, ← pow_mul]
    field_simp
    ring
  refine own_HeightLe_mono (own_HeightLe_mul (own_HeightLe_pow lifts 2) (own_HeightLe_pow consts D.rowDim))
    (le_of_eq ?_) fun ι => le_of_eq (by rw [key ι])
  push_cast; ring
end RHClosure

example {P} {D : Data P} {θ} (o : D.IsFitFamily θ) :
    (type_of% @RHClosure.own_heightLe_volume_ratio_sq) = (type_of% @Data.heightLe_volume_ratio_sq) := rfl

end E515BP4

assert_avoids RHClosure.own_heightLe_volume_ratio_sq : Data.heightLe_volume_ratio_sq
audit_external RHClosure.own_heightLe_volume_ratio_sq
#print axioms RHClosure.own_heightLe_volume_ratio_sq
