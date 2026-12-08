import Bridge.StepAK
import Lib.General.LinearAlgebra.ExpSurjective

/-!
# E513 (BL2) : inegalite de Hadamard (matrices semi-definies positives) par nos preuves

`own_hadamard_det_inequality` a l'enonce de `hadamard_det_inequality` (Lib/General/LinearAlgebra/ExpSurjective.lean) du
paquet externe GRH. Recurrence ; complement de Schur de Mathlib (`Matrix.PosDef.fromBlocks₂₂`) ; cas diagonale nulle a
part. Les lemmes externes (dont `fischer_det_inequality`) ne sont pas appeles.
-/

open scoped Matrix ComplexOrder

namespace RHClosure

lemma own_norm_eq_re {x : ℂ} (hx : 0 ≤ x) : ‖x‖ = x.re := by
  have h := congrArg Complex.re (Complex.norm_of_nonneg' hx)
  first
    | (simp only [Complex.ofReal_re] at h; exact h)
    | simpa using h

lemma own_norm_sub_le (a t : ℂ) (ha : 0 ≤ a) (ht : 0 ≤ t) (hs : 0 ≤ a - t) : ‖a - t‖ ≤ ‖a‖ := by
  rw [own_norm_eq_re hs, own_norm_eq_re ha, Complex.sub_re]
  have := (Complex.nonneg_iff.1 ht).1
  linarith

open Matrix in
lemma own_zero_diag_det {n : Type*} [Fintype n] [DecidableEq n] {z : Matrix n n ℂ} (h : z.PosSemidef)
    (j : n) (hj : z j j = 0) : z.det = 0 := by
  have hstar : star (Pi.single j (1 : ℂ) : n → ℂ) = (Pi.single j 1 : n → ℂ) := by
    ext i
    by_cases hij : i = j
    · subst hij
      first
        | simp only [Pi.star_apply, Pi.single_eq_same, star_one]
        | simp
    · first
        | simp only [Pi.star_apply, Pi.single_eq_of_ne hij, star_zero]
        | simp [hij]
  have h1 : star (Pi.single j (1 : ℂ) : n → ℂ) ⬝ᵥ z *ᵥ (Pi.single j (1 : ℂ) : n → ℂ) = 0 := by
    rw [hstar, Matrix.mulVec_single_one, single_dotProduct, one_mul]
    exact hj
  have h2 := (h.dotProduct_mulVec_zero_iff).1 h1
  rw [Matrix.mulVec_single_one] at h2
  exact Matrix.det_eq_zero_of_column_eq_zero j (fun i => congrFun h2 i)

lemma own_psd_blocks {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    {w : Matrix (m ⊕ n) (m ⊕ n) ℂ} (hw : w.PosSemidef) :
    w = Matrix.fromBlocks w.toBlocks₁₁ w.toBlocks₁₂ w.toBlocks₁₂ᴴ w.toBlocks₂₂ := by
  ext i j
  rcases i with i | i <;> rcases j with j | j
  · rfl
  · rfl
  · show w (Sum.inr i) (Sum.inl j) = star (w (Sum.inl j) (Sum.inr i))
    rw [← hw.isHermitian.apply (Sum.inl j) (Sum.inr i), star_star]
  · rfl

lemma own_hadamard_step (k : ℕ) {w : Matrix (Fin k ⊕ Fin 1) (Fin k ⊕ Fin 1) ℂ} (hw : w.PosSemidef)
    (hd : w (Sum.inr 0) (Sum.inr 0) ≠ 0)
    (ih : ∀ S : Matrix (Fin k) (Fin k) ℂ, S.PosSemidef → ‖S.det‖ ≤ ∏ i, ‖S i i‖) :
    ‖w.det‖ ≤ ‖w (Sum.inr 0) (Sum.inr 0)‖ * ∏ i, ‖w (Sum.inl i) (Sum.inl i)‖ := by
  have hB := own_psd_blocks hw
  have hDpsd : w.toBlocks₂₂.PosSemidef := hw.submatrix Sum.inr
  have hDd : w.toBlocks₂₂.det = w (Sum.inr 0) (Sum.inr 0) := by
    rw [Matrix.det_unique]
    rfl
  have hDdet : w.toBlocks₂₂.det ≠ 0 := by
    rw [hDd]
    exact hd
  have hDpos : w.toBlocks₂₂.PosDef := (hDpsd.posDef_iff_det_ne_zero).2 hDdet
  haveI : Invertible w.toBlocks₂₂ :=
    Matrix.invertibleOfIsUnitDet _ (isUnit_iff_ne_zero.2 hDdet)
  have hS : (w.toBlocks₁₁ - w.toBlocks₁₂ * w.toBlocks₂₂⁻¹ * w.toBlocks₁₂ᴴ).PosSemidef := by
    refine (Matrix.PosDef.fromBlocks₂₂ w.toBlocks₁₁ w.toBlocks₁₂ hDpos).1 ?_
    rw [← hB]
    exact hw
  have hdet : w.det = w.toBlocks₂₂.det *
      (w.toBlocks₁₁ - w.toBlocks₁₂ * w.toBlocks₂₂⁻¹ * w.toBlocks₁₂ᴴ).det := by
    have key := Matrix.det_fromBlocks₂₂ w.toBlocks₁₁ w.toBlocks₁₂ w.toBlocks₁₂ᴴ w.toBlocks₂₂
    rw [Matrix.invOf_eq_nonsing_inv, ← hB] at key
    first
      | exact key
      | convert key using 2
  have hdiag : ∀ i, ‖(w.toBlocks₁₁ - w.toBlocks₁₂ * w.toBlocks₂₂⁻¹ * w.toBlocks₁₂ᴴ) i i‖ ≤
      ‖w (Sum.inl i) (Sum.inl i)‖ := by
    intro i
    have ht : (0 : ℂ) ≤ (w.toBlocks₁₂ * w.toBlocks₂₂⁻¹ * w.toBlocks₁₂ᴴ) i i :=
      (hDpos.inv.posSemidef.mul_mul_conjTranspose_same w.toBlocks₁₂).diag_nonneg
    have ha : (0 : ℂ) ≤ w (Sum.inl i) (Sum.inl i) := hw.diag_nonneg
    have hs : (0 : ℂ) ≤ (w.toBlocks₁₁ - w.toBlocks₁₂ * w.toBlocks₂₂⁻¹ * w.toBlocks₁₂ᴴ) i i :=
      hS.diag_nonneg
    rw [Matrix.sub_apply] at hs ⊢
    exact own_norm_sub_le (w (Sum.inl i) (Sum.inl i)) _ ha ht hs
  rw [hdet, norm_mul, hDd]
  exact mul_le_mul_of_nonneg_left
    (le_trans (ih _ hS) (Finset.prod_le_prod₀ (fun i _ => norm_nonneg _) (fun i _ => hdiag i)))
    (norm_nonneg _)

theorem own_hadamard_aux : ∀ (k : ℕ) (z : Matrix (Fin k) (Fin k) ℂ), z.PosSemidef →
    ‖z.det‖ ≤ ∏ i, ‖z i i‖ := by
  intro k
  induction k with
  | zero =>
    intro z _
    first
      | simp only [Matrix.det_isEmpty, Finset.univ_eq_empty, Finset.prod_empty, norm_one, le_refl]
      | simp
  | succ k ih =>
    intro z h
    by_cases h0 : z (Fin.last k) (Fin.last k) = 0
    · rw [own_zero_diag_det h _ h0, norm_zero]
      exact Finset.prod_nonneg (fun i _ => norm_nonneg _)
    · have hw : (z.submatrix (finSumFinEquiv : Fin k ⊕ Fin 1 ≃ Fin (k + 1))
          (finSumFinEquiv : Fin k ⊕ Fin 1 ≃ Fin (k + 1))).PosSemidef :=
        h.submatrix _
      have hstep := own_hadamard_step k hw (fun h' => h0 h') ih
      rw [Matrix.det_submatrix_equiv_self (finSumFinEquiv : Fin k ⊕ Fin 1 ≃ Fin (k + 1)) z] at hstep
      have hstep' : ‖z.det‖ ≤ ‖z (Fin.last k) (Fin.last k)‖ *
          ∏ i : Fin k, ‖z i.castSucc i.castSucc‖ := hstep
      refine le_of_le_of_eq hstep' ?_
      rw [Fin.prod_univ_castSucc]
      exact mul_comm _ _

/-- Énoncé de `hadamard_det_inequality`. -/
theorem own_hadamard_det_inequality {k} {z : Matrix (Fin k) (Fin k) ℂ} (h : z.PosSemidef) :
    ‖z.det‖ ≤ ∏ i, ‖z i i‖ :=
  own_hadamard_aux k z h

end RHClosure

#print axioms RHClosure.own_hadamard_det_inequality

assert_avoids RHClosure.own_hadamard_det_inequality : hadamard_det_inequality fischer_det_inequality

audit_external RHClosure.own_hadamard_det_inequality
