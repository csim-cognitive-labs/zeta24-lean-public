import Bridge.StepBL2
import Bridge.StepBK2
import Bridge.StepBJ1
import New.Endgame.LongForms

open scoped Matrix ComplexOrder MatrixOrder

namespace RHClosure


lemma own_psd_eq_conjTranspose_mul_self {n : Type*} [Fintype n] [DecidableEq n] {D : Matrix n n ℂ}
    (hD : D.PosSemidef) : ∃ E : Matrix n n ℂ, D = Eᴴ * E := by
  obtain ⟨E, hE⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hD.nonneg
  exact ⟨E, hE⟩

lemma own_det_one_add_psd {n : Type*} [Fintype n] [DecidableEq n] {M : Matrix n n ℂ}
    (hM : M.PosSemidef) : 1 ≤ ‖(1 + M).det‖ := by
  have hev := hM.isHermitian.charpoly_eq
  have h1 := Matrix.eval_charpoly M (-1)
  rw [hev] at h1
  simp only [Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C] at h1
  have h2 : (Matrix.scalar n (-1 : ℂ) - M) = -(1 + M) := by
    ext i j
    by_cases h : i = j
    · subst h
      simp [Matrix.scalar_apply, Matrix.diagonal]
      ring
    · simp [Matrix.scalar_apply, Matrix.diagonal, h, Matrix.one_apply]
  rw [h2, Matrix.det_neg] at h1
  have h3 : ∏ i : n, ((-1 : ℂ) - (hM.isHermitian.eigenvalues i : ℂ)) =
      (-1) ^ Fintype.card n * ∏ i : n, (1 + (hM.isHermitian.eigenvalues i : ℂ)) := by
    calc ∏ i : n, ((-1 : ℂ) - (hM.isHermitian.eigenvalues i : ℂ))
        = ∏ i : n, ((-1 : ℂ) * (1 + (hM.isHermitian.eigenvalues i : ℂ))) :=
          Finset.prod_congr rfl fun i _ => by ring
      _ = _ := by rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]
  have h4 : (1 + M).det = ∏ i : n, (1 + (hM.isHermitian.eigenvalues i : ℂ)) := by
    have : ((-1 : ℂ) ^ Fintype.card n) ≠ 0 := pow_ne_zero _ (by norm_num)
    exact mul_left_cancel₀ this (h1.symm.trans h3)
  rw [h4]
  have h5 : ∏ i : n, (1 + (hM.isHermitian.eigenvalues i : ℂ)) =
      ((∏ i : n, (1 + hM.isHermitian.eigenvalues i) : ℝ) : ℂ) := by push_cast; rfl
  rw [h5, Complex.norm_real]
  have h6 : (1:ℝ) ≤ ∏ i : n, (1 + hM.isHermitian.eigenvalues i) := by
    calc (1:ℝ) = ∏ _i : n, (1:ℝ) := (Finset.prod_const_one).symm
      _ ≤ _ := Finset.prod_le_prod₀ (fun _ _ => zero_le_one)
          (fun i _ => by have := hM.eigenvalues_nonneg i; linarith)
  have h7 : 0 ≤ ∏ i : n, (1 + hM.isHermitian.eigenvalues i) := le_trans zero_le_one h6
  rw [Real.norm_of_nonneg h7]
  exact h6

/-- Monotonie du déterminant pour l'ordre de Loewner. -/
lemma own_norm_det_le_add {n : Type*} [Fintype n] [DecidableEq n] {X D : Matrix n n ℂ}
    (hX : X.PosSemidef) (hD : D.PosSemidef) : ‖X.det‖ ≤ ‖(X + D).det‖ := by
  by_cases h0 : X.det = 0
  · rw [h0, norm_zero]; exact norm_nonneg _
  have hXd : X.PosDef := hX.posDef_iff_det_ne_zero.2 h0
  obtain ⟨E, hE⟩ := own_psd_eq_conjTranspose_mul_self hD
  have : Invertible X := Matrix.invertibleOfIsUnitDet _ (isUnit_iff_ne_zero.2 h0)
  have hfac : (X + D).det = X.det * (1 + E * X⁻¹ * Eᴴ).det := by
    have e1 : X + D = X * (1 + (X⁻¹ * Eᴴ) * E) := by
      rw [hE, mul_add, mul_one, ← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv X
        (isUnit_iff_ne_zero.2 h0), Matrix.one_mul]
    rw [e1, Matrix.det_mul, Matrix.det_one_add_mul_comm (X⁻¹ * Eᴴ) E, Matrix.mul_assoc]
  have hM : (E * X⁻¹ * Eᴴ).PosSemidef := hXd.inv.posSemidef.mul_mul_conjTranspose_same E
  rw [hfac, norm_mul]
  have := own_det_one_add_psd hM
  calc ‖X.det‖ = ‖X.det‖ * 1 := (mul_one _).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left this (norm_nonneg _)


/-- Si `P` est de déterminant nul dans un bloc positif, `Aᴴ` a un noyau non trivial. -/
lemma own_kernel_of_det_zero {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    {P : Matrix m m ℂ} {A : Matrix m n ℂ} {Q : Matrix n n ℂ}
    (hz : (Matrix.fromBlocks P A Aᴴ Q).PosSemidef) (hP : P.det = 0) :
    ∃ v : m → ℂ, v ≠ 0 ∧ P *ᵥ v = 0 ∧ Aᴴ *ᵥ v = 0 := by
  obtain ⟨v, hv0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hP
  refine ⟨v, hv0, hv, ?_⟩
  have h1 : star (Sum.elim v (0 : n → ℂ)) ⬝ᵥ (Matrix.fromBlocks P A Aᴴ Q) *ᵥ (Sum.elim v 0) = 0 := by
    rw [Matrix.fromBlocks_mulVec]
    simp only [Sum.elim_comp_inl, Sum.elim_comp_inr, hv, Matrix.mulVec_zero, add_zero]
    simp [dotProduct, Fintype.sum_sum_type]
  have h2 := (hz.dotProduct_mulVec_zero_iff).1 h1
  rw [Matrix.fromBlocks_mulVec] at h2
  have h3 := congrFun h2 
  funext j
  have := h3 (Sum.inr j)
  simp only [Sum.elim_comp_inl, Sum.elim_comp_inr, hv, Matrix.mulVec_zero, add_zero, Pi.zero_apply, Sum.elim_inr] at this
  exact this

lemma own_blocks_psd_eq {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    {P : Matrix m m ℂ} {A : Matrix m n ℂ} {B : Matrix n m ℂ} {Q : Matrix n n ℂ}
    (hz : (Matrix.fromBlocks P A B Q).PosSemidef) : B = Aᴴ := by
  have h := own_psd_blocks hz
  have h2 := congrArg Matrix.toBlocks₂₁ h
  rw [Matrix.toBlocks_fromBlocks₂₁] at h2
  rw [h2]
  simp [Matrix.toBlocks_fromBlocks₁₂]

lemma own_fromBlocks_det_zero {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    {P : Matrix m m ℂ} {A : Matrix m n ℂ} {Q : Matrix n n ℂ}
    (hz : (Matrix.fromBlocks P A Aᴴ Q).PosSemidef) (hP : P.det = 0) :
    (Matrix.fromBlocks P A Aᴴ Q).det = 0 := by
  obtain ⟨v, hv0, hv, hA⟩ := own_kernel_of_det_zero hz hP
  refine Matrix.exists_mulVec_eq_zero_iff.1 ⟨Sum.elim v 0, ?_, ?_⟩
  · intro h
    apply hv0
    funext i
    have := congrFun h (Sum.inl i)
    simpa using this
  · rw [Matrix.fromBlocks_mulVec]
    simp only [Sum.elim_comp_inl, Sum.elim_comp_inr, hv, hA, Matrix.mulVec_zero, add_zero]
    ext i
    rcases i with i | i <;> simp

/-- Inégalité de Fischer. -/
theorem own_fischer_det {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    {z : Matrix (m ⊕ n) (m ⊕ n) ℂ} (h : z.PosSemidef) :
    ‖z.det‖ ≤ ‖z.toBlocks₁₁.det‖ * ‖z.toBlocks₂₂.det‖ := by
  have hB := own_psd_blocks h
  set P := z.toBlocks₁₁
  set A := z.toBlocks₁₂
  set Q := z.toBlocks₂₂
  rw [hB] at h
  by_cases hP : P.det = 0
  · have := own_fromBlocks_det_zero h hP
    rw [hB, this, norm_zero]
    exact mul_nonneg (norm_nonneg _) (norm_nonneg _)
  · have hPpsd : P.PosSemidef := by
      have := h.submatrix Sum.inl
      have e : (Matrix.fromBlocks P A Aᴴ Q).submatrix Sum.inl Sum.inl = P := by
        ext i j; rfl
      rwa [e] at this
    have hPd : P.PosDef := hPpsd.posDef_iff_det_ne_zero.2 hP
    have : Invertible P := Matrix.invertibleOfIsUnitDet _ (isUnit_iff_ne_zero.2 hP)
    have hS : (Q - Aᴴ * P⁻¹ * A).PosSemidef := (Matrix.PosDef.fromBlocks₁₁ A Q hPd).1 h
    have hdet : z.det = P.det * (Q - Aᴴ * P⁻¹ * A).det := by
      have key := Matrix.det_fromBlocks₁₁ P A Aᴴ Q
      rw [Matrix.invOf_eq_nonsing_inv] at key
      rw [hB]
      convert key using 3
    have hR : (Aᴴ * P⁻¹ * A).PosSemidef := by
      have := hPd.inv.posSemidef.conjTranspose_mul_mul_same A
      simpa [Matrix.mul_assoc] using this
    have hmono := own_norm_det_le_add hS hR
    rw [sub_add_cancel] at hmono
    rw [hdet, norm_mul]
    exact mul_le_mul_of_nonneg_left hmono (norm_nonneg _)

/-- Cauchy--Schwarz pour les déterminants. -/
theorem own_norm_det_sq_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {P A B Q : Matrix ι ι ℂ} (h : (Matrix.fromBlocks P A B Q).PosSemidef) :
    ‖A.det‖ ^ 2 ≤ ‖P.det‖ * ‖Q.det‖ := by
  have hBA := own_blocks_psd_eq h
  subst hBA
  by_cases hP : P.det = 0
  · obtain ⟨v, hv0, -, hA⟩ := own_kernel_of_det_zero h hP
    have hAd : Aᴴ.det = 0 := Matrix.exists_mulVec_eq_zero_iff.1 ⟨v, hv0, hA⟩
    rw [Matrix.det_conjTranspose, star_eq_zero] at hAd
    rw [hAd, hP]
    simp
  · have hPpsd : P.PosSemidef := by
      have := h.submatrix Sum.inl
      have e : (Matrix.fromBlocks P A Aᴴ Q).submatrix Sum.inl Sum.inl = P := by
        ext i j; rfl
      rwa [e] at this
    have hPd : P.PosDef := hPpsd.posDef_iff_det_ne_zero.2 hP
    have : Invertible P := Matrix.invertibleOfIsUnitDet _ (isUnit_iff_ne_zero.2 hP)
    have hS : (Q - Aᴴ * P⁻¹ * A).PosSemidef := (Matrix.PosDef.fromBlocks₁₁ A Q hPd).1 h
    have hR : (Aᴴ * P⁻¹ * A).PosSemidef := by
      have := hPd.inv.posSemidef.conjTranspose_mul_mul_same A
      simpa [Matrix.mul_assoc] using this
    have hmono := own_norm_det_le_add hR hS
    rw [add_sub_cancel] at hmono
    have hdetR : ‖(Aᴴ * P⁻¹ * A).det‖ * ‖P.det‖ = ‖A.det‖ ^ 2 := by
      rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_nonsing_inv, Matrix.det_conjTranspose,
        norm_mul, norm_mul, Ring.inverse_eq_inv', norm_inv, norm_star]
      have : ‖P.det‖ ≠ 0 := norm_ne_zero_iff.2 hP
      field_simp
    have hPn : 0 ≤ ‖P.det‖ := norm_nonneg _
    calc ‖A.det‖ ^ 2 = ‖(Aᴴ * P⁻¹ * A).det‖ * ‖P.det‖ := hdetR.symm
      _ ≤ ‖Q.det‖ * ‖P.det‖ := mul_le_mul_of_nonneg_right hmono hPn
      _ = _ := mul_comm _ _


section LevelForms
open LevelPlaces LevelPlaces.LevelForm Matrix

variable {E n : Type} [Field E] [CMType E] [Fintype n] {S : LevelPlaces E}
  {H : Subgroup (∀ i, GL n (ResField (S.placeAt i)))} {χ : H →* ℂ}
  {κ : NumberField.InfinitePlace E → ℕ → ℕ} {e : NumberField.InfinitePlace E → ℤ}
  {σ : ℂ ≃+* ℂ} {J : Type} [Fintype J] {y : J → S.LevelForm H χ κ e} {V β : ℝ} {k : ℕ}
  {z : Fin k → S.LevelForm H χ κ e}

theorem own_posSemidef_pairingMatrix {σ : J → ℂ ≃+* ℂ} : (pairingMatrix y σ).PosSemidef := by
  classical
  have hG := (weylGram_posDef (n := n) (κ := κ)).posSemidef
  have hterm : ∀ g, (Matrix.of fun i l : J ↦ gramForm (σ i ∘ y i g) (σ l ∘ y l g)).PosSemidef := by
    intro g
    set T : Matrix _ J ℂ := Matrix.of fun a i ↦ σ i (y i g a) with hT
    have h1 : (Matrix.of fun i l : J ↦ gramForm (σ i ∘ y i g) (σ l ∘ y l g)) =
        Matrix.conjTranspose T * (weylGramOver : Matrix (WeylIndex n κ) (WeylIndex n κ) ℂ) * T := by
      ext i l
      show star (σ i ∘ y i g) ⬝ᵥ (weylGramOver : Matrix (WeylIndex n κ) (WeylIndex n κ) ℂ) *ᵥ (σ l ∘ y l g)
        = _
      simp only [dotProduct, Matrix.mulVec, Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum,
        Matrix.conjTranspose_apply, hT, Matrix.of_apply, Pi.star_apply, Function.comp_apply]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      ring
    rw [h1]
    exact hG.conjTranspose_mul_mul_same T
  have hfin : Fintype (StdClasses (levelOf S.placeAt H)) := inferInstance
  have hP : pairingMatrix y σ = ∑ c : StdClasses (levelOf S.placeAt H),
      ((Nat.card (classAut (stdSpace E n).Γf (levelOf S.placeAt H) c.out) : ℚ)⁻¹ : ℚ) •
        (Matrix.of fun i l : J ↦ gramForm (σ i ∘ y i c.out) (σ l ∘ y l c.out)) := by
    ext i l
    simp only [pairingMatrix, Matrix.of_apply, Matrix.sum_apply, Matrix.smul_apply, classSum,
      finsum_eq_sum_of_fintype]
  rw [hP]
  refine Finset.sum_induction _ (fun M : Matrix J J ℂ => M.PosSemidef) (fun _ _ => .add)
    .zero fun c _ => ?_
  have hq : (0 : ℂ) ≤ (((Nat.card (classAut (stdSpace E n).Γf (levelOf S.placeAt H) c.out) : ℚ)⁻¹ : ℚ) : ℂ) := by
    have : (0 : ℚ) ≤ ((Nat.card (classAut (stdSpace E n).Γf (levelOf S.placeAt H) c.out) : ℚ)⁻¹) :=
      inv_nonneg.2 (Nat.cast_nonneg _)
    rw [← Complex.ofReal_ratCast]
    exact Complex.zero_le_real.2 (Rat.cast_nonneg.2 this)
  rw [← Rat.cast_smul_eq_qsmul ℂ]
  exact (hterm c.out).smul hq


/-- Le coefficient diagonal de la matrice d'appariement est la norme carrée conjuguée. -/
lemma own_diag_norm_eq (σ : ℂ ≃+* ℂ) (φ : S.LevelForm H χ κ e) :
    ‖(pairingMatrix (fun _ : Unit => φ) (fun _ => σ)) () ()‖ = φ.normSqAt σ := by
  classical
  have hpsd : (pairingMatrix (fun _ : Unit => φ) (fun _ => σ)).PosSemidef :=
    own_posSemidef_pairingMatrix
  have h0 : (0 : ℂ) ≤ (pairingMatrix (fun _ : Unit => φ) (fun _ => σ)) () () := hpsd.diag_nonneg
  rw [own_norm_eq_re h0]
  have hfin : Fintype (StdClasses (levelOf S.placeAt H)) := inferInstance
  simp only [pairingMatrix, Matrix.of_apply, LevelForm.normSqAt, classSum, finsum_eq_sum_of_fintype,
    stdClassSum]
  rw [Complex.re_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  have hre : ∀ (q : ℚ) (w : ℂ), ((q : ℂ) * w).re = (q : ℝ) * w.re := fun q w => by
    rw [← Complex.ofReal_ratCast, Complex.re_ofReal_mul]
  rw [Rat.smul_def, Rat.smul_def, hre]
  rfl

/-- Hadamard pour les formes : énoncé de `LevelForm.covolumeSq_le`. -/
theorem own_covolumeSq_le (hz : ∀ a, (z a).normSqAt σ ≤ Real.exp β) :
    covolumeSq z σ ≤ Real.exp (k * β) := by
  classical
  have hpsd : (pairingMatrix z fun _ => σ).PosSemidef := own_posSemidef_pairingMatrix
  have hhad := own_hadamard_det_inequality hpsd
  have hdiag : ∀ a : Fin k, ‖(pairingMatrix z fun _ => σ) a a‖ ≤ Real.exp β := fun a => by
    have := own_diag_norm_eq σ (z a)
    exact this.le.trans (hz a)
  have hprod : ∏ a : Fin k, ‖(pairingMatrix z fun _ => σ) a a‖ ≤ Real.exp (k * β) := by
    calc ∏ a : Fin k, ‖(pairingMatrix z fun _ => σ) a a‖ ≤ ∏ _a : Fin k, Real.exp β :=
          Finset.prod_le_prod₀ (fun a _ => norm_nonneg _) (fun a _ => hdiag a)
      _ = Real.exp (k * β) := by
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Real.exp_nat_mul]
  have : covolumeSq z σ = ‖(pairingMatrix z fun _ => σ).det‖ := rfl
  rw [this]
  exact le_trans (by convert hhad) hprod

/-- Énoncé de `LevelForm.covolumeSq_elim_le`. -/
theorem own_covolumeSq_elim_le (hz : ∀ a, (z a).normSqAt σ ≤ Real.exp β)
    (h : covolumeSq y σ ≤ Real.exp V) :
    covolumeSq (Sum.elim y z) σ ≤ Real.exp (V + k * β) := by
  classical
  have hpsd : (pairingMatrix (Sum.elim y z) fun _ => σ).PosSemidef := own_posSemidef_pairingMatrix
  have hf := own_fischer_det hpsd
  have h11 : (pairingMatrix (Sum.elim y z) fun _ => σ).toBlocks₁₁ = pairingMatrix y fun _ => σ :=
    Matrix.ext fun i j => rfl
  have h22 : (pairingMatrix (Sum.elim y z) fun _ => σ).toBlocks₂₂ = pairingMatrix z fun _ => σ :=
    Matrix.ext fun i j => rfl
  rw [h11, h22] at hf
  have hz' := own_covolumeSq_le hz
  have e1 : covolumeSq (Sum.elim y z) σ = ‖(pairingMatrix (Sum.elim y z) fun _ => σ).det‖ := rfl
  have e2 : covolumeSq y σ = ‖(pairingMatrix y fun _ => σ).det‖ := rfl
  have e3 : covolumeSq z σ = ‖(pairingMatrix z fun _ => σ).det‖ := rfl
  rw [e2] at h
  rw [e3] at hz'
  rw [e1, Real.exp_add]
  exact le_trans (by convert hf) (mul_le_mul h hz' (norm_nonneg _) (Real.exp_pos _).le)

/-- `σ` commute à `gramForm` : la matrice de Gram est entière. -/
lemma own_map_gramForm (σ : ℂ ≃+* ℂ) (ξ η : WeylIndex n κ → ℂ) :
    σ (gramForm ξ η) = gramForm (((starRingAut.trans σ).trans starRingAut) ∘ ξ) (σ ∘ η) := by
  show σ (star ξ ⬝ᵥ (weylGramOver : Matrix (WeylIndex n κ) (WeylIndex n κ) ℂ) *ᵥ η) =
    star (((starRingAut.trans σ).trans starRingAut) ∘ ξ) ⬝ᵥ
      (weylGramOver : Matrix (WeylIndex n κ) (WeylIndex n κ) ℂ) *ᵥ (σ ∘ η)
  simp only [dotProduct, Matrix.mulVec, map_sum, map_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  refine congrArg₂ _ ?_ (Finset.sum_congr rfl fun b _ => ?_)
  · simp
  · have hG : σ ((weylGramOver : Matrix (WeylIndex n κ) (WeylIndex n κ) ℂ) a b) =
        (weylGramOver : Matrix (WeylIndex n κ) (WeylIndex n κ) ℂ) a b := by
      show σ (((weylGram n κ a b : ℤ)) : ℂ) = ((weylGram n κ a b : ℤ) : ℂ)
      exact map_intCast σ _
    rw [hG]
    rfl

/-- `σ (⟨φ, φ'⟩)` s'écrit comme une somme de classes de formes de Gram conjuguées. -/
lemma own_map_inner (σ : ℂ ≃+* ℂ) (φ φ' : S.LevelForm H χ κ e) :
    σ (inner ℂ φ φ') = stdClassSum (levelOf _ H) fun g ↦
      gramForm (((starRingAut.trans σ).trans starRingAut) ∘ φ g) (σ ∘ φ' g) := by
  classical
  have h1 : inner ℂ φ φ' = innerAt 1 φ φ' := rfl
  have h2 := LevelForm.innerAt_eq_stdClassSum (1 : ℂ ≃+* ℂ) φ φ'
  have hfin : Fintype (StdClasses (levelOf S.placeAt H)) := inferInstance
  rw [h1, h2]
  simp only [inv_one, stdClassSum, classSum, finsum_eq_sum_of_fintype,
    map_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  have e : ((1 : ℂ ≃+* ℂ) : ℂ → ℂ) = id := rfl
  simp only [e, Function.id_comp, id_eq]
  rw [map_rat_smul]
  congr 1
  exact own_map_gramForm σ _ _

/-- Énoncé de `LevelForm.norm_map_det_gram_le`. -/
theorem own_norm_map_det_gram_le (h : ∀ σ, covolumeSq y σ ≤ Real.exp V) :
    ‖σ (Matrix.gram ℂ y).det‖ ≤ Real.exp V := by
  classical
  set σ' : ℂ ≃+* ℂ := (starRingAut.trans σ).trans starRingAut with hσ'
  set M : Matrix (J ⊕ J) (J ⊕ J) ℂ :=
    pairingMatrix (Sum.elim y y) (fun x => cond x.isLeft σ' σ) with hM
  have hpsd : M.PosSemidef := own_posSemidef_pairingMatrix
  have hfb : (Matrix.fromBlocks M.toBlocks₁₁ M.toBlocks₁₂ M.toBlocks₂₁ M.toBlocks₂₂).PosSemidef := by
    rw [Matrix.fromBlocks_toBlocks]; exact hpsd
  have hcs := own_norm_det_sq_le hfb
  have hP : M.toBlocks₁₁ = pairingMatrix y fun _ => σ' := Matrix.ext fun i j => rfl
  have hQ : M.toBlocks₂₂ = pairingMatrix y fun _ => σ := Matrix.ext fun i j => rfl
  have hA : M.toBlocks₁₂ = σ.toRingHom.mapMatrix (Matrix.gram ℂ y) := by
    ext i l
    show stdClassSum (levelOf _ H) (fun g ↦ gramForm (σ' ∘ y i g) (σ ∘ y l g)) = σ (inner ℂ (y i) (y l))
    exact (own_map_inner σ (y i) (y l)).symm
  rw [hP, hQ, hA] at hcs
  have e1 : ‖(pairingMatrix y fun _ => σ').det‖ ≤ Real.exp V := h σ'
  have e2 : ‖(pairingMatrix y fun _ => σ).det‖ ≤ Real.exp V := h σ
  have e3 : σ (Matrix.gram ℂ y).det = (σ.toRingHom.mapMatrix (Matrix.gram ℂ y)).det := by
    exact RingHom.map_det σ.toRingHom (Matrix.gram ℂ y)
  rw [e3]
  have hsq : ‖(σ.toRingHom.mapMatrix (Matrix.gram ℂ y)).det‖ ^ 2 ≤ Real.exp V ^ 2 := by
    calc _ ≤ ‖(pairingMatrix y fun _ => σ').det‖ * ‖(pairingMatrix y fun _ => σ).det‖ := hcs
      _ ≤ Real.exp V * Real.exp V := mul_le_mul e1 e2 (norm_nonneg _) (Real.exp_pos _).le
      _ = _ := (sq _).symm
  exact le_of_sq_le_sq hsq (Real.exp_pos _).le

end LevelForms


section LongForms

open Finset LinearMap Real Submodule Module LevelPlaces.LevelForm
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3

/-- Énoncé de `exists_extend_basis_of_span_eq_top` (`New/Heights/OneDeterminant.lean`). -/
theorem own_exists_extend_basis_of_span_eq_top {V : Type} [AddCommGroup V] [Module ℂ V] [Module.Finite ℂ V]
    {n : ℕ} {S : Set V} {y : Fin n → V} (i : LinearIndependent ℂ y) (h : span ℂ S = ⊤) :
    ∃ k z, (∀ a : Fin k, z a ∈ S) ∧ LinearIndependent ℂ (Sum.elim y z) ∧ finrank ℂ V = n + k := by
  set Y : Submodule ℂ V := span ℂ (Set.range y) with hY
  set T : Set (V ⧸ Y) := Y.mkQ '' S with hT
  have hspan : span ℂ T = ⊤ := by
    rw [hT, span_image, h, ← LinearMap.range_eq_map, range_mkQ]
  obtain ⟨w, hwT, -, hw⟩ := exists_fun_fin_finrank_span_eq ℂ T
  have hz : ∀ a, ∃ v ∈ S, Y.mkQ v = w a := fun a => hwT a
  choose z hzS hzw using hz
  refine ⟨_, z, hzS, ?_, ?_⟩
  · have hq : LinearIndependent ℂ (Submodule.Quotient.mk (p := Y) ∘ z) := by
      have : (Submodule.Quotient.mk (p := Y) ∘ z) = w := funext hzw
      rw [this]; exact hw
    exact (linearIndependent_span i).sumElim_of_quotient z hq
  · have h1 := Y.finrank_quotient_add_finrank
    have h2 : finrank ℂ Y = n := finrank_span_eq_card i |>.trans (by simp)
    have h3 : finrank ℂ (V ⧸ Y) = finrank ℂ (span ℂ T) := by
      rw [hspan]; simp
    rw [← h1, h2, h3]; ring

variable {P} {D : Data P} {n} {y : Fin n → _} {δ V} (i : LinearIndependent ℂ y) (hn :
  (1 - 4 / D.b ^ 2) * D.rowDim ≤ n) (I : D.IndexLe y δ) (hV : ∀ σ, covolumeSq (D.Θ 1 ∘ y) σ ≤ exp V)

include i hn I hV

/-- Énoncé de `Data.heightLe_volume_rows` (`New/Endgame/LongForms.lean`). -/
theorem own_heightLe_volume_rows {θ} (o : D.IsFitFamily θ) :
    HeightLe (V + 2 * δ + D.rowDim * D.b) fun ι ↦ D.𝔷 (θ ι) / D.𝔷 (1 : D.MFoldTwist) := by
  obtain ⟨⟨e, he, I⟩, γ, hγ, s⟩ := I, D.crude_rows
  choose k z ψ J c using own_exists_extend_basis_of_span_eq_top i ((s ▸ span_image
    (D.goodProjTranslate 1)).trans (by simp [range_smul, NeZero.ne, Module.End.one_eq_id]; rfl))
  choose ψ hψ ez using ψ
  have hα : ∀ σ : ℂ ≃+* ℂ, ‖σ (Matrix.gram ℂ (D.Θ 1 ∘ Sum.elim y z)).det‖ ≤
      Real.exp (V + k * (D.x ^ 99 + D.x₁ ^ 2 * D.b ^ 2)) := by
    intro σ
    refine own_norm_map_det_gram_le (fun σ => ?_)
    have e1 : (D.Θ 1 ∘ Sum.elim y z) = Sum.elim (D.Θ 1 ∘ y) (D.Θ 1 ∘ z) := by
      funext a; rcases a with a | a <;> rfl
    rw [e1]
    refine own_covolumeSq_elim_le (fun a => ?_) (hV σ)
    have hza : D.Θ 1 (z a) = D.iotaAtLevel .one (D.goodProjTranslate 1 (ψ a)).1 := by
      rw [ez a]; rfl
    show (D.Θ 1 (z a)).normSqAt σ ≤ _
    rw [hza]
    refine Data.normSqAt_goodProjTranslate_le (B := D.x₁ ^ 2 * D.b ^ 2) ?_
    intro g
    exact (hψ a).2 σ g
  have hu : (⇑(D.Θ 1)).Injective := by simp
  have hk : Module.finrank ℂ (SubmoduleElem D.rows) = Fintype.card (Fin n ⊕ Fin k) := by
    rw [c, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]
  have hγ0 : ∀ ι : PrimePadicIso, ((γ (θ ι) : ℂ) / (γ 1 : ℂ)) ≠ 0 := fun ι =>
    div_ne_zero (Units.ne_zero _) (Units.ne_zero _)
  have key := own_one_determinant (o := (1 : D.MFoldTwist)) (θ := θ) D.Θ hu J hk hα hγ0
    (hγ θ o) he (fun ι j => (integralForms ⟨j⟩).carrier) k ?w ?l
  case w =>
    intro ι j x hx y hy
    have h1 := norm_inner_le_one x y (⟨j⟩ : PadicPlace ι.1) (A := 1) ?hA hx hy
    · simpa using h1
    · intro g
      have hK : levelOf (D.levelPlaces (θ ι).toTameChar).placeAt
          (Data.lastResLevel (θ ι).toTameChar) ≤ D.chosenLevel := by
        refine Subgroup.map_mono (fun x hx => ?_)
        rw [Subgroup.mem_comap, Subgroup.mem_bot]
        have hx' := Subgroup.mem_comap.1 hx
        unfold Data.lastResLevel at hx'
        rw [Subgroup.mem_pi] at hx'
        funext i
        exact Subgroup.mem_bot.1 (hx' (Sum.inl i) (Set.mem_univ _)).2
      have hcard : Fintype.card (D.Y D.m) ≤ 2 * D.n D.m := by
        have := D.card_Y_le (le_refl D.m)
        omega
      rw [Data.classAut_eq_bot_of_le_chosenLevel hK hcard g]
      simp
  case l =>
    intro ι j
    obtain ⟨u, hu1, hu2⟩ := I ι.1 ⟨j⟩ (θ ι) (o.1 ι)
    set r : ℂ := (γ (θ ι) : ℂ) / (γ 1 : ℂ) with hr
    refine ⟨Matrix.fromBlocks ((embValRing (ι := (⟨j⟩ : PadicPlace ι.1))).subtype.mapMatrix u) 0 0 (r • (1 : Matrix (Fin k) (Fin k) ℂ)), ?_, ?_⟩
    · have hdet : (Matrix.fromBlocks ((embValRing (ι := (⟨j⟩ : PadicPlace ι.1))).subtype.mapMatrix u)
          0 0 (r • (1 : Matrix (Fin k) (Fin k) ℂ))).det = (u.det : ℂ) * r ^ k := by
        have h0 := Matrix.det_fromBlocks_zero₂₁
          ((embValRing (ι := (⟨j⟩ : PadicPlace ι.1))).subtype.mapMatrix u) (0 : Matrix (Fin n) (Fin k) ℂ)
          (r • (1 : Matrix (Fin k) (Fin k) ℂ))
        rw [Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_fin] at h0
        refine Eq.trans ?_ (congrArg (· * r ^ k) (RingHom.map_det (embValRing (ι := (⟨j⟩ : PadicPlace ι.1))).subtype u).symm)
        convert h0 using 2
      rw [hdet, map_mul, map_pow, norm_mul, norm_pow]
      have hu1' : Real.exp (-e ↑ι.fst) ≤ ‖j (u.det : ℂ)‖ := hu1
      calc Real.exp (-e ↑ι.fst) * ‖j r‖ ^ k ≤ ‖j (u.det : ℂ)‖ * ‖j r‖ ^ k :=
          mul_le_mul_of_nonneg_right hu1' (pow_nonneg (norm_nonneg _) _)
        _ = _ := by rw [mul_comm]
    · intro q
      show _ ∈ integralForms (⟨j⟩ : PadicPlace ι.1)
      rw [Fintype.sum_sum_type]
      rcases q with a | a
      · have e1 : ∀ b : Fin n, (Matrix.fromBlocks ((embValRing (ι := (⟨j⟩ : PadicPlace ι.1))).subtype.mapMatrix u)
            0 0 (r • (1 : Matrix (Fin k) (Fin k) ℂ))) (Sum.inl a) (Sum.inl b) = (u a b : ℂ) :=
          fun b => rfl
        have e2 : ∀ b : Fin k, (Matrix.fromBlocks ((embValRing (ι := (⟨j⟩ : PadicPlace ι.1))).subtype.mapMatrix u)
            0 0 (r • (1 : Matrix (Fin k) (Fin k) ℂ))) (Sum.inl a) (Sum.inr b) = 0 :=
          fun b => rfl
        simp only [e1, e2, zero_smul, Finset.sum_const_zero, add_zero]
        have := hu2 a
        rw [map_sum] at this
        convert this using 2 with b _
        exact ((D.Θ (θ ι)).map_smul (u a b : ℂ) (y b)).symm
      · have e1 : ∀ b : Fin n, (Matrix.fromBlocks ((embValRing (ι := (⟨j⟩ : PadicPlace ι.1))).subtype.mapMatrix u)
            0 0 (r • (1 : Matrix (Fin k) (Fin k) ℂ))) (Sum.inr a) (Sum.inl b) = 0 :=
          fun b => rfl
        have e2 : ∀ b : Fin k, (Matrix.fromBlocks ((embValRing (ι := (⟨j⟩ : PadicPlace ι.1))).subtype.mapMatrix u)
            0 0 (r • (1 : Matrix (Fin k) (Fin k) ℂ))) (Sum.inr a) (Sum.inr b) = if a = b then r else 0 :=
          fun b => by
            show (r • (1 : Matrix (Fin k) (Fin k) ℂ)) a b = _
            rw [Matrix.smul_apply, Matrix.one_apply]
            split_ifs <;> simp
        simp only [e1, e2, zero_smul, Finset.sum_const_zero, zero_add, ite_smul, Finset.sum_ite_eq,
          Finset.mem_univ, ite_true]
        have hz : (D.Θ (θ ι)) (Sum.elim y z (Sum.inr a)) =
            Data.iotaAtLevel (θ ι).toTameChar (D.goodProjTranslate 1 (ψ a)).1 := by
          rw [ez a]; rfl
        rw [hz]
        exact Data.goodProjTranslate_mem_integralForms (⟨j⟩ : PadicPlace ι.1)
          ((hψ a).1 (θ ι) ι.1 ⟨j⟩ (o.1 ι)) 1
  have hb : 0 < D.b := own_hasLogBound_pos D
  have hS : D.x ^ 99 + D.x₁ ^ 2 * D.b ^ 2 + ((2 * D.m * D.m : ℕ) : ℝ) * (2 * D.t * D.x ^ 999) ≤
      4⁻¹ * D.b ^ 3 := own_le_of_hasLogBound D
  have hk0 : (k : ℝ) = D.rowDim - n := by
    have : (D.rowDim : ℕ) = n + k := c
    rw [this]; push_cast; ring
  have hk1 : (k : ℝ) ≤ 4 / D.b ^ 2 * D.rowDim := by
    have : (1 - 4 / D.b ^ 2) * D.rowDim ≤ n := hn
    rw [hk0]; nlinarith
  have hkn : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hnum : V + ↑k * (D.x ^ 99 + D.x₁ ^ 2 * D.b ^ 2) + 2 * δ +
      ↑k * (↑(2 * D.m * D.m) * (2 * ↑D.t * D.x ^ 999)) ≤ V + 2 * δ + ↑D.rowDim * D.b := by
    have h1 : (k : ℝ) * (D.x ^ 99 + D.x₁ ^ 2 * D.b ^ 2 + ((2 * D.m * D.m : ℕ) : ℝ) * (2 * D.t * D.x ^ 999))
        ≤ D.rowDim * D.b := by
      calc (k : ℝ) * (_) ≤ k * (4⁻¹ * D.b ^ 3) := mul_le_mul_of_nonneg_left hS hkn
        _ ≤ (4 / D.b ^ 2 * D.rowDim) * (4⁻¹ * D.b ^ 3) :=
            mul_le_mul_of_nonneg_right hk1 (by positivity)
        _ = D.rowDim * D.b := by field_simp
    linarith
  exact own_HeightLe_le key hnum

end LongForms

end RHClosure

/-! ## Contrôles -/

open LevelPlaces.LevelForm in
example : (type_of% @RHClosure.own_posSemidef_pairingMatrix) = (type_of% @posSemidef_pairingMatrix) := rfl
open LevelPlaces.LevelForm in
example : (type_of% @RHClosure.own_norm_map_det_gram_le) = (type_of% @norm_map_det_gram_le) := rfl
open LevelPlaces.LevelForm in
example : (type_of% @RHClosure.own_covolumeSq_le) = (type_of% @covolumeSq_le) := rfl
open LevelPlaces.LevelForm in
example : (type_of% @RHClosure.own_covolumeSq_elim_le) = (type_of% @covolumeSq_elim_le) := rfl
example : (type_of% @RHClosure.own_exists_extend_basis_of_span_eq_top) =
    (type_of% @exists_extend_basis_of_span_eq_top) := rfl
example : (type_of% @RHClosure.own_heightLe_volume_rows) = (type_of% @Data.heightLe_volume_rows) := rfl

#print axioms RHClosure.own_posSemidef_pairingMatrix
#print axioms RHClosure.own_norm_map_det_gram_le
#print axioms RHClosure.own_covolumeSq_le
#print axioms RHClosure.own_covolumeSq_elim_le
#print axioms RHClosure.own_exists_extend_basis_of_span_eq_top
#print axioms RHClosure.own_heightLe_volume_rows

assert_avoids RHClosure.own_posSemidef_pairingMatrix : LevelPlaces.LevelForm.posSemidef_pairingMatrix
assert_avoids RHClosure.own_norm_map_det_gram_le : LevelPlaces.LevelForm.norm_map_det_gram_le LevelPlaces.LevelForm.covolumeSq_le LevelPlaces.LevelForm.covolumeSq_elim_le LevelPlaces.LevelForm.posSemidef_pairingMatrix hadamard_det_inequality fischer_det_inequality norm_det_sq_le_of_posSemidef norm_det_le_norm_det_of_posSemidef
assert_avoids RHClosure.own_covolumeSq_le : LevelPlaces.LevelForm.covolumeSq_le LevelPlaces.LevelForm.posSemidef_pairingMatrix hadamard_det_inequality
assert_avoids RHClosure.own_covolumeSq_elim_le : LevelPlaces.LevelForm.covolumeSq_elim_le LevelPlaces.LevelForm.covolumeSq_le LevelPlaces.LevelForm.posSemidef_pairingMatrix fischer_det_inequality hadamard_det_inequality
assert_avoids RHClosure.own_exists_extend_basis_of_span_eq_top : exists_extend_basis_of_span_eq_top
assert_avoids RHClosure.own_heightLe_volume_rows : Data.heightLe_volume_rows LevelPlaces.LevelForm.norm_map_det_gram_le LevelPlaces.LevelForm.covolumeSq_le LevelPlaces.LevelForm.covolumeSq_elim_le LevelPlaces.LevelForm.posSemidef_pairingMatrix exists_extend_basis_of_span_eq_top
-- one_determinant, HeightLe.*, IsIntMatrix.det_mem, hadamard/fischer, le_of_hasLogBound sont atteints par les entrées externes (crude_rows, ...) : non testés

audit_external RHClosure.own_posSemidef_pairingMatrix
audit_external RHClosure.own_norm_map_det_gram_le
audit_external RHClosure.own_covolumeSq_le
audit_external RHClosure.own_covolumeSq_elim_le
audit_external RHClosure.own_exists_extend_basis_of_span_eq_top
audit_external RHClosure.own_heightLe_volume_rows
