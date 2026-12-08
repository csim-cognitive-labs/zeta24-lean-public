import Bridge.StepAK
import New.Heights.OneDeterminant

/-!
# E511 (BK2) : `one_determinant` par nos preuves

Pré-enregistrement : `RHV6Fresh/PREENREGISTREMENT_E511_LA_FORMULE_DU_PRODUIT_ET_LES_HAUTEURS_PAR_NOS_PREUVES_20261205.md`.

`own_one_determinant` a l'énoncé de `one_determinant` (`New/Heights/OneDeterminant.lean`, paquet externe GRH,
Levent Alpöge avec Claude, Apache 2.0). Les définitions externes (`HeightLe`, `PrimePadicIso`, `complexToCp`,
`IsIntMatrix`) sont gardées. Les lemmes externes de hauteur `HeightLe.mul`, `HeightLe.pow` et
`IsIntMatrix.det_mem` sont refaits ici (`own_HeightLe_mul`, `own_HeightLe_pow`, `own_IsIntMatrix_det_mem`).
Les autres lemmes du fichier source (`inner_sum_sum_eq_card_mul`, `card_mul_sum_det_le`, `dyadSum`, ...,
`exists_few_translates`, `exists_extend_basis_of_span_eq_top`) ne sont pas utilisés par `one_determinant`.
-/

open scoped Matrix InnerProductSpace

namespace RHClosure

/-! ## Hauteurs : produit, puissance, monotonie en `c`, congruence -/

theorem own_HeightLe_mul {c c' : ℝ} {y y' : PrimePadicIso → ℂ} (h : HeightLe c y)
    (h' : HeightLe c' y') : HeightLe (c + c') (y * y') := by
  obtain ⟨H, α, e, hH, h1, h2, h3⟩ := h
  obtain ⟨K, β, f, hK, k1, k2, k3⟩ := h'
  refine ⟨H * K, α + β, e + f, mul_ne_zero hH hK, ?_, ?_, ?_⟩
  · intro σ
    rw [map_mul, norm_mul, Real.exp_add]
    exact mul_le_mul (h1 σ) (k1 σ) (norm_nonneg _) (Real.exp_nonneg _)
  · intro ι
    have hh := mul_le_mul (h2 ι) (k2 ι) (norm_nonneg _) (Real.exp_nonneg _)
    have e1 : H * K * (y * y') ι = (H * y ι) * (K * y' ι) := by
      simp only [Pi.mul_apply]
      ring
    rw [e1, map_mul, norm_mul]
    simp only [Pi.add_apply, Real.exp_add]
    exact hh
  · filter_upwards [h3, k3] with M hM kM
    simp only [Pi.add_apply, Finset.sum_add_distrib]
    linarith

theorem own_HeightLe_le {c c' : ℝ} {y : PrimePadicIso → ℂ} (h : HeightLe c y) (hc : c ≤ c') :
    HeightLe c' y := by
  obtain ⟨H, α, e, hH, h1, h2, h3⟩ := h
  exact ⟨H, α, e, hH, h1, h2, h3.mono (fun M hM => le_trans hM hc)⟩

theorem own_HeightLe_congr {c : ℝ} {y y' : PrimePadicIso → ℂ} (h : HeightLe c y)
    (e : ∀ ι, y ι = y' ι) : HeightLe c y' := by
  have hy : y = y' := funext e
  rw [← hy]
  exact h

theorem own_HeightLe_one : HeightLe 0 (1 : PrimePadicIso → ℂ) := by
  refine ⟨1, 0, fun _ => 0, one_ne_zero, ?_, ?_, ?_⟩
  · intro σ
    first
      | simp only [map_one, norm_one, Real.exp_zero, le_refl]
      | simp
  · intro ι
    first
      | simp only [Pi.one_apply, mul_one, map_one, norm_one, Real.exp_zero, le_refl]
      | simp
  · refine Filter.Eventually.of_forall (fun M => ?_)
    first
      | simp only [Finset.sum_const_zero, zero_add, le_refl]
      | simp

theorem own_HeightLe_pow {c : ℝ} {y : PrimePadicIso → ℂ} (h : HeightLe c y) (n : ℕ) :
    HeightLe (n * c) (y ^ n) := by
  induction n with
  | zero =>
    rw [pow_zero, Nat.cast_zero, zero_mul]
    exact own_HeightLe_one
  | succ n ih =>
    rw [pow_succ]
    refine own_HeightLe_le (own_HeightLe_mul ih h) (le_of_eq ?_)
    push_cast
    ring

/-- Construction d'une hauteur `α + 2δ` à partir d'une borne locale `exp (2 e_l)`. -/
theorem own_HeightLe_intro {α δ : ℝ} {D : ℂ} (hD : D ≠ 0) (hDσ : ∀ σ : ℂ ≃+* ℂ, ‖σ D‖ ≤ Real.exp α)
    (e : ℕ → ℝ) (he : ∀ U : Finset ℕ, ∑ l ∈ U, e l ≤ δ) (y F : PrimePadicIso → ℂ)
    (hy : ∀ ι, D * y ι = F ι) (hloc : ∀ ι : PrimePadicIso, ‖ι.2 (F ι)‖ ≤ Real.exp (2 * e ι.1)) :
    HeightLe (α + 2 * δ) y := by
  have key : ∀ U : Finset ℕ, ∑ l ∈ U, 2 * e l ≤ 2 * δ := by
    intro U
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (he U) (by norm_num)
  refine ⟨D, α, fun l => 2 * e l, hD, hDσ, ?_, ?_⟩
  · intro ι
    rw [hy ι]
    exact hloc ι
  · exact Filter.Eventually.of_forall (fun M => add_le_add le_rfl (key _))

theorem own_mul_pow_inv_pow {z r : ℂ} (hz : z ≠ 0) (k : ℕ) : r * z ^ k * z⁻¹ ^ k = r := by
  rw [mul_assoc, ← mul_pow, mul_inv_cancel₀ hz, one_pow, mul_one]

/-! ## Matrices entières -/

/-- Le sous-anneau `{z | ‖j z‖ ≤ 1}` pour une norme non archimédienne. -/
noncomputable def own_intSubring {F : Type*} [NormedField F] (hF : IsNonarchimedean (Norm.norm : F → ℝ))
    (j : ℂ →+* F) : Subring ℂ where
  carrier := {z | ‖j z‖ ≤ 1}
  mul_mem' := fun {a b} ha hb => by
    have ha' : ‖j a‖ ≤ 1 := ha
    have hb' : ‖j b‖ ≤ 1 := hb
    show ‖j (a * b)‖ ≤ 1
    rw [map_mul, norm_mul]
    first
      | exact mul_le_one₀ ha' (norm_nonneg _) hb'
      | nlinarith [norm_nonneg (j a), norm_nonneg (j b)]
  one_mem' := by
    have h1 : ‖j 1‖ = 1 := by rw [map_one, norm_one]
    show ‖j 1‖ ≤ 1
    exact h1.le
  add_mem' := fun {a b} ha hb => by
    have ha' : ‖j a‖ ≤ 1 := ha
    have hb' : ‖j b‖ ≤ 1 := hb
    show ‖j (a + b)‖ ≤ 1
    rw [map_add]
    exact (hF (j a) (j b)).trans (sup_le ha' hb')
  zero_mem' := by
    have h0 : ‖j 0‖ = 0 := by rw [map_zero, norm_zero]
    show ‖j 0‖ ≤ 1
    rw [h0]
    exact zero_le_one
  neg_mem' := fun {a} ha => by
    have ha' : ‖j a‖ ≤ 1 := ha
    show ‖j (-a)‖ ≤ 1
    rw [map_neg, norm_neg]
    exact ha'

theorem own_mem_intSubring {F : Type*} [NormedField F] (hF : IsNonarchimedean (Norm.norm : F → ℝ))
    (j : ℂ →+* F) (z : ℂ) : z ∈ own_intSubring hF j ↔ ‖j z‖ ≤ 1 := Iff.rfl

/-- Énoncé de `IsIntMatrix.det_mem`. -/
theorem own_IsIntMatrix_det_mem {A : Type*} [CommRing A] {R : Subring A} {n : Type*} [Fintype n]
    {M : Matrix n n A} (h : IsIntMatrix R M) : M.det ∈ R := by
  let M' : Matrix n n R := Matrix.of fun i j => ⟨M i j, h i j⟩
  have h1 : R.subtype.mapMatrix M' = M := by
    ext i j
    rfl
  have h2 := RingHom.map_det R.subtype M'
  rw [h1] at h2
  rw [← h2]
  exact (M'.det).2

/-! ## Inégalité réelle -/

theorem own_real_aux {A X C E a1 b1 t : ℝ} (hX : 0 ≤ X) (ha1 : 0 ≤ a1) (hb1 : 0 ≤ b1) (hE : 0 ≤ E)
    (hA : E * a1 ≤ A) (hC : E * b1 ≤ C) (hA0 : 0 ≤ A) (hC0 : 0 ≤ C) (h : A * X * C ≤ 1)
    (ht : E * t = 1) (ht0 : 0 ≤ t) : X * (a1 * b1) ≤ t * t := by
  have h3 : (E * a1) * X * (E * b1) ≤ A * X * C :=
    mul_le_mul (mul_le_mul_of_nonneg_right hA hX) hC (mul_nonneg hE hb1) (mul_nonneg hA0 hX)
  have h4 : X * (a1 * b1) * (E * E) ≤ 1 := by
    have h5 : X * (a1 * b1) * (E * E) = (E * a1) * X * (E * b1) := by ring
    linarith
  calc X * (a1 * b1) = X * (a1 * b1) * (E * E) * (t * t) := by
        linear_combination (-(X * (a1 * b1) * (1 + E * t))) * ht
    _ ≤ 1 * (t * t) := mul_le_mul_of_nonneg_right h4 (mul_nonneg ht0 ht0)
    _ = t * t := one_mul _

/-! ## La borne locale en un `ι` -/

theorem own_local_bound {F : Type*} [NormedField F] (hF : IsNonarchimedean (Norm.norm : F → ℝ))
    {S : Type} [Fintype S] {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (v : S → E) (j : ℂ →+* F) (Λ' Λ : Set E)
    (w : ∀ a ∈ Λ', ∀ b ∈ Λ, ‖j (inner ℂ a b)‖ ≤ 1) (γ : ℂ) (k : ℕ) (ε : ℝ) (N P : Matrix S S ℂ)
    (hN1 : Real.exp (-ε) * ‖(j.comp (starRingEnd ℂ)) γ‖ ^ k ≤ ‖(j.comp (starRingEnd ℂ)) N.det‖)
    (hN2 : ∀ i, ∑ l, N i l • v l ∈ Λ')
    (hP1 : Real.exp (-ε) * ‖j γ‖ ^ k ≤ ‖j P.det‖)
    (hP2 : ∀ i, ∑ l, P i l • v l ∈ Λ) :
    ‖j ((Matrix.gram ℂ v).det * (((‖γ‖ ^ 2 : ℝ) : ℂ)) ^ k)‖ ≤ Real.exp (2 * ε) := by
  have hQ' : ∀ i k', (N.map (starRingEnd ℂ) * Matrix.gram ℂ v * Pᵀ) i k' =
      star (N i) ⬝ᵥ (Matrix.gram ℂ v *ᵥ P k') := by
    intro i k'
    simp only [Matrix.mul_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
      Matrix.map_apply, Pi.star_apply, starRingEnd_apply, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ => ?_))
    ring
  have hQ : ∀ i k', (N.map (starRingEnd ℂ) * Matrix.gram ℂ v * Pᵀ) i k' =
      inner ℂ (∑ l, N i l • v l) (∑ l, P k' l • v l) := fun i k' =>
    (hQ' i k').trans (Matrix.star_dotProduct_gram_mulVec v (N i) (P k'))
  have hint : IsIntMatrix (own_intSubring hF j) (N.map (starRingEnd ℂ) * Matrix.gram ℂ v * Pᵀ) := by
    intro i k'
    rw [hQ i k']
    exact (own_mem_intSubring hF j _).2 (w _ (hN2 i) _ (hP2 k'))
  have hd : ‖j ((N.map (starRingEnd ℂ) * Matrix.gram ℂ v * Pᵀ).det)‖ ≤ 1 :=
    (own_mem_intSubring hF j _).1 (own_IsIntMatrix_det_mem hint)
  have hdetN : (N.map (starRingEnd ℂ)).det = starRingEnd ℂ N.det := by
    have h := RingHom.map_det (starRingEnd ℂ) N
    first
      | exact h.symm
      | (rw [RingHom.mapMatrix_apply] at h; exact h.symm)
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, hdetN] at hd
  simp only [map_mul, norm_mul] at hd
  have hA' : Real.exp (-ε) * ‖j (starRingEnd ℂ γ)‖ ^ k ≤ ‖j (starRingEnd ℂ N.det)‖ := hN1
  have hz : (((‖γ‖ ^ 2 : ℝ) : ℂ)) = (starRingEnd ℂ) γ * γ := by
    first
      | (rw [Complex.conj_mul']; norm_cast)
      | (rw [Complex.conj_mul']; push_cast; ring)
      | (rw [Complex.conj_mul']; simp)
      | (simp [Complex.conj_mul'])
      | (rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq])
  have hrw : ‖j ((Matrix.gram ℂ v).det * (((‖γ‖ ^ 2 : ℝ) : ℂ)) ^ k)‖ =
      ‖j (Matrix.gram ℂ v).det‖ * (‖j (starRingEnd ℂ γ)‖ ^ k * ‖j γ‖ ^ k) := by
    rw [hz]
    simp only [map_mul, map_pow, norm_mul, norm_pow, mul_pow]
  have ht : Real.exp (-ε) * Real.exp ε = 1 := by
    first
      | (rw [← Real.exp_add, neg_add_cancel, Real.exp_zero])
      | (rw [← Real.exp_add]; simp)
  rw [hrw, two_mul, Real.exp_add]
  exact own_real_aux (norm_nonneg _) (pow_nonneg (norm_nonneg _) k) (pow_nonneg (norm_nonneg _) k)
    (Real.exp_pos _).le hA' hP1 (norm_nonneg _) (norm_nonneg _) hd ht (Real.exp_pos _).le

/-! ## Gram déterminant et volume -/

theorem own_gram_det_eq {S W : Type} [Fintype S] [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    [FiniteDimensional ℂ W] (x : S → W) (hk : Module.finrank ℂ W = Fintype.card S) :
    ∃ c : ℝ, ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E] (f : W →ₗ[ℂ] E),
      (Matrix.gram ℂ (⇑f ∘ x)).det = (((f.normDet ^ 2 * c ^ 2 : ℝ)) : ℂ) := by
  obtain ⟨L, hL⟩ : ∃ L : EuclideanSpace ℂ S →ₗ[ℂ] W,
      ∀ l, L (EuclideanSpace.basisFun S ℂ l) = x l :=
    ⟨(EuclideanSpace.basisFun S ℂ).toBasis.constr ℂ x, fun l =>
      Module.Basis.constr_basis (EuclideanSpace.basisFun S ℂ).toBasis ℂ x l⟩
  have hfin : Module.finrank ℂ (EuclideanSpace ℂ S) = Module.finrank ℂ W := by
    first
      | (rw [finrank_euclideanSpace]; exact hk.symm)
      | (simpa using hk.symm)
  refine ⟨L.normDet, fun E _ _ f => ?_⟩
  have h1 := (f ∘ₗ L).normDet_sq_eq_det_gram (EuclideanSpace.basisFun S ℂ)
  have hv : ∀ b, (f ∘ₗ L) (EuclideanSpace.basisFun S ℂ b) = (⇑f ∘ x) b := fun b => by
    simp only [LinearMap.comp_apply, hL, Function.comp_apply]
  simp only [hv] at h1
  rw [LinearMap.normDet_comp_of_finrank_eq L f hfin, mul_pow] at h1
  first
    | exact h1.symm
    | (simpa using h1.symm)
    | (push_cast at h1 ⊢; exact h1.symm)

end RHClosure

/-! ## L'énoncé -/

namespace RHClosure

open Module InnerProductSpace Finset EuclideanSpace Complex Matrix WithLp Fintype AddChar Submodule
  OrthonormalBasis LinearMap Real NormedField in
theorem own_one_determinant {Θ W S : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
  [Module.Finite ℂ W] {θ : _ → Θ} {H : Θ → Type} [∀ ϑ, NormedAddCommGroup (H ϑ)] [∀ ϑ,
  InnerProductSpace ℂ (H ϑ)] (u : ∀ ϑ, W →ₗ[ℂ] H ϑ) {o} (hu : (⇑(u o)).Injective) [Fintype S] {x :
  S → W} (i : LinearIndependent ℂ x) (hk : finrank ℂ W = card S) {α δ g} (hα : ∀ σ : ℂ ≃+* ℂ, ‖σ
  (gram ℂ (u o ∘ x)).det‖ ≤ Real.exp α) {γ : _ → ℂ} (γ0 : ∀ ι, γ ι ≠ 0) (hγ : HeightLe g fun ι ↦ (‖γ
  ι‖ ^ 2 :)⁻¹) {e : ℕ → ℝ} (he : ∀ U, ∑ l ∈ U, e l ≤ δ) (Λ : ∀ ι : PrimePadicIso, (ℂ →+* ℂ_[ι.1]) →
  Set (H (θ ι))) (k : ℕ) (w : ∀ ι j, ∀ x ∈ Λ ι (j.comp (starRingEnd ℂ)), ∀ y ∈ Λ ι j, ‖j ⟪x, y⟫_ℂ‖ ≤
  1) (l : ∀ ι j, ∃ m, Real.exp (-e ι.1) * ‖j (γ ι)‖ ^ k ≤ ‖j (det m)‖ ∧ ∀ i, ∑ l, m i l • u _ (x
  l) ∈ Λ ι j) : HeightLe (α + 2 * δ + k * g) fun ι ↦ (u (θ ι)).normDet ^ 2 / (u o).normDet ^ 2 := by
  have Z : (gram ℂ (u o ∘ x)).det ≠ 0 := by
    first
      | exact Matrix.det_gram_ne_zero_iff_linearIndependent.2
          (i.map' (u o) (LinearMap.ker_eq_bot.2 hu))
      | exact Matrix.det_gram_ne_zero_iff_linearIndependent.2
          (i.map_injOn (u o) (fun _ _ _ _ hh => hu hh))
  obtain ⟨c, hc⟩ := own_gram_det_eq x hk
  have hG : ∀ ϑ : Θ, (gram ℂ (u ϑ ∘ x)).det = (((u ϑ).normDet ^ 2 * c ^ 2 : ℝ) : ℂ) :=
    fun ϑ => hc (H ϑ) (u ϑ)
  have hc0 : c ≠ 0 := by
    intro h0
    apply Z
    rw [hG o, h0]
    first
      | simp
      | norm_num
  have hc2 : (c : ℂ) ^ 2 ≠ 0 := _root_.pow_ne_zero 2 (Complex.ofReal_ne_zero.2 hc0)
  have hne : ∀ ι : PrimePadicIso, (((‖γ ι‖ ^ 2 : ℝ) : ℂ)) ≠ 0 := fun ι =>
    Complex.ofReal_ne_zero.2 (_root_.pow_ne_zero 2 (_root_.norm_ne_zero_iff.2 (γ0 ι)))
  have hloc : ∀ ι : PrimePadicIso, ‖ι.2 ((gram ℂ (u (θ ι) ∘ x)).det *
      (((‖γ ι‖ ^ 2 : ℝ) : ℂ)) ^ k)‖ ≤ Real.exp (2 * e ι.1) := by
    intro ι
    obtain ⟨P, hP1, hP2⟩ := l ι (complexToCp ι.2)
    obtain ⟨N, hN1, hN2⟩ := l ι ((complexToCp ι.2).comp (starRingEnd ℂ))
    have hb := own_local_bound (PadicComplex.isNonarchimedean (ι.1 : ℕ)) (u (θ ι) ∘ x)
      (complexToCp ι.2) (Λ ι ((complexToCp ι.2).comp (starRingEnd ℂ))) (Λ ι (complexToCp ι.2))
      (w ι (complexToCp ι.2)) (γ ι) k (e ι.1) N P hN1 hN2 hP1 hP2
    have hnorm : ∀ z : ℂ, ‖complexToCp ι.2 z‖ = ‖ι.2 z‖ := fun z =>
      PadicComplex.norm_extends (ι.1 : ℕ) (ι.2 z)
    rw [hnorm] at hb
    exact hb
  have hA : HeightLe (α + 2 * δ) (fun ι : PrimePadicIso => (gram ℂ (u (θ ι) ∘ x)).det /
      (gram ℂ (u o ∘ x)).det * (((‖γ ι‖ ^ 2 : ℝ) : ℂ)) ^ k) :=
    own_HeightLe_intro Z hα e he (fun ι : PrimePadicIso => (gram ℂ (u (θ ι) ∘ x)).det /
      (gram ℂ (u o ∘ x)).det * (((‖γ ι‖ ^ 2 : ℝ) : ℂ)) ^ k)
      (fun ι => (gram ℂ (u (θ ι) ∘ x)).det * (((‖γ ι‖ ^ 2 : ℝ) : ℂ)) ^ k)
      (fun ι => by
        show (gram ℂ (u o ∘ x)).det * ((gram ℂ (u (θ ι) ∘ x)).det / (gram ℂ (u o ∘ x)).det *
          (((‖γ ι‖ ^ 2 : ℝ) : ℂ)) ^ k) = _
        first
          | rw [← _root_.mul_assoc, _root_.mul_div_cancel₀ _ Z]
          | field_simp)
      hloc
  have hγ' : HeightLe g (fun ι : PrimePadicIso => (((‖γ ι‖ ^ 2 : ℝ) : ℂ))⁻¹) := by
    first
      | exact hγ
      | exact own_HeightLe_congr hγ (fun ι => by first | rfl | (push_cast; rfl) | push_cast | simp)
  refine own_HeightLe_congr (own_HeightLe_mul hA (own_HeightLe_pow hγ' k)) (fun ι => ?_)
  have hz0 := hne ι
  show (gram ℂ (u (θ ι) ∘ x)).det / (gram ℂ (u o ∘ x)).det * (((‖γ ι‖ ^ 2 : ℝ) : ℂ)) ^ k *
    ((((‖γ ι‖ ^ 2 : ℝ) : ℂ))⁻¹) ^ k = _
  rw [own_mul_pow_inv_pow hz0 k, hG (θ ι), hG o]
  first
    | (push_cast; exact _root_.mul_div_mul_right _ _ hc2)
    | (push_cast; field_simp)
    | (simp only [Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_div]
       exact _root_.mul_div_mul_right _ _ hc2)

end RHClosure

/-! ## Contrôles -/

example : (type_of% @RHClosure.own_one_determinant) = (type_of% @one_determinant) := rfl

#print axioms RHClosure.own_HeightLe_mul
#print axioms RHClosure.own_HeightLe_pow
#print axioms RHClosure.own_IsIntMatrix_det_mem
#print axioms RHClosure.own_one_determinant

assert_avoids RHClosure.own_HeightLe_mul : HeightLe.mul HeightLe.pow HeightLe.prod HeightLe.of_le HeightLe.mono HeightLe.nonneg IsIntMatrix.det_mem one_determinant
assert_avoids RHClosure.own_HeightLe_pow : HeightLe.mul HeightLe.pow HeightLe.prod HeightLe.of_le HeightLe.mono HeightLe.nonneg IsIntMatrix.det_mem one_determinant
assert_avoids RHClosure.own_IsIntMatrix_det_mem : HeightLe.mul HeightLe.pow HeightLe.prod HeightLe.of_le HeightLe.mono HeightLe.nonneg IsIntMatrix.det_mem one_determinant
assert_avoids RHClosure.own_one_determinant : HeightLe.mul HeightLe.pow HeightLe.prod HeightLe.of_le HeightLe.mono HeightLe.nonneg IsIntMatrix.det_mem one_determinant

audit_external RHClosure.own_HeightLe_mul
audit_external RHClosure.own_HeightLe_pow
audit_external RHClosure.own_IsIntMatrix_det_mem
audit_external RHClosure.own_one_determinant
