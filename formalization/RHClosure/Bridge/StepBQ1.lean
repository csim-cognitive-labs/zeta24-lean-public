import Bridge.StepBI
import Bridge.StepBJ1
import Bridge.StepBM2
import Bridge.StepBL2
import Bridge.StepBP1
import Bridge.StepBP2
import Bridge.StepBP3
import Bridge.StepBP4
import Bridge.StepBP6
import Bridge.StepBP7
import Bridge.StepBP8
import Bridge.StepBN

/-!
# E516 (BQ1) : assemblage de la chaîne couche 3 -> limite locale

Pré-enregistrement : `RHV6Fresh/PREENREGISTREMENT_E516_LA_LIMITE_LOCALE_COUCHE_4_ET_ASSEMBLAGE_20261205.md`.
Les modules `StepBK2` et `StepBP5` ne peuvent pas être importés avec `StepBK1` (via `StepBP4`, `StepBP8`) ni avec
`StepBP1` (clash de noms) : leurs preuves nécessaires (`own_one_determinant`, `own_covolumeSq_le`,
`own_heightLe_volume_rows` et leurs auxiliaires) sont COPIÉES ci-dessous sous des noms `bq1_…`
(copie textuelle de `StepBK2` lignes 21-243 et `StepBP5` lignes 10-506, sauf `own_exists_extend_basis_of_span_eq_top`
qui est celui de `StepBP1`). Aucun module existant n'est modifié.
-/

set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3

namespace RHClosure
end RHClosure

section BQ1copyBK2
open scoped Matrix InnerProductSpace
namespace RHClosure
/-! ## Hauteurs : produit, puissance, monotonie en `c`, congruence -/

theorem bq1_HeightLe_mul {c c' : ℝ} {y y' : PrimePadicIso → ℂ} (h : HeightLe c y)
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

theorem bq1_HeightLe_le {c c' : ℝ} {y : PrimePadicIso → ℂ} (h : HeightLe c y) (hc : c ≤ c') :
    HeightLe c' y := by
  obtain ⟨H, α, e, hH, h1, h2, h3⟩ := h
  exact ⟨H, α, e, hH, h1, h2, h3.mono (fun M hM => le_trans hM hc)⟩

theorem bq1_HeightLe_congr {c : ℝ} {y y' : PrimePadicIso → ℂ} (h : HeightLe c y)
    (e : ∀ ι, y ι = y' ι) : HeightLe c y' := by
  have hy : y = y' := funext e
  rw [← hy]
  exact h

theorem bq1_HeightLe_one : HeightLe 0 (1 : PrimePadicIso → ℂ) := by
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

theorem bq1_HeightLe_pow {c : ℝ} {y : PrimePadicIso → ℂ} (h : HeightLe c y) (n : ℕ) :
    HeightLe (n * c) (y ^ n) := by
  induction n with
  | zero =>
    rw [pow_zero, Nat.cast_zero, zero_mul]
    exact bq1_HeightLe_one
  | succ n ih =>
    rw [pow_succ]
    refine bq1_HeightLe_le (bq1_HeightLe_mul ih h) (le_of_eq ?_)
    push_cast
    ring

/-- Construction d'une hauteur `α + 2δ` à partir d'une borne locale `exp (2 e_l)`. -/
theorem bq1_HeightLe_intro {α δ : ℝ} {D : ℂ} (hD : D ≠ 0) (hDσ : ∀ σ : ℂ ≃+* ℂ, ‖σ D‖ ≤ Real.exp α)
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

theorem bq1_mul_pow_inv_pow {z r : ℂ} (hz : z ≠ 0) (k : ℕ) : r * z ^ k * z⁻¹ ^ k = r := by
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

theorem bq1_mem_intSubring {F : Type*} [NormedField F] (hF : IsNonarchimedean (Norm.norm : F → ℝ))
    (j : ℂ →+* F) (z : ℂ) : z ∈ own_intSubring hF j ↔ ‖j z‖ ≤ 1 := Iff.rfl

/-- Énoncé de `IsIntMatrix.det_mem`. -/
theorem bq1_IsIntMatrix_det_mem {A : Type*} [CommRing A] {R : Subring A} {n : Type*} [Fintype n]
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

theorem bq1_real_aux {A X C E a1 b1 t : ℝ} (hX : 0 ≤ X) (ha1 : 0 ≤ a1) (hb1 : 0 ≤ b1) (hE : 0 ≤ E)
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

theorem bq1_local_bound {F : Type*} [NormedField F] (hF : IsNonarchimedean (Norm.norm : F → ℝ))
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
    exact (bq1_mem_intSubring hF j _).2 (w _ (hN2 i) _ (hP2 k'))
  have hd : ‖j ((N.map (starRingEnd ℂ) * Matrix.gram ℂ v * Pᵀ).det)‖ ≤ 1 :=
    (bq1_mem_intSubring hF j _).1 (bq1_IsIntMatrix_det_mem hint)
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
  exact bq1_real_aux (norm_nonneg _) (pow_nonneg (norm_nonneg _) k) (pow_nonneg (norm_nonneg _) k)
    (Real.exp_pos _).le hA' hP1 (norm_nonneg _) (norm_nonneg _) hd ht (Real.exp_pos _).le

/-! ## Gram déterminant et volume -/

theorem bq1_gram_det_eq {S W : Type} [Fintype S] [NormedAddCommGroup W] [InnerProductSpace ℂ W]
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
theorem bq1_one_determinant {Θ W S : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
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
  obtain ⟨c, hc⟩ := bq1_gram_det_eq x hk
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
    have hb := bq1_local_bound (PadicComplex.isNonarchimedean (ι.1 : ℕ)) (u (θ ι) ∘ x)
      (complexToCp ι.2) (Λ ι ((complexToCp ι.2).comp (starRingEnd ℂ))) (Λ ι (complexToCp ι.2))
      (w ι (complexToCp ι.2)) (γ ι) k (e ι.1) N P hN1 hN2 hP1 hP2
    have hnorm : ∀ z : ℂ, ‖complexToCp ι.2 z‖ = ‖ι.2 z‖ := fun z =>
      PadicComplex.norm_extends (ι.1 : ℕ) (ι.2 z)
    rw [hnorm] at hb
    exact hb
  have hA : HeightLe (α + 2 * δ) (fun ι : PrimePadicIso => (gram ℂ (u (θ ι) ∘ x)).det /
      (gram ℂ (u o ∘ x)).det * (((‖γ ι‖ ^ 2 : ℝ) : ℂ)) ^ k) :=
    bq1_HeightLe_intro Z hα e he (fun ι : PrimePadicIso => (gram ℂ (u (θ ι) ∘ x)).det /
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
      | exact bq1_HeightLe_congr hγ (fun ι => by first | rfl | (push_cast; rfl) | push_cast | simp)
  refine bq1_HeightLe_congr (bq1_HeightLe_mul hA (bq1_HeightLe_pow hγ' k)) (fun ι => ?_)
  have hz0 := hne ι
  show (gram ℂ (u (θ ι) ∘ x)).det / (gram ℂ (u o ∘ x)).det * (((‖γ ι‖ ^ 2 : ℝ) : ℂ)) ^ k *
    ((((‖γ ι‖ ^ 2 : ℝ) : ℂ))⁻¹) ^ k = _
  rw [bq1_mul_pow_inv_pow hz0 k, hG (θ ι), hG o]
  first
    | (push_cast; exact _root_.mul_div_mul_right _ _ hc2)
    | (push_cast; field_simp)
    | (simp only [Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_div]
       exact _root_.mul_div_mul_right _ _ hc2)

end RHClosure
end BQ1copyBK2

section BQ1copyBP5
open scoped Matrix ComplexOrder MatrixOrder
namespace RHClosure

lemma bq1_psd_eq_conjTranspose_mul_self {n : Type*} [Fintype n] [DecidableEq n] {D : Matrix n n ℂ}
    (hD : D.PosSemidef) : ∃ E : Matrix n n ℂ, D = Eᴴ * E := by
  obtain ⟨E, hE⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hD.nonneg
  exact ⟨E, hE⟩

lemma bq1_det_one_add_psd {n : Type*} [Fintype n] [DecidableEq n] {M : Matrix n n ℂ}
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
lemma bq1_norm_det_le_add {n : Type*} [Fintype n] [DecidableEq n] {X D : Matrix n n ℂ}
    (hX : X.PosSemidef) (hD : D.PosSemidef) : ‖X.det‖ ≤ ‖(X + D).det‖ := by
  by_cases h0 : X.det = 0
  · rw [h0, norm_zero]; exact norm_nonneg _
  have hXd : X.PosDef := hX.posDef_iff_det_ne_zero.2 h0
  obtain ⟨E, hE⟩ := bq1_psd_eq_conjTranspose_mul_self hD
  have : Invertible X := Matrix.invertibleOfIsUnitDet _ (isUnit_iff_ne_zero.2 h0)
  have hfac : (X + D).det = X.det * (1 + E * X⁻¹ * Eᴴ).det := by
    have e1 : X + D = X * (1 + (X⁻¹ * Eᴴ) * E) := by
      rw [hE, mul_add, mul_one, ← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv X
        (isUnit_iff_ne_zero.2 h0), Matrix.one_mul]
    rw [e1, Matrix.det_mul, Matrix.det_one_add_mul_comm (X⁻¹ * Eᴴ) E, Matrix.mul_assoc]
  have hM : (E * X⁻¹ * Eᴴ).PosSemidef := hXd.inv.posSemidef.mul_mul_conjTranspose_same E
  rw [hfac, norm_mul]
  have := bq1_det_one_add_psd hM
  calc ‖X.det‖ = ‖X.det‖ * 1 := (mul_one _).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left this (norm_nonneg _)


/-- Si `P` est de déterminant nul dans un bloc positif, `Aᴴ` a un noyau non trivial. -/
lemma bq1_kernel_of_det_zero {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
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

lemma bq1_blocks_psd_eq {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    {P : Matrix m m ℂ} {A : Matrix m n ℂ} {B : Matrix n m ℂ} {Q : Matrix n n ℂ}
    (hz : (Matrix.fromBlocks P A B Q).PosSemidef) : B = Aᴴ := by
  have h := own_psd_blocks hz
  have h2 := congrArg Matrix.toBlocks₂₁ h
  rw [Matrix.toBlocks_fromBlocks₂₁] at h2
  rw [h2]
  simp [Matrix.toBlocks_fromBlocks₁₂]

lemma bq1_fromBlocks_det_zero {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    {P : Matrix m m ℂ} {A : Matrix m n ℂ} {Q : Matrix n n ℂ}
    (hz : (Matrix.fromBlocks P A Aᴴ Q).PosSemidef) (hP : P.det = 0) :
    (Matrix.fromBlocks P A Aᴴ Q).det = 0 := by
  obtain ⟨v, hv0, hv, hA⟩ := bq1_kernel_of_det_zero hz hP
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
theorem bq1_fischer_det {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    {z : Matrix (m ⊕ n) (m ⊕ n) ℂ} (h : z.PosSemidef) :
    ‖z.det‖ ≤ ‖z.toBlocks₁₁.det‖ * ‖z.toBlocks₂₂.det‖ := by
  have hB := own_psd_blocks h
  set P := z.toBlocks₁₁
  set A := z.toBlocks₁₂
  set Q := z.toBlocks₂₂
  rw [hB] at h
  by_cases hP : P.det = 0
  · have := bq1_fromBlocks_det_zero h hP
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
    have hmono := bq1_norm_det_le_add hS hR
    rw [sub_add_cancel] at hmono
    rw [hdet, norm_mul]
    exact mul_le_mul_of_nonneg_left hmono (norm_nonneg _)

/-- Cauchy--Schwarz pour les déterminants. -/
theorem bq1_norm_det_sq_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {P A B Q : Matrix ι ι ℂ} (h : (Matrix.fromBlocks P A B Q).PosSemidef) :
    ‖A.det‖ ^ 2 ≤ ‖P.det‖ * ‖Q.det‖ := by
  have hBA := bq1_blocks_psd_eq h
  subst hBA
  by_cases hP : P.det = 0
  · obtain ⟨v, hv0, -, hA⟩ := bq1_kernel_of_det_zero h hP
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
    have hmono := bq1_norm_det_le_add hR hS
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

theorem bq1_posSemidef_pairingMatrix {σ : J → ℂ ≃+* ℂ} : (pairingMatrix y σ).PosSemidef := by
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
lemma bq1_diag_norm_eq (σ : ℂ ≃+* ℂ) (φ : S.LevelForm H χ κ e) :
    ‖(pairingMatrix (fun _ : Unit => φ) (fun _ => σ)) () ()‖ = φ.normSqAt σ := by
  classical
  have hpsd : (pairingMatrix (fun _ : Unit => φ) (fun _ => σ)).PosSemidef :=
    bq1_posSemidef_pairingMatrix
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
theorem bq1_covolumeSq_le (hz : ∀ a, (z a).normSqAt σ ≤ Real.exp β) :
    covolumeSq z σ ≤ Real.exp (k * β) := by
  classical
  have hpsd : (pairingMatrix z fun _ => σ).PosSemidef := bq1_posSemidef_pairingMatrix
  have hhad := own_hadamard_det_inequality hpsd
  have hdiag : ∀ a : Fin k, ‖(pairingMatrix z fun _ => σ) a a‖ ≤ Real.exp β := fun a => by
    have := bq1_diag_norm_eq σ (z a)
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
theorem bq1_covolumeSq_elim_le (hz : ∀ a, (z a).normSqAt σ ≤ Real.exp β)
    (h : covolumeSq y σ ≤ Real.exp V) :
    covolumeSq (Sum.elim y z) σ ≤ Real.exp (V + k * β) := by
  classical
  have hpsd : (pairingMatrix (Sum.elim y z) fun _ => σ).PosSemidef := bq1_posSemidef_pairingMatrix
  have hf := bq1_fischer_det hpsd
  have h11 : (pairingMatrix (Sum.elim y z) fun _ => σ).toBlocks₁₁ = pairingMatrix y fun _ => σ :=
    Matrix.ext fun i j => rfl
  have h22 : (pairingMatrix (Sum.elim y z) fun _ => σ).toBlocks₂₂ = pairingMatrix z fun _ => σ :=
    Matrix.ext fun i j => rfl
  rw [h11, h22] at hf
  have hz' := bq1_covolumeSq_le hz
  have e1 : covolumeSq (Sum.elim y z) σ = ‖(pairingMatrix (Sum.elim y z) fun _ => σ).det‖ := rfl
  have e2 : covolumeSq y σ = ‖(pairingMatrix y fun _ => σ).det‖ := rfl
  have e3 : covolumeSq z σ = ‖(pairingMatrix z fun _ => σ).det‖ := rfl
  rw [e2] at h
  rw [e3] at hz'
  rw [e1, Real.exp_add]
  exact le_trans (by convert hf) (mul_le_mul h hz' (norm_nonneg _) (Real.exp_pos _).le)

/-- `σ` commute à `gramForm` : la matrice de Gram est entière. -/
lemma bq1_map_gramForm (σ : ℂ ≃+* ℂ) (ξ η : WeylIndex n κ → ℂ) :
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
lemma bq1_map_inner (σ : ℂ ≃+* ℂ) (φ φ' : S.LevelForm H χ κ e) :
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
  exact bq1_map_gramForm σ _ _

/-- Énoncé de `LevelForm.norm_map_det_gram_le`. -/
theorem bq1_norm_map_det_gram_le (h : ∀ σ, covolumeSq y σ ≤ Real.exp V) :
    ‖σ (Matrix.gram ℂ y).det‖ ≤ Real.exp V := by
  classical
  set σ' : ℂ ≃+* ℂ := (starRingAut.trans σ).trans starRingAut with hσ'
  set M : Matrix (J ⊕ J) (J ⊕ J) ℂ :=
    pairingMatrix (Sum.elim y y) (fun x => cond x.isLeft σ' σ) with hM
  have hpsd : M.PosSemidef := bq1_posSemidef_pairingMatrix
  have hfb : (Matrix.fromBlocks M.toBlocks₁₁ M.toBlocks₁₂ M.toBlocks₂₁ M.toBlocks₂₂).PosSemidef := by
    rw [Matrix.fromBlocks_toBlocks]; exact hpsd
  have hcs := bq1_norm_det_sq_le hfb
  have hP : M.toBlocks₁₁ = pairingMatrix y fun _ => σ' := Matrix.ext fun i j => rfl
  have hQ : M.toBlocks₂₂ = pairingMatrix y fun _ => σ := Matrix.ext fun i j => rfl
  have hA : M.toBlocks₁₂ = σ.toRingHom.mapMatrix (Matrix.gram ℂ y) := by
    ext i l
    show stdClassSum (levelOf _ H) (fun g ↦ gramForm (σ' ∘ y i g) (σ ∘ y l g)) = σ (inner ℂ (y i) (y l))
    exact (bq1_map_inner σ (y i) (y l)).symm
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

variable {P} {D : Data P} {n} {y : Fin n → _} {δ V} (i : LinearIndependent ℂ y) (hn :
  (1 - 4 / D.b ^ 2) * D.rowDim ≤ n) (I : D.IndexLe y δ) (hV : ∀ σ, covolumeSq (D.Θ 1 ∘ y) σ ≤ exp V)

include i hn I hV

/-- Énoncé de `Data.heightLe_volume_rows` (`New/Endgame/LongForms.lean`). -/
theorem bq1_heightLe_volume_rows {θ} (o : D.IsFitFamily θ) :
    HeightLe (V + 2 * δ + D.rowDim * D.b) fun ι ↦ D.𝔷 (θ ι) / D.𝔷 (1 : D.MFoldTwist) := by
  obtain ⟨⟨e, he, I⟩, γ, hγ, s⟩ := I, D.crude_rows
  choose k z ψ J c using own_exists_extend_basis_of_span_eq_top i ((s ▸ span_image
    (D.goodProjTranslate 1)).trans (by simp [range_smul, NeZero.ne, Module.End.one_eq_id]; rfl))
  choose ψ hψ ez using ψ
  have hα : ∀ σ : ℂ ≃+* ℂ, ‖σ (Matrix.gram ℂ (D.Θ 1 ∘ Sum.elim y z)).det‖ ≤
      Real.exp (V + k * (D.x ^ 99 + D.x₁ ^ 2 * D.b ^ 2)) := by
    intro σ
    refine bq1_norm_map_det_gram_le (fun σ => ?_)
    have e1 : (D.Θ 1 ∘ Sum.elim y z) = Sum.elim (D.Θ 1 ∘ y) (D.Θ 1 ∘ z) := by
      funext a; rcases a with a | a <;> rfl
    rw [e1]
    refine bq1_covolumeSq_elim_le (fun a => ?_) (hV σ)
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
  have key := bq1_one_determinant (o := (1 : D.MFoldTwist)) (θ := θ) D.Θ hu J hk hα hγ0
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
  exact bq1_HeightLe_le key hnum

end LongForms

end RHClosure
end BQ1copyBP5

/-! ## Chaîne : couche 3 propre -> limite locale -/

section BQ1main

open Finset LinearMap Real Submodule Module Data Parameters LevelPlaces.LevelForm
  DirichletCharacter Filter ZMod RHV3Lean

namespace RHClosure

/-- **BQ1-1.** Énoncé de `Data.exists_family_covolumeSq_le`, avec nos théorèmes A, B et Hadamard. -/
theorem bq1_exists_family_covolumeSq_le {P} (D : Data P) :
    ∃ n, ∃ y : Fin n → D.rows, LinearIndependent ℂ y ∧
      (1 - 4 / D.b ^ 2) * D.rowDim ≤ n ∧
      (∃ δ ≤ 5 * D.rowDim * Real.log (1 + D.b ^ 2) * D.budget, D.IndexLe y δ) ∧ ∀ σ,
      covolumeSq (D.Θ 1 ∘ y) σ ≤
        Real.exp (n * (D.mainHeight - D.m * D.remainder + D.logB * D.budget)) := by
  obtain ⟨q, q0, B, hB, ⟨S, hS, sp, size⟩, index⟩ := own_short_forms D
  obtain ⟨-, -, t, ht, big⟩ := own_enough_forms D
  set Y : Set D.rows := Set.image2 (fun s φ => B s φ) (t : Set D.G) S with hYdef
  obtain ⟨y, hy, -, i⟩ := exists_fun_fin_finrank_span_eq ℂ Y
  have hspan : (⨆ s ∈ t, (D.projectedPoincare s).range) = span ℂ Y := by
    simp [Y, ← Set.iUnion_image_left, span_iUnion₂, sp]
    simp [hB, range_smul, q0.ne']
  have big' : (1 - 4 / D.b ^ 2) * D.rowDim ≤ (Module.finrank ℂ (span ℂ Y) : ℝ) := by
    first
      | (rw [← hspan]; exact big)
      | (rw [hspan] at big; exact big)
  have hyY : ∀ j, y j ∈ Set.image2 (fun s φ => B s φ) (t : Set D.G) D.integralRamified :=
    fun j => Set.image2_subset_left hS (hy j)
  have hz : ∀ σ a, (D.Θ 1 (y a)).normSqAt σ ≤
      Real.exp (D.mainHeight - D.m * D.remainder + D.logB * D.budget) := by
    intro σ a
    obtain ⟨s, _, φ, hφ, e⟩ := hy a
    have e' : B s φ = y a := e
    have h1 := size φ hφ s σ
    rw [e'] at h1
    exact h1
  refine ⟨_, y, i, big', ⟨(t.card : ℝ) * Module.finrank ℂ D.Column * D.budget, ?_, ?_⟩, ?_⟩
  · exact mul_le_mul_of_nonneg_right ht (own_hasLogBound_pos D).le
  · exact index t _ y hyY
  · intro σ
    exact bq1_covolumeSq_le (z := D.Θ 1 ∘ y) (σ := σ) (hz σ)

/-- **BQ1-2.** Énoncé de `Data.integral_forms_long`, avec nos quatre entrées. -/
theorem bq1_integral_forms_long {P} {D : Data P} {n : ℕ} {y : Fin n → D.rows} {δ V : ℝ}
    (i : LinearIndependent ℂ y) (hn : (1 - 4 / D.b ^ 2) * D.rowDim ≤ n) (I : D.IndexLe y δ)
    (hV : ∀ σ, covolumeSq (D.Θ 1 ∘ y) σ ≤ exp V) :
    D.rowDim * (D.mainHeight - 3 * (D.logB * D.budget)) ≤ V + 2 * δ := by
  obtain ⟨θ, o⟩ := own_exists_isFitFamily D
  obtain ⟨c, _, Z⟩ := own_volume_iota_eq_prod_liftVolume D
  have h1 := bq1_heightLe_volume_rows i hn I hV o
  have h2 := own_heightLe_volume_ratio_sq o
  have e1 : ∀ ι, (D.𝔷 (θ ι) / D.𝔷 (1 : D.MFoldTwist)) ^ 2 *
      (D.𝔷 (1 : D.MFoldTwist) ^ 2 / D.𝔷 (θ ι) ^ 2) = 1 := by
    intro ι
    have a := (Z (θ ι)).1
    have b := (Z (1 : D.MFoldTwist)).1
    field_simp
  have h3 := own_HeightLe_mul_clean (own_HeightLe_pow_clean h1 2) h2
  have h4 : HeightLe ((2 : ℕ) * (V + 2 * δ + D.rowDim * D.b) +
      2 * D.rowDim * (2 * (D.logB * D.budget) - D.mainHeight)) (1 : PrimePadicIso → ℂ) := by
    refine own_HeightLe_mono_clean h3 le_rfl (fun ι => le_of_eq ?_)
    first
      | (simp only [Pi.mul_apply, Pi.pow_apply, Pi.one_apply]; rw [e1 ι]; simp)
      | (simp [Pi.mul_apply, Pi.pow_apply, e1 ι])
  have h5 : 0 ≤ ((2 : ℕ) : ℝ) * (V + 2 * δ + D.rowDim * D.b) +
      2 * D.rowDim * (2 * (D.logB * D.budget) - D.mainHeight) := own_HeightLe_nonneg_clean h4
  have h6 : 0 ≤ 2 * (V + 2 * δ + D.rowDim * D.b) +
      2 * D.rowDim * (2 * (D.logB * D.budget) - D.mainHeight) := by
    first | exact_mod_cast h5 | (push_cast at h5; linarith)
  have hb : D.b ≤ D.logB * D.budget := own_le_of_hasLogBound D
  have hd : (D.rowDim : ℝ) * D.b ≤ D.rowDim * (D.logB * D.budget) :=
    mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg _)
  linarith

/-- **BQ1-3.** Énoncé de `Data.finrank_rows_ne_zero`, depuis `StepBP2`. -/
theorem bq1_finrank_rows_ne_zero {P} (D : Data P) : finrank ℂ D.rows ≠ 0 :=
  own_finrank_rows_ne_zero_BP2 (D := D)

/-- **BQ1-4.** Énoncé de `star_inequality`. -/
theorem bq1_star_inequality {P} {D : Data P} : D.m * D.remainder ≤ D.logB ^ 2 * D.budget := by
  obtain ⟨n, y, i, big, ⟨δ, index, I⟩, short⟩ := bq1_exists_family_covolumeSq_le D
  have d0 : (0 : ℝ) < D.rowDim := mod_cast (bq1_finrank_rows_ne_zero D).pos
  have hL : 0 < D.logB * D.budget := own_hasLogBound_pos D
  have hbpos : 0 < D.b := own_hasLogBound_pos D
  have hxpos : 0 < D.x := own_hasLogBound_pos D
  have hm0 : (0 : ℝ) ≤ (D.m : ℝ) := Nat.cast_nonneg _
  have hnd : (n : ℝ) ≤ D.rowDim := by
    exact_mod_cast Fintype.card_fin n ▸ i.fintype_card_le_finrank
  have long : (D.rowDim : ℝ) * (D.mainHeight - 3 * (D.logB * D.budget)) ≤
      n * (D.mainHeight - D.m * D.remainder + D.logB * D.budget) + 2 * δ :=
    bq1_integral_forms_long i big I short
  have hcr := own_abs_mainHeight_add_remainder_le' D
  have crude : -(D.mainHeight - D.m * D.remainder + D.logB * D.budget) ≤ D.b ^ 2 * D.x ^ 99 := by
    have h1 : -D.mainHeight ≤ |D.mainHeight| := neg_le_abs _
    have h2 : (D.m : ℝ) * D.remainder ≤ D.m * |D.remainder| :=
      mul_le_mul_of_nonneg_left (le_abs_self _) hm0
    linarith
  have hdn : (D.rowDim : ℝ) - n ≤ 4 / D.b ^ 2 * D.rowDim := by linarith [big]
  have hB0 : 0 ≤ D.b ^ 2 * D.x ^ 99 := mul_nonneg (sq_nonneg _) (pow_nonneg hxpos.le 99)
  have e2 : ((D.rowDim : ℝ) - n) * -(D.mainHeight - D.m * D.remainder + D.logB * D.budget) ≤
      ((D.rowDim : ℝ) - n) * (D.b ^ 2 * D.x ^ 99) :=
    mul_le_mul_of_nonneg_left crude (sub_nonneg.2 hnd)
  have e3 : ((D.rowDim : ℝ) - n) * (D.b ^ 2 * D.x ^ 99) ≤
      4 / D.b ^ 2 * D.rowDim * (D.b ^ 2 * D.x ^ 99) :=
    mul_le_mul_of_nonneg_right hdn hB0
  have e4 : 4 / D.b ^ 2 * (D.rowDim : ℝ) * (D.b ^ 2 * D.x ^ 99) = 4 * D.rowDim * D.x ^ 99 := by
    field_simp
  have e5 : 2 * δ ≤ 2 * (5 * (D.rowDim : ℝ) * Real.log (1 + D.b ^ 2) * D.budget) := by linarith
  have both : (D.rowDim : ℝ) * (D.mainHeight - 3 * (D.logB * D.budget)) ≤
      D.rowDim * (D.mainHeight - D.m * D.remainder + D.logB * D.budget + 4 * D.x ^ 99 +
        10 * Real.log (1 + D.b ^ 2) * D.budget) := by
    have split : (n : ℝ) * (D.mainHeight - D.m * D.remainder + D.logB * D.budget) =
        D.rowDim * (D.mainHeight - D.m * D.remainder + D.logB * D.budget) +
        ((D.rowDim : ℝ) - n) * -(D.mainHeight - D.m * D.remainder + D.logB * D.budget) := by ring
    nlinarith [long, e2, e3, e4, e5, split]
  calc (D.m : ℝ) * D.remainder
      ≤ 4 * (D.logB * D.budget) + 4 * D.x ^ 99 + 10 * Real.log (1 + D.b ^ 2) * D.budget := by
        linarith [le_of_mul_le_mul_left both d0]
    _ ≤ _ := own_le_of_hasLogBound D

/-- Chaîne à deux échelles (énoncé d'AY1) avec `bq1_star_inequality`. -/
theorem bq1_two_scale_chain_core (P : Parameters) {ε : ℝ} (h : 0 < ε / 6 ∧ ε < 1 / 100) :
    ∀ᶠ x in atTop, ∃ D : Data P, D.x = x ∧
      D.logX₁ ∈ Set.Icc (1e6 * Real.log x) ((1e6 * Real.log x) ^ 2) ∧
      primeError P.d P.N₀ D.x₁ - towerDeg D.s / #D.thick * primeError P.d 1 D.x₁
        ≤ Real.exp (-(1e6 * Real.log x)) ∧
      D.remainder = D.a * (#D.thick * (primeError P.d P.N₀ D.x - primeError P.d P.N₀ D.x₁)
        + #D.tops * primeError P.d 1 D.x₁) ∧
      D.m * D.remainder ≤ D.logB ^ 2 * D.budget ∧
      Real.log (Real.log D.b) = ε * Real.log x ∧ towerDeg D.s / Real.log D.b ≤ #D.thick := by
  have W0 : ∀ᶠ t : ℝ in atTop, ∀ X ∈ Set.Icc (0 : ℝ) t.exp, ∃ u ∈ Set.Icc t (t ^ 2),
      (fun v : ℝ ↦ primeError P.d P.N₀ v.exp) u - X * (fun v : ℝ ↦ primeError P.d 1 v.exp) u ≤ (-t).exp :=
    own_window P.d P.N₀ 1 PrimeSevenModEight.mod_eight (P.coprime_N₁_d 0).coprime_mul_right
      P.d.coprime_one_left
  filter_upwards [h.elim (exists_data P), tendsto_log_atTop.const_mul_atTop (r := 1e6) (by bound)
    W0] with x ⟨D, hx, hl1, l, e, H'⟩ W
  subst x
  simp only [log_exp, Set.mem_preimage, ← exp_mul] at hl1 l e H'
  try simp only [log_exp, Set.mem_preimage, ← exp_mul] at W
  obtain := D.hasLogLower_of_le H', D.scale
  obtain ⟨u, ⟨a, b⟩, w⟩ := W (towerDeg D.s / #D.thick) ⟨by bound, own_le_of_hasLogBound D⟩
  let D' := {D with logX₁ := u, scale := by grw [b, l] <;> grind}
  have hlx : Real.log D.x = D.logX := Real.log_exp _
  have a' : 1e6 * Real.log D.x ≤ u := by rw [hlx]; exact a
  have b' : u ≤ (1e6 * Real.log D.x) ^ 2 := by rw [hlx]; exact b
  have w' : primeError P.d P.N₀ (Real.exp u) - towerDeg D.s / #D.thick * primeError P.d 1 (Real.exp u)
      ≤ Real.exp (-(1e6 * Real.log D.x)) := by
    rw [hlx]; exact w
  have hb : Real.log D'.b = D.logB := Real.log_exp _
  refine ⟨D', rfl, ⟨a', b'⟩, w', own_remainder_eq D', bq1_star_inequality, ?_, ?_⟩
  · rw [hb, hlx]; exact e
  · rw [hb]; exact H'

/-- **BQ1-5a.** Énoncé de `ceiling_by_own_star`-AY2 (BN3). -/
theorem bq1_ceiling (P : Parameters) {ε : ℝ} (h : 0 < ε / 6 ∧ ε < 1 / 100) :
    ∀ᶠ x in atTop, primeError P.d P.N₀ x ≤ x ^ (8 * ε + 2⁻¹ - 1) := by
  have hε : 0 < ε := by linarith [h.1]
  filter_upwards [bq1_two_scale_chain_core P h,
    exponent_closing (φ := ((Nat.totient P.N₀ : ℕ) : ℝ)) (Nat.cast_nonneg (Nat.totient P.N₀)) hε,
    eventually_gt_atTop (1 : ℝ)] with x hD hcl hx1
  obtain ⟨D, hx, _, hw, hrem, hstar, hlog, hT⟩ := hD
  have hx0 : 0 < x := by linarith
  have hb : Real.log D.b = D.logB := Real.log_exp _
  rw [hb] at hlog hT
  have hL : 0 < D.logB := own_hasLogBound_pos D
  have ha : (0 : ℝ) < (D.a : ℝ) := own_hasLogBound_pos D
  have hSn : 0 < towerDeg D.s := Nat.pos_of_ne_zero (NeZero.ne _)
  have hS : (0 : ℝ) < (towerDeg D.s : ℝ) := by exact_mod_cast hSn
  have hTpos : (0 : ℝ) < (#D.thick : ℝ) := by
    have h1 : (0 : ℝ) < (towerDeg D.s : ℝ) / D.logB := div_pos hS hL
    linarith
  have hr : 0 < Real.sqrt x := Real.sqrt_pos.2 hx0
  have hxe : x = Real.exp D.logX := hx.symm
  have hsq : Real.exp (D.logX / 2) = Real.sqrt x := by
    rw [hxe]; exact Real.exp_half _
  have hrm : Real.sqrt x ≤ (D.m : ℝ) := by
    rw [← hsq]; exact D.m_mem.1
  have hm : (0 : ℝ) < (D.m : ℝ) := lt_of_lt_of_le hr hrm
  have hf : D.f = towerDeg D.s * Nat.totient P.N₀ := P.card_infinitePlace_E D.s
  have hbud : D.budget = (Nat.totient P.N₀ : ℝ) * (towerDeg D.s : ℝ) * (D.a : ℝ) * D.logB ^ 3 := by
    first
      | (show (D.f : ℝ) * (D.a : ℝ) * D.logB ^ 3 = _; rw [hf]; push_cast; ring)
      | (unfold Data.budget; rw [hf]; push_cast; ring)
  have hstar' : (D.m : ℝ) * D.remainder ≤
      D.logB ^ 2 * ((Nat.totient P.N₀ : ℝ) * (towerDeg D.s : ℝ) * (D.a : ℝ) * D.logB ^ 3) := by
    have := hstar
    rw [hbud] at this
    exact this
  have htops : (#D.tops : ℕ) = towerDeg D.s := by
    first
      | (simp [Data.tops, Parameters.card_placeClass_eq])
      | exact Parameters.card_placeClass_eq _ _ _
      | exact P.card_placeClass_eq _ _
  rw [hx, htops] at hrem
  have key := two_scale_ceiling (a := (D.a : ℝ)) (T := (#D.thick : ℝ)) (S := (towerDeg D.s : ℝ))
    (R₀ := primeError P.d P.N₀ x) (R₁ := primeError P.d P.N₀ D.x₁) (Q := primeError P.d 1 D.x₁)
    (rem := D.remainder) (m := (D.m : ℝ)) (δ := Real.exp (-(1e6 * Real.log x)))
    (φ := (Nat.totient P.N₀ : ℝ)) (L := D.logB) (r := Real.sqrt x)
    (ha := ha) (hT := hTpos) (hS := hS) (hφ := Nat.cast_nonneg _) (hL := hL) (hm := hm) (hr := hr)
    (hrm := hrm) (hTS := hT) (h := hrem) (hB := hstar') (hδ := hw)
  have hLx : D.logB = x ^ ε := by
    rw [Real.rpow_def_of_pos hx0, mul_comm, ← hlog]
    exact (Real.exp_log hL).symm
  have hδ : Real.exp (-(1e6 * Real.log x)) = x ^ (-(1e6 : ℝ)) := by
    rw [Real.rpow_def_of_pos hx0]
    first
      | (congr 1; ring)
      | ring_nf
  rw [hLx, hδ] at key
  exact key.trans hcl

/-- Plafond local à toute rencontre (énoncé d'AF4). -/
theorem bq1_local_ceiling_at_every_meeting (q : ℕ) [NeZero q] {ε : ℝ}
    (hε : 0 < ε / 6 ∧ ε < 1 / 100) (d : Nat.Primes) (hd : InClass q d) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ,
      primeError (classParameters q d hd).d (classParameters q d hd).N₀ (meetingScale n)
        ≤ C * meetingScale n ^ (8 * ε + 2⁻¹ - 1) := by
  obtain ⟨C, hC, h⟩ := ceiling_everywhere_with_constant (classParameters q d hd).d
    (classParameters q d hd).N₀ (bq1_ceiling (classParameters q d hd) hε)
  exact ⟨C, hC, fun n => h _ (one_le_meetingScale n)⟩

/-- **BQ1-5b.** Énoncé d'AF5 (BN5). -/
theorem bq1_local_ceiling_at_offCarrier_junction (q : ℕ) [NeZero q] {ε : ℝ}
    (hε : 0 < ε / 6 ∧ ε < 1 / 100) (d : Nat.Primes) (hd : InClass q d) :
    ∃ C : ℝ, 0 < C ∧ ∀ K : RHV6Fresh.OffCarrier,
      primeError (classParameters q d hd).d (classParameters q d hd).N₀
          ((fnPrimeAtRank (K.n + 1) : ℕ) : ℝ)
        ≤ C * ((fnPrimeAtRank (K.n + 1) : ℕ) : ℝ) ^ (8 * ε + 2⁻¹ - 1) := by
  obtain ⟨C, hC, h⟩ := bq1_local_ceiling_at_every_meeting q hε d hd
  first
    | exact ⟨C, hC, fun K => h K.n⟩
    | exact ⟨C, hC, fun K => by simpa [meetingScale] using h K.n⟩

end RHClosure

end BQ1main

/-! ## Contrôles : énoncés identiques -/
section BQ1statements
open Data
example : (type_of% @RHClosure.bq1_exists_family_covolumeSq_le) = (type_of% @Data.exists_family_covolumeSq_le) := rfl
example : (type_of% @RHClosure.bq1_integral_forms_long) = (type_of% @Data.integral_forms_long) := rfl
example : (type_of% @RHClosure.bq1_finrank_rows_ne_zero) = (type_of% @Data.finrank_rows_ne_zero) := rfl
example : (type_of% @RHClosure.bq1_star_inequality) = (type_of% @star_inequality) := rfl
example : (type_of% @RHClosure.bq1_ceiling) = (type_of% @RHClosure.ceiling_by_own_star_layer2) := rfl
example : (type_of% @RHClosure.bq1_local_ceiling_at_offCarrier_junction) =
    (type_of% @RHClosure.local_ceiling_at_offCarrier_junction_layer2) := rfl
end BQ1statements

/-! ## Contrôles : constantes évitées -/
assert_avoids RHClosure.bq1_star_inequality : star_inequality Data.exists_family_covolumeSq_le Data.integral_forms_long Data.abs_mainHeight_add_remainder_le eventually_primeError_le_rpow New.grh riemannHypothesis
assert_avoids RHClosure.bq1_local_ceiling_at_offCarrier_junction : star_inequality Data.exists_family_covolumeSq_le Data.integral_forms_long Data.abs_mainHeight_add_remainder_le eventually_primeError_le_rpow New.grh riemannHypothesis Data.short_forms Data.enough_forms exists_isFitFamily Data.heightLe_volume_rows Data.heightLe_volume_ratio_sq HeightLe.nonneg one_determinant hadamard_det_inequality Data.sum_allowedLoss_mul_log_le exists_few_translates

#print axioms RHClosure.bq1_star_inequality
#print axioms RHClosure.bq1_local_ceiling_at_offCarrier_junction

audit_external RHClosure.bq1_star_inequality
audit_external RHClosure.bq1_local_ceiling_at_offCarrier_junction

/-! ## Mesure (essai, fichier scratch supprimé) : originaux de couche 2/3 encore dans la clôture de
`bq1_local_ceiling_at_offCarrier_junction` (`assert_avoids` un par un, puis `trace_external`)

| constante externe                      | évitée ? | entre par |
|----------------------------------------|----------|-----------|
| Data.finrank_rows_ne_zero              | non | `own_enough_forms` (StepBP1) via `bq1_exists_family_covolumeSq_le` |
| Data.le_of_hasLogBound                 | non | `own_remainder_eq` (StepAX) via `bq1_two_scale_chain_core` |
| Data.volume_iota_eq_prod_liftVolume    | non | `own_heightLe_volume_ratio_sq` (StepBP4) via `bq1_integral_forms_long` |
| Data.ramifiedColumns_fill_rows         | non | `own_enough_forms` (StepBP1) via `bq1_exists_family_covolumeSq_le` |
| HeightLe.mul                           | non | `own_volume_iota_eq_prod_liftVolume` (StepBP7) -> `Data.CostsSquares.mul` |
| HeightLe.pow                           | non | `own_heightLe_volume_ratio_sq` (StepBP4) -> `Data.heightLe_liftVolume_ratio` |
| HeightLe.mono                          | non | `own_volume_iota_eq_prod_liftVolume` (StepBP7) -> `Data.CostsSquares.mul` |
| Data.short_forms, Data.enough_forms, exists_isFitFamily, Data.heightLe_volume_rows,
  Data.heightLe_volume_ratio_sq, HeightLe.nonneg, one_determinant, hadamard_det_inequality,
  Data.sum_allowedLoss_mul_log_le, exists_few_translates | oui | (asserts ci-dessus) |
Évitées aussi : star_inequality, Data.exists_family_covolumeSq_le, Data.integral_forms_long,
Data.abs_mainHeight_add_remainder_le, eventually_primeError_le_rpow, New.grh, riemannHypothesis. -/
