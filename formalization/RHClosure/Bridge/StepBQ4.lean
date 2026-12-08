import Bridge.StepAK
import Bridge.StepBP1
import New.Filling.Moments
import New.Trace.BadShare

/-!
# E516 (BQ4) : `Fits.exists_translate_finrank_comap_le` par notre propre dérivation
-/

attribute [-instance] complexPlace instSecondCountableTopologyComplex_lib instContinuousAddComplex_lib
  instValuativeArcComplex
attribute [-instance] IsAICLocal.toIsDomain instIsAICLocal instIsAICOfIsAlgClosed
attribute [-instance] instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_lib

set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3

namespace RHClosure
section Linear
open Module InnerProductSpace Finset EuclideanSpace Complex Matrix WithLp Fintype AddChar Submodule
  OrthonormalBasis LinearMap


variable {H n m : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [Fintype n] [Fintype m]

theorem bq4_inner_dyadSum {l : Type*} [Fintype l] (b : OrthonormalBasis m ℂ H) (v : n → H) (w : l → H) :
    inner ℂ (dyadSum b v) (dyadSum b w) = ∑ x, ∑ y, ((‖inner ℂ (w y) (v x)‖ ^ 2 : ℝ) : ℂ) := by
  unfold dyadSum
  rw [sum_inner]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [inner_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [TensorProduct.inner_tmul]
  have h1 : inner ℂ (toLp 2 (fun j => inner ℂ (v x) (b j))) (toLp 2 (fun j => inner ℂ (w y) (b j)))
      = inner ℂ (w y) (v x) := by
    have := b.sum_inner_mul_inner (w y) (v x)
    rw [← this]
    simp only [PiLp.inner_apply, RCLike.inner_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [inner_conj_symm]
  rw [h1, ← inner_conj_symm (v x) (w y)]
  rw [Complex.mul_conj']; push_cast; rfl

/-- Inégalité de Bessel–Hilbert–Schmidt : une famille orthonormale ne voit pas plus que la base canonique. -/
theorem bq4_sum_sq_le_of_orthonormal {ι : Type*} [Fintype ι] [FiniteDimensional ℂ H]
    {u : ι → EuclideanSpace ℂ n} (hu : Orthonormal ℂ u) (M : EuclideanSpace ℂ n →ₗ[ℂ] H) :
    ∑ j, ‖M (u j)‖ ^ 2 ≤ ∑ x, ‖M (EuclideanSpace.single x 1)‖ ^ 2 := by
  classical
  let bH : OrthonormalBasis (Fin (finrank ℂ H)) ℂ H := stdOrthonormalBasis ℂ H
  -- étape 1 : parseval côté H
  have h1 : ∀ j, ‖M (u j)‖ ^ 2 = ∑ y, ‖inner ℂ (M.adjoint (bH y)) (u j)‖ ^ 2 := by
    intro j
    rw [← bH.sum_sq_norm_inner_right (M (u j))]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [LinearMap.adjoint_inner_left]
  -- étape 2 : Bessel pour chaque y
  have h2 : ∀ y, ∑ j, ‖inner ℂ (M.adjoint (bH y)) (u j)‖ ^ 2 ≤ ‖M.adjoint (bH y)‖ ^ 2 := by
    intro y
    have := hu.sum_inner_products_le (x := M.adjoint (bH y)) (s := Finset.univ)
    simpa only [← inner_conj_symm (M.adjoint (bH y)), RCLike.norm_conj] using this
  -- étape 3 : parseval côté EuclideanSpace
  have h3 : ∀ y, ‖M.adjoint (bH y)‖ ^ 2 = ∑ x, ‖inner ℂ (M (EuclideanSpace.single x 1)) (bH y)‖ ^ 2 := by
    intro y
    rw [← (EuclideanSpace.basisFun n ℂ).sum_sq_norm_inner_left (M.adjoint (bH y))]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [EuclideanSpace.basisFun_apply, LinearMap.adjoint_inner_left, norm_inner_symm]
  calc ∑ j, ‖M (u j)‖ ^ 2 = ∑ j, ∑ y, ‖inner ℂ (M.adjoint (bH y)) (u j)‖ ^ 2 :=
        Finset.sum_congr rfl fun j _ => h1 j
    _ = ∑ y, ∑ j, ‖inner ℂ (M.adjoint (bH y)) (u j)‖ ^ 2 := Finset.sum_comm
    _ ≤ ∑ y, ‖M.adjoint (bH y)‖ ^ 2 := Finset.sum_le_sum fun y _ => h2 y
    _ = ∑ y, ∑ x, ‖inner ℂ (M (EuclideanSpace.single x 1)) (bH y)‖ ^ 2 :=
        Finset.sum_congr rfl fun y _ => h3 y
    _ = ∑ x, ∑ y, ‖inner ℂ (M (EuclideanSpace.single x 1)) (bH y)‖ ^ 2 := Finset.sum_comm
    _ = ∑ x, ‖M (EuclideanSpace.single x 1)‖ ^ 2 := by
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [bH.sum_sq_norm_inner_left]


/-- Trace contre sous-espace : `∑_j re ⟨u_j, S u_j⟩ ≤ ∑_x ‖S e_x‖` pour une base orthonormée `u` de `U`. -/
theorem bq4_trace_le (U : Submodule ℂ (EuclideanSpace ℂ n)) (S : EuclideanSpace ℂ n →ₗ[ℂ] EuclideanSpace ℂ n) :
    ∑ j, (inner ℂ ((stdOrthonormalBasis ℂ U j : U) : EuclideanSpace ℂ n)
      (S ((stdOrthonormalBasis ℂ U j : U) : EuclideanSpace ℂ n))).re
      ≤ ∑ x, ‖S (EuclideanSpace.single x 1)‖ := by
  classical
  set u := stdOrthonormalBasis ℂ U with hu
  let π := U.starProjection
  have hπ : ∀ v, π v = ∑ j, inner ℂ ((u j : U) : EuclideanSpace ℂ n) v • ((u j : U) : EuclideanSpace ℂ n) := by
    intro v
    have := congrArg (fun f => f v) (OrthonormalBasis.starProjection_eq_sum_rankOne u)
    simpa [π] using this
  have hS : ∀ v : EuclideanSpace ℂ n, S v = ∑ x, inner ℂ (EuclideanSpace.single x (1:ℂ)) v •
      S (EuclideanSpace.single x 1) := by
    intro v
    have h := (EuclideanSpace.basisFun n ℂ).sum_repr' v
    simp only [EuclideanSpace.basisFun_apply] at h
    conv_lhs => rw [← h]
    rw [map_sum]
    exact Finset.sum_congr rfl fun x _ => by rw [map_smul]
  have key : ∀ j, inner ℂ ((u j : U) : EuclideanSpace ℂ n) (S ((u j : U) : EuclideanSpace ℂ n))
      = ∑ x, inner ℂ (EuclideanSpace.single x (1:ℂ)) ((u j : U) : EuclideanSpace ℂ n) *
        inner ℂ ((u j : U) : EuclideanSpace ℂ n) (S (EuclideanSpace.single x 1)) := by
    intro j
    rw [hS ((u j : U) : EuclideanSpace ℂ n), inner_sum]
    exact Finset.sum_congr rfl fun x _ => by rw [inner_smul_right]
  have key2 : ∀ x, inner ℂ (π (EuclideanSpace.single x 1)) (S (EuclideanSpace.single x 1))
      = ∑ j, inner ℂ (EuclideanSpace.single x (1:ℂ)) ((u j : U) : EuclideanSpace ℂ n) *
        inner ℂ ((u j : U) : EuclideanSpace ℂ n) (S (EuclideanSpace.single x 1)) := by
    intro x
    rw [hπ, sum_inner]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [inner_smul_left, ← inner_conj_symm (EuclideanSpace.single x (1:ℂ))]
  have hsum : ∑ j, (inner ℂ ((u j : U) : EuclideanSpace ℂ n) (S ((u j : U) : EuclideanSpace ℂ n)))
      = ∑ x, inner ℂ (π (EuclideanSpace.single x 1)) (S (EuclideanSpace.single x 1)) := by
    simp_rw [key, key2]
    exact Finset.sum_comm
  have hre : ∑ j, (inner ℂ ((u j : U) : EuclideanSpace ℂ n) (S ((u j : U) : EuclideanSpace ℂ n))).re
      = (∑ x, inner ℂ (π (EuclideanSpace.single x 1)) (S (EuclideanSpace.single x 1))).re := by
    rw [← hsum, Complex.re_sum]
  rw [hre, Complex.re_sum]
  refine Finset.sum_le_sum fun x _ => ?_
  calc (inner ℂ (π (EuclideanSpace.single x 1)) (S (EuclideanSpace.single x 1))).re
      ≤ ‖inner ℂ (π (EuclideanSpace.single x (1:ℂ))) (S (EuclideanSpace.single x 1))‖ :=
        Complex.re_le_norm _
    _ ≤ ‖π (EuclideanSpace.single x (1:ℂ))‖ * ‖S (EuclideanSpace.single x 1)‖ := norm_inner_le_norm _ _
    _ ≤ 1 * ‖S (EuclideanSpace.single x 1)‖ := by
        gcongr
        calc ‖π (EuclideanSpace.single x (1:ℂ))‖ ≤ ‖(EuclideanSpace.single x (1:ℂ))‖ :=
              U.norm_starProjection_apply_le _
          _ = 1 := by simp
    _ = ‖S (EuclideanSpace.single x 1)‖ := one_mul _


theorem bq4_sum_sq_inner_basis_eq (A : Submodule ℂ H) [FiniteDimensional ℂ H] (v : H) :
    ∑ y, ‖inner ℂ ((stdOrthonormalBasis ℂ A y : A) : H) v‖ ^ 2 = ‖A.starProjection v‖ ^ 2 := by
  have h1 : ∀ y, inner ℂ ((stdOrthonormalBasis ℂ A y : A) : H) v
      = inner ℂ (stdOrthonormalBasis ℂ A y) (A.orthogonalProjectionOnto v) := fun y =>
    (Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left _ v).symm
  simp_rw [h1]
  rw [(stdOrthonormalBasis ℂ A).sum_sq_norm_inner_right, Submodule.starProjection_apply,
    norm_coe]


theorem bq4_finrank_sub_le_re_inner_dyadSum [FiniteDimensional ℂ H] (b : OrthonormalBasis m ℂ H)
    (P : EuclideanSpace ℂ n →ₗ[ℂ] H) (R : Module.End ℂ H) (U : Submodule ℂ (EuclideanSpace ℂ n))
    (A : Submodule ℂ H) {ε : ℝ}
    (k : ∑ x, ‖(P.adjoint ∘ₗ P - 1) (EuclideanSpace.single x 1)‖ ≤ ε)
    (h : ∀ v ∈ U, P v - R (P v) ∈ A) :
    finrank ℂ U - ε - ∑ x, ‖R (P (EuclideanSpace.single x 1))‖ ^ 2 ≤
      (inner ℂ (dyadSum b (fun x => P (EuclideanSpace.single x 1)))
        (dyadSum b (fun y => ((stdOrthonormalBasis ℂ A y : A) : H)))).re := by
  classical
  set u := stdOrthonormalBasis ℂ U with hu
  have hon : Orthonormal ℂ (fun j => ((u j : U) : EuclideanSpace ℂ n)) :=
    (Submodule.subtypeₗᵢ U).orthonormal_comp_iff.mpr u.orthonormal
  -- (a) dimension comme somme de normes
  have ha : ∑ j, ‖((u j : U) : EuclideanSpace ℂ n)‖ ^ 2 = finrank ℂ U := by
    simp only [hon.1, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  -- (b) identité de Gram sur chaque vecteur
  have hb : ∀ j, ‖((u j : U) : EuclideanSpace ℂ n)‖ ^ 2 = ‖P ((u j : U) : EuclideanSpace ℂ n)‖ ^ 2 +
      (inner ℂ ((u j : U) : EuclideanSpace ℂ n) ((1 - P.adjoint ∘ₗ P) ((u j : U) : EuclideanSpace ℂ n))).re := by
    intro j
    set v : EuclideanSpace ℂ n := ((u j : U) : EuclideanSpace ℂ n)
    have e1 : ‖P v‖ ^ 2 = (inner ℂ v (P.adjoint (P v))).re := by
      rw [LinearMap.adjoint_inner_right, @norm_sq_eq_re_inner ℂ]; rfl
    have e2 : ‖v‖ ^ 2 = (inner ℂ v v).re := by rw [@norm_sq_eq_re_inner ℂ]; rfl
    simp only [LinearMap.sub_apply, Module.End.one_apply, LinearMap.comp_apply, inner_sub_right,
      Complex.sub_re]
    linarith
  -- (c) découpage de la norme sur A et sur le reste
  have hc : ∀ j, ‖P ((u j : U) : EuclideanSpace ℂ n)‖ ^ 2 ≤
      ‖A.starProjection (P ((u j : U) : EuclideanSpace ℂ n))‖ ^ 2 +
      ‖R (P ((u j : U) : EuclideanSpace ℂ n))‖ ^ 2 := by
    intro j
    set z := P ((u j : U) : EuclideanSpace ℂ n)
    have hz : z - R z ∈ A := h _ (u j).2
    have h0 : Aᗮ.starProjection (z - R z) = 0 := by
      have := A.starProjection_add_starProjection_orthogonal (z - R z)
      rw [Submodule.starProjection_eq_self_iff.mpr hz] at this
      exact add_eq_left.mp this
    have h1 : Aᗮ.starProjection z = Aᗮ.starProjection (R z) := by
      have := map_sub Aᗮ.starProjection z (R z)
      rw [h0] at this
      exact sub_eq_zero.mp this.symm
    have h2 := Submodule.norm_sq_eq_add_norm_sq_starProjection z A
    have h3 : ‖Aᗮ.starProjection (R z)‖ ≤ ‖R z‖ := Aᗮ.norm_starProjection_apply_le _
    rw [h2, h1]
    gcongr
  -- (d) deux inégalités de Bessel–Hilbert–Schmidt
  have hd1 := bq4_sum_sq_le_of_orthonormal hon ((A.starProjection : H →ₗ[ℂ] H) ∘ₗ P)
  have hd2 := bq4_sum_sq_le_of_orthonormal hon ((R : H →ₗ[ℂ] H) ∘ₗ P)
  simp only [LinearMap.comp_apply, ContinuousLinearMap.coe_coe] at hd1 hd2
  -- (e) lecture du membre de droite
  have he : (inner ℂ (dyadSum b (fun x => P (EuclideanSpace.single x 1)))
        (dyadSum b (fun y => ((stdOrthonormalBasis ℂ A y : A) : H)))).re =
      ∑ x, ‖A.starProjection (P (EuclideanSpace.single x 1))‖ ^ 2 := by
    rw [bq4_inner_dyadSum, Complex.re_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Complex.re_sum]
    exact (Finset.sum_congr rfl fun y _ => Complex.ofReal_re _).trans
      (bq4_sum_sq_inner_basis_eq A _)
  -- (f) assemblage
  have hf : ∑ j, (inner ℂ ((u j : U) : EuclideanSpace ℂ n)
      ((1 - P.adjoint ∘ₗ P) ((u j : U) : EuclideanSpace ℂ n))).re ≤ ε := by
    refine (bq4_trace_le U (1 - P.adjoint ∘ₗ P)).trans (le_trans (le_of_eq ?_) k)
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [LinearMap.sub_apply]
    rw [norm_sub_rev]
  have hsum := Finset.sum_congr rfl (fun j (_ : j ∈ Finset.univ) => hb j)
  rw [ha, Finset.sum_add_distrib] at hsum
  rw [he]
  have hc' := Finset.sum_le_sum (fun j (_ : j ∈ Finset.univ) => hc j)
  rw [Finset.sum_add_distrib] at hc'
  linarith


section Averaging
variable {G V X : Type*} [Group G] [Fintype G] [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [FiniteDimensional ℂ V] [Fintype X]

theorem bq4_inner_rep (ρ : Representation ℂ G V)
    (hρ : ∀ s x y, inner ℂ (ρ s x) (ρ s y) = inner ℂ x y) (a b : G) (v w : V) :
    inner ℂ (ρ b v) (ρ a w) = inner ℂ (ρ (a⁻¹ * b) v) w := by
  have hmul : ∀ s t (v : V), ρ (s * t) v = ρ s (ρ t v) := fun s t v => by rw [map_mul]; rfl
  have hinv : ∀ s (v : V), ρ s⁻¹ (ρ s v) = v := fun s v => by rw [← hmul, inv_mul_cancel, map_one]; rfl
  have := hρ a⁻¹ (ρ b v) (ρ a w)
  rw [hinv a, ← hmul] at this
  exact this.symm

theorem bq4_gram_dyad (ρ : Representation ℂ G V)
    (hρ : ∀ s x y, inner ℂ (ρ s x) (ρ s y) = inner ℂ x y) (P : EuclideanSpace ℂ X →ₗ[ℂ] V)
    {m : Type*} [Fintype m] (b : OrthonormalBasis m ℂ V) (a c : G) :
    inner ℂ (dyadSum b (fun x => ρ a (P (EuclideanSpace.single x 1))))
      (dyadSum b (fun x => ρ c (P (EuclideanSpace.single x 1)))) =
    ((∑ x, ∑ y, ‖inner ℂ (ρ (a⁻¹ * c) (P (EuclideanSpace.single y 1)))
      (P (EuclideanSpace.single x 1))‖ ^ 2 : ℝ) : ℂ) := by
  rw [bq4_inner_dyadSum]
  simp only [Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  congr 2
  have hmul : ∀ s t (v : V), ρ (s * t) v = ρ s (ρ t v) := fun s t v => by rw [map_mul]; rfl
  have hinv : ∀ s (v : V), ρ s⁻¹ (ρ s v) = v := fun s v => by rw [← hmul, inv_mul_cancel, map_one]; rfl
  have := hρ a⁻¹ (ρ c (P (EuclideanSpace.single y 1))) (ρ a (P (EuclideanSpace.single x 1)))
  rw [hinv a, ← hmul] at this
  rw [this]

/-- Moyenne sur un groupe fini : somme de Gram et inégalité de Cauchy–Schwarz sur les dyades. -/
theorem bq4_sum_re_inner_dyad_le (ρ : Representation ℂ G V)
    (hρ : ∀ s x y, inner ℂ (ρ s x) (ρ s y) = inner ℂ x y) (P : EuclideanSpace ℂ X →ₗ[ℂ] V)
    {m : Type*} [Fintype m] (b : OrthonormalBasis m ℂ V) (A : Submodule ℂ V) :
    ∑ s, (inner ℂ (dyadSum b (fun x => ρ s (P (EuclideanSpace.single x 1))))
        (dyadSum b (fun y => ((stdOrthonormalBasis ℂ A y : A) : V)))).re
      ≤ Real.sqrt (Fintype.card G * (∑ s, ∑ x, ∑ y,
          ‖inner ℂ (ρ s (P (EuclideanSpace.single y 1))) (P (EuclideanSpace.single x 1))‖ ^ 2)
        * finrank ℂ A) := by
  classical
  set D : G → _ := fun s => dyadSum b (fun x => ρ s (P (EuclideanSpace.single x 1))) with hD
  set DA := dyadSum b (fun y => ((stdOrthonormalBasis ℂ A y : A) : V)) with hDA
  set Θ : G → ℝ := fun s => ∑ x, ∑ y, ‖inner ℂ (ρ s (P (EuclideanSpace.single y 1)))
    (P (EuclideanSpace.single x 1))‖ ^ 2 with hΘ
  -- Gram des dyades
  have hgram : ∀ a c, inner ℂ (D a) (D c) = ((Θ (a⁻¹ * c) : ℝ) : ℂ) := fun a c =>
    bq4_gram_dyad ρ hρ P b a c
  have hS : ‖∑ s, D s‖ ^ 2 = Fintype.card G * ∑ s, Θ s := by
    have h1 := own_inner_sum_sum_eq_card_mul (u := D) (v := D) (fun s => ((Θ s : ℝ) : ℂ)) hgram
    have h2 : ‖∑ s, D s‖ ^ 2 = (inner ℂ (∑ s, D s) (∑ s, D s)).re := by
      rw [@norm_sq_eq_re_inner ℂ]; rfl
    rw [h2, h1]
    rw [← Complex.ofReal_sum]
    simp
  have hA : ‖DA‖ ^ 2 = finrank ℂ A := by
    have h2 : ‖DA‖ ^ 2 = (inner ℂ DA DA).re := by
      rw [@norm_sq_eq_re_inner ℂ]; rfl
    rw [h2, hDA, bq4_inner_dyadSum]
    have hon := (stdOrthonormalBasis ℂ A).orthonormal
    have hon' : Orthonormal ℂ (fun y => ((stdOrthonormalBasis ℂ A y : A) : V)) :=
      (Submodule.subtypeₗᵢ A).orthonormal_comp_iff.mpr hon
    simp_rw [orthonormal_iff_ite.1 hon']
    rw [Complex.re_sum]
    simp only [Complex.re_sum, Complex.ofReal_re, apply_ite (fun z : ℂ => ‖z‖ ^ 2), norm_one,
      norm_zero, one_pow, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_one]
  have hmain : ∑ s, (inner ℂ (D s) DA).re = (inner ℂ (∑ s, D s) DA).re := by
    rw [sum_inner, Complex.re_sum]
  rw [hmain]
  calc (inner ℂ (∑ s, D s) DA).re ≤ ‖inner ℂ (∑ s, D s) DA‖ := Complex.re_le_norm _
    _ ≤ ‖∑ s, D s‖ * ‖DA‖ := norm_inner_le_norm _ _
    _ = Real.sqrt (Fintype.card G * (∑ s, Θ s) * finrank ℂ A) := by
        have h1 : ‖∑ s, D s‖ = Real.sqrt (Fintype.card G * ∑ s, Θ s) := by
          rw [← hS, Real.sqrt_sq (norm_nonneg _)]
        have h2 : ‖DA‖ = Real.sqrt (finrank ℂ A) := by
          rw [← hA, Real.sqrt_sq (norm_nonneg _)]
        have h3 : 0 ≤ (Fintype.card G : ℝ) * ∑ s, Θ s := by rw [← hS]; positivity
        rw [h1, h2, ← Real.sqrt_mul h3]


/-- Existence d'une translation : moyenne sur le groupe des inégalités par translation. -/
theorem bq4_exists_translate_le [Nonempty G] (ρ : Representation ℂ G V)
    (hρ : ∀ s x y, inner ℂ (ρ s x) (ρ s y) = inner ℂ x y) (P : EuclideanSpace ℂ X →ₗ[ℂ] V)
    (R : Module.End ℂ V) (hcomm : ∀ s v, R (ρ s v) = ρ s (R v)) (A : Submodule ℂ V)
    (U : G → Submodule ℂ (EuclideanSpace ℂ X))
    (hU : ∀ s, ∀ v ∈ U s, R (ρ s (P v)) ∈ A) {ε E K : ℝ}
    (hε : ∑ x, ‖(P.adjoint ∘ₗ P - 1) (EuclideanSpace.single x 1)‖ ≤ ε)
    (hE : ∑ x, ‖P (EuclideanSpace.single x 1) - R (P (EuclideanSpace.single x 1))‖ ^ 2 ≤ E)
    (hK : ∑ s, ∑ x, ∑ y, ‖inner ℂ (ρ s (P (EuclideanSpace.single y 1)))
      (P (EuclideanSpace.single x 1))‖ ^ 2 ≤ K) :
    ∃ s, (finrank ℂ (U s) : ℝ) ≤ ε + E + Real.sqrt (Fintype.card G * K * finrank ℂ A) / Fintype.card G := by
  classical
  let b : OrthonormalBasis (Fin (finrank ℂ V)) ℂ V := stdOrthonormalBasis ℂ V
  have hnorm : ∀ s (z : V), ‖ρ s z‖ = ‖z‖ := by
    intro s z
    have := hρ s z z
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), @norm_sq_eq_re_inner ℂ V _ _ _ (ρ s z),
      @norm_sq_eq_re_inner ℂ V _ _ _ z, this]
  have hadj : ∀ s, ((ρ s : Module.End ℂ V) ∘ₗ P).adjoint ∘ₗ ((ρ s : Module.End ℂ V) ∘ₗ P) = P.adjoint ∘ₗ P := by
    intro s
    refine LinearMap.ext fun v => ?_
    apply ext_inner_left ℂ
    intro w
    rw [LinearMap.comp_apply, LinearMap.adjoint_inner_right, LinearMap.comp_apply, LinearMap.comp_apply,
      LinearMap.comp_apply, LinearMap.adjoint_inner_right]
    exact hρ s _ _
  -- inégalité pour chaque s
  have hs : ∀ s, (finrank ℂ (U s) : ℝ) - ε - E ≤ (inner ℂ
      (dyadSum b (fun x => ρ s (P (EuclideanSpace.single x 1))))
      (dyadSum b (fun y => ((stdOrthonormalBasis ℂ A y : A) : V)))).re := by
    intro s
    have h1 := bq4_finrank_sub_le_re_inner_dyadSum b ((ρ s : Module.End ℂ V) ∘ₗ P) (1 - R) (U s) A
      (ε := ε) (by simpa only [hadj s] using hε) (by
        intro v hv
        have := hU s v hv
        simpa [LinearMap.sub_apply] using this)
    have h2 : ∑ x, ‖(1 - R) (((ρ s : Module.End ℂ V) ∘ₗ P) (EuclideanSpace.single x 1))‖ ^ 2 ≤ E := by
      refine le_trans (le_of_eq ?_) hE
      refine Finset.sum_congr rfl fun x _ => ?_
      simp only [LinearMap.comp_apply, LinearMap.sub_apply, Module.End.one_apply, hcomm, ← map_sub, hnorm]
    simp only [LinearMap.comp_apply] at h1 h2 ⊢
    linarith
  have hsum := Finset.sum_le_sum (fun s (_ : s ∈ Finset.univ) => hs s)
  have hcs := bq4_sum_re_inner_dyad_le ρ hρ P b A
  have hK' : Real.sqrt (Fintype.card G * (∑ s, ∑ x, ∑ y, ‖inner ℂ (ρ s (P (EuclideanSpace.single y 1)))
      (P (EuclideanSpace.single x 1))‖ ^ 2) * finrank ℂ A) ≤
      Real.sqrt (Fintype.card G * K * finrank ℂ A) := by
    apply Real.sqrt_le_sqrt
    gcongr
  have hN : (0 : ℝ) < Fintype.card G := by exact_mod_cast Fintype.card_pos
  obtain ⟨s, -, hs'⟩ := Finset.exists_le_of_sum_le (Finset.univ_nonempty (α := G))
    (f := fun s => (finrank ℂ (U s) : ℝ) - ε - E)
    (g := fun _ => Real.sqrt (Fintype.card G * K * finrank ℂ A) / Fintype.card G) (by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_div_cancel₀ _ hN.ne']
      exact hsum.trans (hcs.trans hK'))
  exact ⟨s, by linarith⟩

theorem bq4_norm_sq_proj {z : MonoidAlgebra ℂ G} (hz : IsCentralProj z) (ρ : Representation ℂ G V)
    (hρ : ∀ s x y, inner ℂ (ρ s x) (ρ s y) = inner ℂ x y) (w : V) :
    ‖ρ.asAlgebraHom z w‖ ^ 2 = (inner ℂ w (ρ.asAlgebraHom z w)).re := by
  have h1 := hz.self_adjoint ρ 1 (innerₛₗ ℂ) hρ w (ρ.asAlgebraHom z w)
  have h2 : ρ.asAlgebraHom z (ρ.asAlgebraHom z w) = ρ.asAlgebraHom z w := by
    have := congrArg (fun a => ρ.asAlgebraHom a w) hz.1.eq
    simpa only [map_mul, Module.End.mul_apply] using this
  rw [h2] at h1
  rw [@norm_sq_eq_re_inner ℂ V _ _ _ (ρ.asAlgebraHom z w)]
  exact congrArg Complex.re h1

end Averaging

theorem bq4_numeric (N D a φ dimR dimA bdm : ℝ) (hN : 0 < N) (hD0 : 0 ≤ D) (ha : 0 ≤ a) (hφ : 0 ≤ φ)
    (hdimR : 0 ≤ dimR) (hA : dimA = φ * dimR) (hD : dimR ≤ N * bdm) :
    Real.sqrt (N * (a * (D ^ 2 / bdm)) * dimA) / N ≤ D * (a + φ) / 2 := by
  rw [div_le_iff₀ hN]
  rcases hdimR.eq_or_lt with h0 | hpos
  · have : dimA = 0 := by rw [hA, ← h0, mul_zero]
    rw [this, mul_zero, Real.sqrt_zero]
    positivity
  · have hbdm : 0 < bdm := by
      by_contra hneg
      push_neg at hneg
      have : N * bdm ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hN.le hneg
      linarith
    have hq : dimR / bdm ≤ N := by rw [div_le_iff₀ hbdm]; linarith
    have h1 : N * (a * (D ^ 2 / bdm)) * dimA ≤ (D * (a + φ) / 2 * N) ^ 2 := by
      have e : N * (a * (D ^ 2 / bdm)) * dimA = N * a * D ^ 2 * φ * (dimR / bdm) := by
        rw [hA]; field_simp
      rw [e]
      have h2 : N * a * D ^ 2 * φ * (dimR / bdm) ≤ N * a * D ^ 2 * φ * N := by
        gcongr
      have h3 : N * a * D ^ 2 * φ * N ≤ (D * (a + φ) / 2 * N) ^ 2 := by
        have : (D * (a + φ) / 2 * N) ^ 2 - N * a * D ^ 2 * φ * N = (N * D * (a - φ) / 2) ^ 2 := by ring
        nlinarith [sq_nonneg (N * D * (a - φ) / 2)]
      exact h2.trans h3
    calc Real.sqrt (N * (a * (D ^ 2 / bdm)) * dimA)
        ≤ Real.sqrt ((D * (a + φ) / 2 * N) ^ 2) := Real.sqrt_le_sqrt h1
      _ = D * (a + φ) / 2 * N := Real.sqrt_sq (by positivity)

end Linear

section GroupAlg
variable {G V : Type*} [Group G] [Fintype G] [AddCommGroup V] [Module ℂ V]

theorem bq4_asAlgebraHom_eq_sum (ρ : Representation ℂ G V) (e : MonoidAlgebra ℂ G) :
    ρ.asAlgebraHom e = ∑ s, e.coeff s • ρ s := by
  rw [Representation.asAlgebraHom_def, MonoidAlgebra.lift_apply]
  exact Finsupp.sum_fintype _ _ (fun a => zero_smul _ _)

theorem bq4_coeff_one (t : G) : (1 : MonoidAlgebra ℂ G).coeff t = if t = 1 then 1 else 0 := by
  rw [MonoidAlgebra.one_def, MonoidAlgebra.coeff_single, Finsupp.single_apply]
  simp only [eq_comm]

theorem bq4_isCentralProj_one_sub {e : MonoidAlgebra ℂ G} (h : IsCentralProj e) : IsCentralProj (1 - e) := by
  refine ⟨h.1.one_sub, fun g x => ?_⟩
  have h2 := h.2 g x
  have hs : ∀ (a b : MonoidAlgebra ℂ G) (t : G), (a - b).coeff t = a.coeff t - b.coeff t :=
    fun a b t => by rw [MonoidAlgebra.coeff_sub, Finsupp.sub_apply]
  rw [hs, hs, h2, bq4_coeff_one, bq4_coeff_one]
  have : x * g * x⁻¹ = 1 ↔ g = 1 := by
    constructor
    · intro hh
      have := congrArg (fun y => x⁻¹ * y * x) hh
      simpa [mul_assoc] using this
    · intro hh; simp [hh]
  simp only [this]

theorem bq4_commute_single {e : MonoidAlgebra ℂ G} (h : IsCentralProj e) (s : G) :
    Commute (MonoidAlgebra.single s (1 : ℂ)) e := by
  show MonoidAlgebra.single s (1 : ℂ) * e = e * MonoidAlgebra.single s (1 : ℂ)
  ext g
  have h1 : (MonoidAlgebra.single s (1 : ℂ) * e).coeff g = 1 * e.coeff (s⁻¹ * g) :=
    MonoidAlgebra.coeff_single_mul_eq_mul_coeff (s⁻¹ * g) (fun m' _ => by
      constructor
      · intro hh; rw [← hh]; group
      · intro hh; rw [hh]; group)
  have h2 : (e * MonoidAlgebra.single s (1 : ℂ)).coeff g = e.coeff (g * s⁻¹) * 1 :=
    MonoidAlgebra.coeff_mul_single_eq_coeff_mul (g * s⁻¹) (fun m' _ => by
      constructor
      · intro hh; rw [← hh]; group
      · intro hh; rw [hh]; group)
  have h3 : e.coeff (s⁻¹ * g) = e.coeff (g * s⁻¹) := by
    have := h.2 (g * s⁻¹) s⁻¹
    rw [show s⁻¹ * (g * s⁻¹) * s⁻¹⁻¹ = s⁻¹ * g by group] at this
    exact this
  show (MonoidAlgebra.single s (1 : ℂ) * e).coeff g = (e * MonoidAlgebra.single s (1 : ℂ)).coeff g
  rw [h1, h2, h3]; ring

end GroupAlg

section Pi
variable {ι : Type} [Fintype ι] [DecidableEq ι] {Gi : ι → Type} [∀ i, Group (Gi i)] [∀ i, Fintype (Gi i)]
  {V : Type*} [AddCommGroup V] [Module ℂ V]

theorem bq4_coeff_piTensorElem (x : ∀ i, MonoidAlgebra ℂ (Gi i)) (s : ∀ i, Gi i) :
    (piTensorElem x).coeff s = ∏ i, (x i).coeff (s i) := rfl

theorem bq4_isCentralProj_piTensorElem {x : ∀ i, MonoidAlgebra ℂ (Gi i)} (h : ∀ i, IsCentralProj (x i)) :
    IsCentralProj (piTensorElem x) := by
  refine ⟨?_, fun g y => ?_⟩
  · have hx : x * x = x := funext fun i => (h i).1.eq
    show piTensorElem x * piTensorElem x = piTensorElem x
    rw [← map_mul, hx]
  · rw [bq4_coeff_piTensorElem, bq4_coeff_piTensorElem]
    exact Finset.prod_congr rfl fun i _ => (h i).2 (g i) (y i)

theorem bq4_asAlgebraHom_piTensorElem_mulSingle (ρ : Representation ℂ (∀ i, Gi i) V) (i : ι)
    (w : MonoidAlgebra ℂ (Gi i)) :
    ρ.asAlgebraHom (piTensorElem (Pi.mulSingle i w)) = ∑ t, w.coeff t • ρ (Pi.mulSingle i t) := by
  rw [bq4_asAlgebraHom_eq_sum]
  symm
  refine Fintype.sum_of_injective (Pi.mulSingle i : Gi i → ∀ j, Gi j) (Pi.mulSingle_injective i)
    (fun t => w.coeff t • ρ (Pi.mulSingle i t))
    (fun s => (piTensorElem (Pi.mulSingle i w)).coeff s • ρ s) ?_ ?_
  · intro s hs
    have : ∃ j, j ≠ i ∧ s j ≠ 1 := by
      by_contra hcon
      push_neg at hcon
      apply hs
      refine ⟨s i, funext fun j => ?_⟩
      by_cases hj : j = i
      · subst hj; simp
      · rw [Pi.mulSingle_eq_of_ne hj, hcon j hj]
    obtain ⟨j, hj, hsj⟩ := this
    rw [bq4_coeff_piTensorElem, Finset.prod_eq_zero (Finset.mem_univ j), zero_smul]
    rw [Pi.mulSingle_eq_of_ne hj, bq4_coeff_one, if_neg hsj]
  · intro t
    rw [bq4_coeff_piTensorElem, Fintype.prod_eq_single i]
    · simp
    · intro j hj
      rw [Pi.mulSingle_eq_of_ne hj, Pi.mulSingle_eq_of_ne hj, bq4_coeff_one, if_pos rfl]
end Pi

section Fill
open Module Classical Complex EuclideanSpace Finset Fint Fintype InnerProductSpace Matrix
  MeasureTheory IntegralPlace Real Matrix.Module Filling

variable {E} [Field E] [CMType E] {𝔰} {S : Filling E 𝔰} [ok :
  S.IsAdmissible] {V} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

theorem bq4_alg_identity (g : (i : Fin 2) → MonoidAlgebra ℂ ((w : S.chosenPlaces i) → GL 𝔰.BesselIndex (ResField w.1))) :
    piTensorElem (fun i => 1 - g i) = ∑ i, piTensorElem (Pi.mulSingle i (1 - g i)) - (1 - piTensorElem g) := by
  ext s
  have hc1 : ∀ {H : Type} [Group H] (t : H), (1 : MonoidAlgebra ℂ H).coeff t = if t = 1 then 1 else 0 := by
    intro H _ t
    rw [MonoidAlgebra.one_def, MonoidAlgebra.coeff_single, Finsupp.single_apply]
    simp only [eq_comm]
  have hcoef : ∀ (y : (i : Fin 2) → MonoidAlgebra ℂ ((w : S.chosenPlaces i) → GL 𝔰.BesselIndex (ResField w.1)))
      (s : (i : Fin 2) → (w : S.chosenPlaces i) → GL 𝔰.BesselIndex (ResField w.1)),
      (piTensorElem y).coeff s = ∏ j, (y j).coeff (s j) := fun _ _ => rfl
  have hsub : ∀ {H : Type} [Group H] (a b : MonoidAlgebra ℂ H) (t : H), (a - b).coeff t = a.coeff t - b.coeff t :=
    fun a b t => by rw [MonoidAlgebra.coeff_sub, Finsupp.sub_apply]
  have hone : (1 : MonoidAlgebra ℂ ((i : Fin 2) → (w : S.chosenPlaces i) → GL 𝔰.BesselIndex (ResField w.1))).coeff s =
      (if s 0 = 1 then 1 else 0) * (if s 1 = 1 then 1 else 0) := by
    have hs : s = 1 ↔ s 0 = 1 ∧ s 1 = 1 := by
      constructor
      · intro h; subst h; exact ⟨rfl, rfl⟩
      · rintro ⟨h0, h1⟩
        exact funext fun i => by fin_cases i <;> assumption
    rw [hc1]
    by_cases h0 : s 0 = 1
    · by_cases h1 : s 1 = 1
      · rw [if_pos (hs.2 ⟨h0, h1⟩), if_pos h0, if_pos h1, mul_one]
      · rw [if_neg (fun h => h1 (hs.1 h).2), if_neg h1, mul_zero]
    · rw [if_neg (fun h => h0 (hs.1 h).1), if_neg h0, zero_mul]
  have e10 : ∀ w : MonoidAlgebra ℂ ((w' : S.chosenPlaces 0) → GL 𝔰.BesselIndex (ResField w'.1)),
      (Pi.mulSingle (0 : Fin 2) w : (i : Fin 2) → MonoidAlgebra ℂ ((w' : S.chosenPlaces i) →
        GL 𝔰.BesselIndex (ResField w'.1))) 1 = 1 := fun w => by
    exact Pi.mulSingle_eq_of_ne (M := fun i : Fin 2 => MonoidAlgebra ℂ ((w' : S.chosenPlaces i) →
        GL 𝔰.BesselIndex (ResField w'.1))) (show (1 : Fin 2) ≠ 0 from Fin.zero_ne_one.symm) w
  have e01 : ∀ w : MonoidAlgebra ℂ ((w' : S.chosenPlaces 1) → GL 𝔰.BesselIndex (ResField w'.1)),
      (Pi.mulSingle (1 : Fin 2) w : (i : Fin 2) → MonoidAlgebra ℂ ((w' : S.chosenPlaces i) →
        GL 𝔰.BesselIndex (ResField w'.1))) 0 = 1 := fun w => by
    exact Pi.mulSingle_eq_of_ne (M := fun i : Fin 2 => MonoidAlgebra ℂ ((w' : S.chosenPlaces i) →
        GL 𝔰.BesselIndex (ResField w'.1))) (show (0 : Fin 2) ≠ 1 from Fin.zero_ne_one) w
  rw [hsub, hsub, hone, hcoef]
  simp only [e10, e01, MonoidAlgebra.coeff_add, Finsupp.add_apply, hsub, hcoef, Fin.prod_univ_two, Fin.sum_univ_two,
    Pi.mulSingle_eq_same, ne_eq, Fin.zero_eq_one_iff, OfNat.ofNat_ne_zero, not_false_eq_true,
    Pi.mulSingle_eq_of_ne, Fin.one_eq_zero_iff, Nat.add_one_ne_zero, zero_ne_one, hc1]
  by_cases h0 : s 0 = 1 <;> by_cases h1 : s 1 = 1 <;> simp only [h0, h1, ite_true, ite_false] <;> ring

theorem own_Fits_exists_translate_finrank_comap_le [WeilData E] {g c} [Module.Finite ℂ V] {ρ :
  Representation ℂ _ V} (hρ : ∀ s x y, ⟪ρ s x, ρ s y⟫_ℂ = ⟪x, y⟫_ℂ) {Q :
  EuclideanSpace ℂ (_ × _) →ₗ[ℂ] V} (hQ : ∀ s x y, ⟪ρ s (Q (.single y 1)), Q (.single x 1)⟫_ℂ =
  ofReal c * S.amplitudeSum .univ x.1 s y.1 (x.2, y.2)) (hg : ∀ i, IsCentralProj (g i)) (hb : ∀ i,
  ((1 - g i).coeff 1).re ≤ (S.b ^ 8)⁻¹ / 2) (hc : 0 < c) (hD : finrank ℂ (ρ.asAlgebraHom
  (piTensorElem g)).range ≤ Nat.card S.GRes * S.besselDegree * mass E 𝔰.r) : IsSpread
  ((ρ.asAlgebraHom (piTensorElem g)).rangeRestrict ∘ₗ ρ · ∘ₗ Q) (19 / 2 * (S.b ^ 4)⁻¹) := by
  set R := ρ.asAlgebraHom (piTensorElem g) with hR
  intro F φ
  -- le scalaire de normalisation
  obtain ⟨t, ht⟩ : ∃ t : ℝ, (c * S.unipCovolume)⁻¹ = t * t :=
    (isSquare_iff.2 (mul_pos hc S.unipCovolume_pos).le).inv
  let P : EuclideanSpace ℂ (S.Classes × S.BesselCoord) →ₗ[ℂ] V := (t : ℂ) • Q
  -- (1) valeurs des produits scalaires de P
  have hu : ∀ a b x y, inner ℂ (ρ b (P (EuclideanSpace.single y 1))) (ρ a (P (EuclideanSpace.single x 1))) =
      S.amplitudeSum .univ x.1 (a⁻¹ * b) y.1 (x.2, y.2) / S.unipCovolume := by
    intro a b x y
    have h1 : inner ℂ (ρ b (P (EuclideanSpace.single y 1))) (ρ a (P (EuclideanSpace.single x 1))) =
        inner ℂ (ρ (a⁻¹ * b) (P (EuclideanSpace.single y 1))) (P (EuclideanSpace.single x 1)) :=
      bq4_inner_rep ρ hρ a b _ _
    have h2 : inner ℂ (ρ (a⁻¹ * b) (P (EuclideanSpace.single y 1))) (P (EuclideanSpace.single x 1)) =
        ((t : ℂ) * t) * inner ℂ (ρ (a⁻¹ * b) (Q (EuclideanSpace.single y 1))) (Q (EuclideanSpace.single x 1)) := by
      simp only [P, LinearMap.smul_apply, map_smul, inner_smul_left, inner_smul_right,
        Complex.conj_ofReal]
      ring
    have h3 : ((t : ℂ) * t) * (c : ℂ) = ((S.unipCovolume : ℝ) : ℂ)⁻¹ := by
      have := congrArg (fun r : ℝ => (r : ℂ)) ht
      simp only [Complex.ofReal_inv, Complex.ofReal_mul] at this
      have hc' : (c : ℂ) ≠ 0 := by exact_mod_cast hc.ne'
      have hu' : ((S.unipCovolume : ℝ) : ℂ) ≠ 0 := by exact_mod_cast S.unipCovolume_pos.ne'
      rw [← this]
      field_simp
    rw [h1, h2, hQ]
    calc ((t : ℂ) * t) * (c * (S.amplitudeSum Set.univ x.1 (a⁻¹ * b) y.1).ofLp (x.2, y.2))
        = (((t : ℂ) * t) * c) * (S.amplitudeSum Set.univ x.1 (a⁻¹ * b) y.1).ofLp (x.2, y.2) := by ring
      _ = _ := by rw [h3, inv_mul_eq_div]
  -- (2) borne de moyenne
  have hK : ∑ s : S.GRes, ∑ x : S.Classes × S.BesselCoord, ∑ y : S.Classes × S.BesselCoord,
      ‖inner ℂ (ρ s (P (EuclideanSpace.single y 1))) (P (EuclideanSpace.single x 1))‖ ^ 2 ≤
      (1 + 9 / S.b ^ 4) * S.mainEnergy := by
    let Θ : S.GRes → ℝ := fun s => ∑ x : S.Classes × S.BesselCoord, ∑ y : S.Classes × S.BesselCoord,
      ‖inner ℂ (ρ s (P (EuclideanSpace.single y 1))) (P (EuclideanSpace.single x 1))‖ ^ 2
    have hΘ : ∀ s, Θ s = ∑ c', ∑ c'', ‖S.amplitudeSum .univ c' s c''‖ ^ 2 / S.unipCovolume ^ 2 := by
      intro s
      have h1 : ∀ x y : S.Classes × S.BesselCoord,
          ‖inner ℂ (ρ s (P (EuclideanSpace.single y 1))) (P (EuclideanSpace.single x 1))‖ ^ 2 =
          ‖(S.amplitudeSum .univ x.1 s y.1).ofLp (x.2, y.2)‖ ^ 2 / S.unipCovolume ^ 2 := by
        intro x y
        have := hu 1 s x y
        rw [map_one, Module.End.one_apply, inv_one, one_mul] at this
        rw [this, norm_div, div_pow]
        congr 2
        rw [Complex.norm_real, Real.norm_of_nonneg S.unipCovolume_pos.le]
      simp only [Θ, h1]
      simp_rw [Fintype.sum_prod_type, EuclideanSpace.norm_sq_eq, Finset.sum_div]
      refine Finset.sum_congr rfl fun c' _ => ?_
      rw [Finset.sum_comm]
      simp only [Fintype.sum_prod_type]
    have h0 : ∀ s, 0 ≤ Θ s := fun s => by
      rw [hΘ s]; positivity
    have hB : ∀ Ω : Set S.GRes, ∑ s with s ∈ Ω, Θ s ≤ energy (S.amplitudeSum .univ) Ω := by
      intro Ω
      refine le_of_eq ?_
      simp only [energy, hΘ]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun c' _ => ?_
      rw [Finset.sum_comm]
    let bV : OrthonormalBasis (Fin (finrank ℂ V)) ℂ V := stdOrthonormalBasis ℂ V
    have hK0 := sum_le_of_positive_type (S := S) (Θ := Θ) h0
      (fun a => dyadSum bV (fun x => ρ a (P (EuclideanSpace.single x 1))))
      (fun a b' => bq4_gram_dyad ρ hρ P bV a b') ∅ (fun _ => ⟨⊤, 1, one_ne_zero⟩) hB (fun _ _ w hw => absurd hw (Finset.notMem_empty w))
    simpa only [Finset.card_empty, pow_zero, mul_one] using hK0
  -- découpage des amplitudes
  have B := S.amplitudeSum_split .univ (S.ratMiddle E).besselSᶜ
  have hsplit : ∀ c' s c'' (p : S.BesselCoord × S.BesselCoord),
      (S.amplitudeSum .univ c' s c'').ofLp p =
      (S.amplitudeSum (S.ratMiddle E).besselS c' s c'').ofLp p +
      (S.amplitudeSum (S.ratMiddle E).besselSᶜ c' s c'').ofLp p := by
    intro c' s c'' p
    have := congrFun (congrFun (congrFun B c') s) c''
    simp only [Set.univ_inter, compl_compl] at this
    rw [this]
    rfl
  -- (3) défaut d'isométrie de P
  have hε : ∑ x : S.Classes × S.BesselCoord, ‖(P.adjoint ∘ₗ P - 1) (EuclideanSpace.single x 1)‖ ≤
      (S.b ^ 4)⁻¹ * S.columnDim := by
    have hvec : ∀ x y : S.Classes × S.BesselCoord, ((P.adjoint ∘ₗ P - 1) (EuclideanSpace.single x 1)).ofLp y =
        (S.amplitudeSum (S.ratMiddle E).besselSᶜ x.1 1 y.1).ofLp (x.2, y.2) / S.unipCovolume := by
      intro x y
      have h1 : ((P.adjoint ∘ₗ P) (EuclideanSpace.single x 1)).ofLp y =
          S.amplitudeSum .univ x.1 1 y.1 (x.2, y.2) / S.unipCovolume := by
        have e1 : ((P.adjoint ∘ₗ P) (EuclideanSpace.single x 1)).ofLp y =
            inner ℂ (EuclideanSpace.single y (1 : ℂ)) ((P.adjoint ∘ₗ P) (EuclideanSpace.single x 1)) := by
          rw [EuclideanSpace.inner_single_left]; simp
        rw [e1, LinearMap.comp_apply, LinearMap.adjoint_inner_right]
        have := hu 1 1 x y
        simp only [map_one, Module.End.one_apply, inv_one, mul_one] at this
        exact this
      have h2 : (S.amplitudeSum (S.ratMiddle E).besselS x.1 1 y.1).ofLp (x.2, y.2) =
          if x.1 = y.1 ∧ x.2 = y.2 then S.unipCovolume else 0 := by
        have := amplitudeSum_besselS_one (S := S) (c := x.1) (c' := y.1) x.2 y.2
        exact this
      rw [LinearMap.sub_apply, PiLp.sub_apply, h1, hsplit, h2]
      have hu0 : ((S.unipCovolume : ℝ) : ℂ) ≠ 0 := by exact_mod_cast S.unipCovolume_pos.ne'
      rw [Module.End.one_apply, PiLp.single_apply]
      by_cases hxy : x = y
      · subst hxy
        simp only [and_self, if_true]
        field_simp
        ring
      · have hn : ¬ (x.1 = y.1 ∧ x.2 = y.2) := fun h => hxy (Prod.ext h.1 h.2)
        have hn' : ¬ (y = x) := fun h => hxy h.symm
        simp only [hn, hn', if_false, Complex.ofReal_zero, zero_add, sub_zero]
    have h1 : IsCentralProj (1 - 0 : MonoidAlgebra ℂ ((w : S.chosenPlaces 0) → GL 𝔰.BesselIndex (ResField w.1))) :=
      bq4_isCentralProj_one_sub ⟨IsIdempotentElem.zero, fun g x => by simp⟩
    have hnorm := Filling.sum_norm_amplitudeSum_le (S := S) 0 h1
    have hcoef : ∀ t, (1 - 0 : MonoidAlgebra ℂ ((w : S.chosenPlaces 0) → GL 𝔰.BesselIndex (ResField w.1))).coeff t =
        if t = 1 then 1 else 0 := by
      intro t
      rw [sub_zero, MonoidAlgebra.one_def, MonoidAlgebra.coeff_single, Finsupp.single_apply]
      simp only [eq_comm]
    refine le_trans (le_of_eq ?_) hnorm
    refine Finset.sum_congr rfl fun x _ => ?_
    congr 1
    ext y
    rw [hvec]
    simp only [hcoef, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true, inv_one,
      Pi.mulSingle_one]
  -- (4) énergie du complément du projecteur
  have hE : ∑ x : S.Classes × S.BesselCoord, ‖P (EuclideanSpace.single x 1) -
      R (P (EuclideanSpace.single x 1))‖ ^ 2 ≤ 4 * ((S.b ^ 4)⁻¹ * S.columnDim) := by
    have hT : ∀ i : Fin 2, (∑ x : S.Classes × S.BesselCoord, inner ℂ (P (EuclideanSpace.single x 1))
        (ρ.asAlgebraHom (piTensorElem (Pi.mulSingle i (1 - g i))) (P (EuclideanSpace.single x 1)))).re ≤
        2 * ((S.b ^ 4)⁻¹ * S.columnDim) := by
      intro i
      have o' : IsCentralProj (1 - g i) := bq4_isCentralProj_one_sub (hg i)
      have hre := S.re_trace_besselS_le o' (hb i)
      have hnorm := Filling.sum_norm_amplitudeSum_le (S := S) i o'
      -- (i) l'opérateur est une combinaison de translations dans le i-ème facteur
      have hop : ρ.asAlgebraHom (piTensorElem (Pi.mulSingle i (1 - g i))) =
          ∑ t, (1 - g i).coeff t • ρ (Pi.mulSingle i t) := by
        exact bq4_asAlgebraHom_piTensorElem_mulSingle ρ i (1 - g i)
      -- (ii) valeur d'un terme diagonal
      have hdiag : ∀ (x : S.Classes × S.BesselCoord) (σ : S.GRes),
          inner ℂ (P (EuclideanSpace.single x 1)) (ρ σ (P (EuclideanSpace.single x 1))) =
          S.amplitudeSum .univ x.1 σ⁻¹ x.1 (x.2, x.2) / S.unipCovolume := by
        intro x σ
        have := hu σ 1 x x
        simp only [map_one, Module.End.one_apply, mul_one] at this
        exact this
      have htr : (∑ x : S.Classes × S.BesselCoord, inner ℂ (P (EuclideanSpace.single x 1))
          (ρ.asAlgebraHom (piTensorElem (Pi.mulSingle i (1 - g i))) (P (EuclideanSpace.single x 1)))) =
          ∑ x : S.Classes × S.BesselCoord, ∑ t, (1 - g i).coeff t *
            (S.amplitudeSum .univ x.1 (Pi.mulSingle i t : S.GRes)⁻¹ x.1 (x.2, x.2) / S.unipCovolume) := by
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [hop, LinearMap.sum_apply, inner_sum]
        refine Finset.sum_congr rfl fun t _ => ?_
        have hs : ∀ (a : ℂ) (f : Module.End ℂ V) (v : V), (a • f) v = a • f v := fun _ _ _ => rfl
        rw [hs, inner_smul_right, hdiag]
      -- (iii) découpage de la somme d'amplitudes en partie de Bessel et complément
      have hsplit2 : ∀ x : S.Classes × S.BesselCoord, ∀ t : (w : S.chosenPlaces i) → GL 𝔰.BesselIndex (ResField w.1),
          (1 - g i).coeff t * (S.amplitudeSum .univ x.1 (Pi.mulSingle i t : S.GRes)⁻¹ x.1 (x.2, x.2) / S.unipCovolume) =
          (1 - g i).coeff t * ((S.amplitudeSum (S.ratMiddle E).besselS x.1 (Pi.mulSingle i t : S.GRes)⁻¹ x.1).ofLp
              (x.2, x.2) / S.unipCovolume) +
          (1 - g i).coeff t * ((S.amplitudeSum (S.ratMiddle E).besselSᶜ x.1 (Pi.mulSingle i t : S.GRes)⁻¹ x.1).ofLp
              (x.2, x.2) / S.unipCovolume) := by
        intro x t
        rw [hsplit, add_div, mul_add]
      have hTS : (∑ x : S.Classes × S.BesselCoord, ∑ t, (1 - g i).coeff t *
          ((S.amplitudeSum (S.ratMiddle E).besselS x.1 (Pi.mulSingle i t : S.GRes)⁻¹ x.1).ofLp (x.2, x.2) /
            S.unipCovolume)) =
          ∑ t, (1 - g i).coeff t * ∑ y : S.Classes × S.BesselCoord,
            (S.amplitudeSum (S.ratMiddle E).besselS y.1 (Pi.mulSingle i t : S.GRes)⁻¹ y.1).ofLp (y.2, y.2) /
              S.unipCovolume := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun t _ => (Finset.mul_sum _ _ _).symm
      have hTC : ‖∑ x : S.Classes × S.BesselCoord, ∑ t, (1 - g i).coeff t *
          ((S.amplitudeSum (S.ratMiddle E).besselSᶜ x.1 (Pi.mulSingle i t : S.GRes)⁻¹ x.1).ofLp (x.2, x.2) /
            S.unipCovolume)‖ ≤ (S.b ^ 4)⁻¹ * S.columnDim := by
        refine le_trans (norm_sum_le _ _) (le_trans (Finset.sum_le_sum fun x _ => ?_) hnorm)
        exact PiLp.norm_apply_le (WithLp.toLp 2 fun b : S.Classes × S.BesselCoord => ∑ t, (1 - g i).coeff t *
          ((S.amplitudeSum (S.ratMiddle E).besselSᶜ x.1 (Pi.mulSingle i t : S.GRes)⁻¹ b.1).ofLp (x.2, b.2) /
            S.unipCovolume)) x
      rw [htr]
      simp only [hsplit2, Finset.sum_add_distrib, hTS]
      rw [Complex.add_re]
      have h1 := Complex.re_le_norm (∑ x : S.Classes × S.BesselCoord, ∑ t, (1 - g i).coeff t *
          ((S.amplitudeSum (S.ratMiddle E).besselSᶜ x.1 (Pi.mulSingle i t : S.GRes)⁻¹ x.1).ofLp (x.2, x.2) /
            S.unipCovolume))
      linarith
    -- assemblage : 1 - e = ∑ᵢ Mᵢ - Π
    have G0 : IsCentralProj (piTensorElem g) := bq4_isCentralProj_piTensorElem hg
    have o : ∀ i, IsCentralProj (1 - g i) := fun i => bq4_isCentralProj_one_sub (hg i)
    have Gp : IsCentralProj (piTensorElem (fun i => 1 - g i)) := bq4_isCentralProj_piTensorElem o
    have hid := bq4_alg_identity g
    have hdecomp : ρ.asAlgebraHom (1 - piTensorElem g) =
        ∑ i, ρ.asAlgebraHom (piTensorElem (Pi.mulSingle i (1 - g i))) -
          ρ.asAlgebraHom (piTensorElem (fun i => 1 - g i)) := by
      have : (1 - piTensorElem g) = ∑ i, piTensorElem (Pi.mulSingle i (1 - g i)) -
          piTensorElem (fun i => 1 - g i) := by
        rw [hid]; abel
      rw [this, map_sub, map_sum]
    have hdiff : ∀ w : V, w - R w = ρ.asAlgebraHom (1 - piTensorElem g) w := by
      intro w
      rw [map_sub, map_one, LinearMap.sub_apply, Module.End.one_apply]
    have hpt : ∀ x : S.Classes × S.BesselCoord,
        ‖P (EuclideanSpace.single x 1) - R (P (EuclideanSpace.single x 1))‖ ^ 2 =
        ∑ i, (inner ℂ (P (EuclideanSpace.single x 1))
          (ρ.asAlgebraHom (piTensorElem (Pi.mulSingle i (1 - g i))) (P (EuclideanSpace.single x 1)))).re -
        ‖ρ.asAlgebraHom (piTensorElem (fun i => 1 - g i)) (P (EuclideanSpace.single x 1))‖ ^ 2 := by
      intro x
      rw [hdiff, bq4_norm_sq_proj (bq4_isCentralProj_one_sub G0) ρ hρ, bq4_norm_sq_proj Gp ρ hρ, hdecomp,
        LinearMap.sub_apply, LinearMap.sum_apply, inner_sub_right, inner_sum, Complex.sub_re,
        Complex.re_sum]
    have hsumE : ∑ x : S.Classes × S.BesselCoord, ‖P (EuclideanSpace.single x 1) -
        R (P (EuclideanSpace.single x 1))‖ ^ 2 =
        ∑ i, (∑ x : S.Classes × S.BesselCoord, inner ℂ (P (EuclideanSpace.single x 1))
          (ρ.asAlgebraHom (piTensorElem (Pi.mulSingle i (1 - g i))) (P (EuclideanSpace.single x 1)))).re -
        ∑ x : S.Classes × S.BesselCoord, ‖ρ.asAlgebraHom (piTensorElem (fun i => 1 - g i))
          (P (EuclideanSpace.single x 1))‖ ^ 2 := by
      simp only [hpt, Finset.sum_sub_distrib, Complex.re_sum]
      rw [Finset.sum_comm]
    rw [hsumE]
    have hz : 0 ≤ ∑ x : S.Classes × S.BesselCoord, ‖ρ.asAlgebraHom (piTensorElem (fun i => 1 - g i))
        (P (EuclideanSpace.single x 1))‖ ^ 2 := by positivity
    have hT2 := Finset.sum_le_sum (fun i (_ : i ∈ (Finset.univ : Finset (Fin 2))) => hT i)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin] at hT2
    simp only [nsmul_eq_mul, Nat.cast_ofNat] at hT2
    linarith
  -- (5) commutation de R avec les translations
  have G0 : IsCentralProj (piTensorElem g) := bq4_isCentralProj_piTensorElem hg
  have hcomm : ∀ (s : S.GRes) (v : V), R (ρ s v) = ρ s (R v) := by
    intro s v
    have h1 := bq4_commute_single G0 s
    have h2 := congrArg (fun a => ρ.asAlgebraHom a v) h1.eq
    exact (by simpa only [map_mul, Module.End.mul_apply, Representation.asAlgebraHom_single, one_smul] using h2 :
      ρ s (R v) = R (ρ s v)).symm
  -- (6) sous-espaces et application du lemme de moyenne
  let A : Submodule ℂ V := F.map (LinearMap.range R).subtype
  let U : S.GRes → Submodule ℂ (EuclideanSpace ℂ (S.Classes × S.BesselCoord)) := fun s =>
    F.comap (R.rangeRestrict ∘ₗ ρ s ∘ₗ Q)
  have hU : ∀ s, ∀ v ∈ U s, R (ρ s (P v)) ∈ A := by
    intro s v hv
    refine ⟨(t : ℂ) • (R.rangeRestrict (ρ s (Q v))), F.smul_mem _ hv, ?_⟩
    simp [P, map_smul]
  obtain ⟨s, hs⟩ := bq4_exists_translate_le ρ hρ P R hcomm A U hU hε hE hK
  refine ⟨s, ?_⟩
  have hb0 : (0 : ℝ) < S.b ^ 4 := by
    have := S.thousand_le_b
    positivity
  have hNpos : (0 : ℝ) < Fintype.card S.GRes := by exact_mod_cast Fintype.card_pos
  have hDeq : (finrank ℂ (EuclideanSpace ℂ (S.Classes × S.BesselCoord)) : ℝ) = S.columnDim := by
    rw [finrank_euclideanSpace, Fintype.card_prod]
    simp only [Filling.columnDim, Nat.cast_mul]
  have hAF : finrank ℂ A = finrank ℂ F := Submodule.finrank_map_subtype_eq (LinearMap.range R) F
  have hφ0 : 0 ≤ φ := by positivity
  have hdimA : (finrank ℂ A : ℝ) = φ * (finrank ℂ (LinearMap.range R) : ℝ) := by
    rw [hAF]
    by_cases hR0 : finrank ℂ (LinearMap.range R) = 0
    · have : finrank ℂ F = 0 := Nat.le_zero.mp (hR0 ▸ Submodule.finrank_le F)
      rw [this, hR0]; simp
    · have : (finrank ℂ (LinearMap.range R) : ℝ) ≠ 0 := by exact_mod_cast hR0
      simp only [φ]
      field_simp
  have hD' : (finrank ℂ (LinearMap.range R) : ℝ) ≤ Fintype.card S.GRes * (S.besselDegree * mass E 𝔰.r) := by
    have := hD
    rw [Nat.card_eq_fintype_card, mul_assoc] at this
    exact this
  have hnum := bq4_numeric (Fintype.card S.GRes) (S.columnDim) (1 + 9 / S.b ^ 4) φ
    (finrank ℂ (LinearMap.range R)) (finrank ℂ A) (S.besselDegree * mass E 𝔰.r) hNpos (by positivity)
    (by positivity) hφ0 (by positivity) hdimA hD'
  have hme : S.mainEnergy = (S.columnDim : ℝ) ^ 2 / (S.besselDegree * mass E 𝔰.r) := rfl
  rw [hme] at hs
  have e9 : 9 / S.b ^ 4 = 9 * (S.b ^ 4)⁻¹ := by rw [div_eq_mul_inv]
  rw [hDeq]
  calc (finrank ℂ (U s) : ℝ) ≤ _ := hs
    _ ≤ (S.b ^ 4)⁻¹ * S.columnDim + 4 * ((S.b ^ 4)⁻¹ * S.columnDim) +
        S.columnDim * (1 + 9 / S.b ^ 4 + φ) / 2 := by gcongr
    _ = ((1 + φ) / 2 + 19 / 2 * (S.b ^ 4)⁻¹) * S.columnDim := by rw [e9]; ring

end Fill

section BadShare
open Polynomial Finset
variable {k : Type*} [Field k] [Finite k]

theorem bq4_mem_monics {r : ℕ} {c : k[X]} : c ∈ monicsOfDegree k r ↔ c.Monic ∧ c.natDegree = r := by
  unfold monicsOfDegree
  simp only [Set.mem_toFinset, Set.mem_setOf_eq]

theorem bq4_card_monics (r : ℕ) : (monicsOfDegree k r).card = Nat.card k ^ r := by
  rw [← Nat.card_eq_finsetCard]
  have e1 : {c // c ∈ monicsOfDegree k r} ≃ {c : k[X] // c.Monic ∧ c.natDegree = r} :=
    Equiv.subtypeEquivRight fun c => bq4_mem_monics
  have e2 := (monicEquivDegreeLT (R := k) r).trans (degreeLTEquiv k r).toEquiv
  rw [Nat.card_congr (e1.trans e2), Nat.card_fun, Nat.card_eq_fintype_card (α := Fin r), Fintype.card_fin]

/-- L'ensemble « mauvais » : polynômes unitaires de degré `r` divisibles par `X - a` (`a = 0` ou `a^M = 1`)
ou divisibles par un carré non trivial. -/
noncomputable def bq4Bad (k : Type*) [Field k] [Finite k] (M r : ℕ) : Finset k[X] :=
  (insert 0 (nthRoots M (1 : k)).toFinset).image₂ (fun a h => (X - C a) * h) (monicsOfDegree k (r - 1)) ∪
  (range r).biUnion fun d => (monicsOfDegree k ((r - d) / 2)).image₂ (fun g h => g ^ 2 * h) (monicsOfDegree k d)

theorem bq4_bad_card (M r : ℕ) (hr : 1 ≤ r) :
    (bq4Bad k M r).card ≤ (1 + M + r) * Nat.card k ^ (r - 1) := by
  have hq : 1 ≤ Nat.card k := Nat.card_pos
  unfold bq4Bad
  refine (card_union_le _ _).trans ?_
  have h1 : ((insert 0 (nthRoots M (1 : k)).toFinset).image₂ (fun a h => (X - C a) * h)
      (monicsOfDegree k (r - 1))).card ≤ (1 + M) * Nat.card k ^ (r - 1) := by
    refine (card_image₂_le _ _ _).trans ?_
    rw [bq4_card_monics]
    gcongr
    refine (card_insert_le _ _).trans ?_
    have := Multiset.toFinset_card_le (nthRoots M (1 : k))
    have h3 := this.trans (card_nthRoots M 1)
    omega
  have h2 : ((range r).biUnion fun d => (monicsOfDegree k ((r - d) / 2)).image₂ (fun g h => g ^ 2 * h)
      (monicsOfDegree k d)).card ≤ r * Nat.card k ^ (r - 1) := by
    refine card_biUnion_le.trans ?_
    refine (sum_le_card_nsmul _ _ (Nat.card k ^ (r - 1)) fun d hd => ?_).trans (by simp)
    refine (card_image₂_le _ _ _).trans ?_
    rw [bq4_card_monics, bq4_card_monics, ← pow_add]
    refine Nat.pow_le_pow_right hq ?_
    have := mem_range.1 hd
    omega
  calc _ ≤ (1 + M) * Nat.card k ^ (r - 1) + r * Nat.card k ^ (r - 1) := Nat.add_le_add h1 h2
    _ = _ := by ring

theorem bq4_label_of_not_bad {M r : ℕ} [NeZero M] (hr : 1 ≤ r) {c : k[X]} (hc : c ∈ monicsOfDegree k r)
    (hnb : c ∉ bq4Bad k M r) :
    IsLabel r c ∧ ∀ x : k, x ^ M = 1 → ¬ c.IsRoot x := by
  obtain ⟨hmon, hdeg⟩ := bq4_mem_monics.1 hc
  -- aucune racine dans `{0} ∪ μ_M`
  have hroot : ∀ a : k, (a = 0 ∨ a ^ M = 1) → ¬ c.IsRoot a := by
    intro a ha hr'
    apply hnb
    refine mem_union_left _ (mem_image₂.2 ⟨a, ?_, ?_⟩)
    · rcases ha with rfl | ha
      · exact mem_insert_self _ _
      · exact mem_insert_of_mem (Multiset.mem_toFinset.2 ((mem_nthRoots (NeZero.pos M)).2 ha))
    · obtain ⟨h, hh⟩ := dvd_iff_isRoot.2 hr'
      refine ⟨h, ?_, hh.symm⟩
      have hmh : h.Monic := Monic.of_mul_monic_left (monic_X_sub_C a) (hh ▸ hmon)
      refine bq4_mem_monics.2 ⟨hmh, ?_⟩
      have := Monic.natDegree_mul (monic_X_sub_C a) hmh
      rw [← hh, natDegree_X_sub_C, hdeg] at this
      omega
  refine ⟨⟨hmon, ?_, hdeg, ?_⟩, fun x hx => hroot x (Or.inr hx)⟩
  · -- sans facteur carré
    by_contra hns
    unfold Squarefree at hns
    push_neg at hns
    obtain ⟨x, ⟨y, hxy⟩, hxu⟩ := hns
    have hc0 : c ≠ 0 := hmon.ne_zero
    have hx0 : x ≠ 0 := fun h => hc0 (by rw [hxy, h]; ring)
    have hy0 : y ≠ 0 := fun h => hc0 (by rw [hxy, h]; ring)
    have hxdeg : 1 ≤ x.natDegree := by
      by_contra hlt
      have h0 : x.natDegree = 0 := by omega
      apply hxu
      rw [eq_C_of_natDegree_eq_zero h0]
      exact isUnit_C.2 (isUnit_iff_ne_zero.2 (fun h => hx0 (by rw [eq_C_of_natDegree_eq_zero h0, h, map_zero])))
    set a := x.leadingCoeff with ha
    have ha0 : a ≠ 0 := leadingCoeff_ne_zero.2 hx0
    have hdegc : r = 2 * x.natDegree + y.natDegree := by
      rw [← hdeg, hxy, natDegree_mul (mul_ne_zero hx0 hx0) hy0, natDegree_mul hx0 hx0]
      ring
    have hlc : a * a * y.leadingCoeff = 1 := by
      have := hmon.leadingCoeff
      rwa [hxy, leadingCoeff_mul, leadingCoeff_mul] at this
    set g : k[X] := C a⁻¹ * x with hg
    set h : k[X] := C (a ^ 2) * y with hh
    have hgmon : g.Monic := by
      show g.leadingCoeff = 1
      rw [hg, leadingCoeff_mul, leadingCoeff_C, ← ha, inv_mul_cancel₀ ha0]
    have hgdeg : g.natDegree = x.natDegree := by
      rw [hg, natDegree_C_mul (inv_ne_zero ha0)]
    have hhmon : h.Monic := by
      show h.leadingCoeff = 1
      rw [hh, leadingCoeff_mul, leadingCoeff_C, ← hlc]
      ring
    have hhdeg : h.natDegree = y.natDegree := by
      rw [hh, natDegree_C_mul (pow_ne_zero 2 ha0)]
    have hcg : c = g ^ 2 * h := by
      have hx' : x = C a * g := by
        rw [hg, ← mul_assoc, ← C_mul, mul_inv_cancel₀ ha0, C_1, one_mul]
      rw [hxy, hx', hh, C_pow]
      ring
    apply hnb
    refine mem_union_right _ (mem_biUnion.2 ⟨y.natDegree, mem_range.2 (by omega), mem_image₂.2 ⟨g, ?_, h, ?_, hcg.symm⟩⟩)
    · refine bq4_mem_monics.2 ⟨hgmon, ?_⟩
      rw [hgdeg]; omega
    · exact bq4_mem_monics.2 ⟨hhmon, hhdeg⟩
  · intro h0
    exact hroot 0 (Or.inl rfl) (by rwa [IsRoot.def, ← coeff_zero_eq_eval_zero])

/-- Un élément `ξ` d'une extension, racine du polynôme minimal irréductible `minpoly k ξ` : `ξ ^ (q^n) = ξ`
exactement quand le degré divise `n`. -/
theorem bq4_pow_card_pow_eq_self_iff {K : Type*} [Field K] [Algebra k K] (ξ : K) (hξ : IsIntegral k ξ) (n : ℕ) :
    ξ ^ (Nat.card k) ^ n = ξ ↔ (minpoly k ξ).natDegree ∣ n := by
  rw [(minpoly.irreducible hξ).natDegree_dvd_iff_dvd_X_pow_card_pow_sub_X, minpoly.dvd_iff]
  simp only [map_sub, map_pow, aeval_X]
  exact sub_eq_zero.symm

theorem bq4_card_primitive {r : ℕ} (hr : 1 < r) :
    Nat.totient (Nat.card k ^ r - 1) ≤
      r * ((monicsOfDegree k r).filter (IsPrimitiveLabel r)).card := by
  classical
  set q := Nat.card k with hq
  have hq2 : 2 ≤ q := Finite.one_lt_card
  have hqr : 1 ≤ q ^ r := Nat.one_le_pow _ _ (by omega)
  set K := AlgebraicClosure k
  -- le cardinal n'est pas nul dans K
  letI : Fintype k := Fintype.ofFinite k
  have hQ0 : NeZero (((q ^ r - 1 : ℕ)) : K) := by
    refine ⟨?_⟩
    intro h
    have hqk : (q : k) = 0 := by
      rw [hq, Nat.card_eq_fintype_card]; exact FiniteField.cast_card_eq_zero k
    have hqK : (q : K) = 0 := by
      have := congrArg (algebraMap k K) hqk
      rwa [map_natCast, map_zero] at this
    rw [Nat.cast_sub hqr, Nat.cast_pow, hqK, zero_pow (by omega), zero_sub, neg_eq_zero] at h
    rw [Nat.cast_one] at h
    exact one_ne_zero h
  -- une racine primitive existe
  haveI := hQ0
  obtain ⟨ζ, hζ⟩ := (IsSepClosed.hasEnoughRootsOfUnity K (q ^ r - 1)).prim
  have hcard : (primitiveRoots (q ^ r - 1) K).card = Nat.totient (q ^ r - 1) := hζ.card_primitiveRoots
  have hQpos : 0 < q ^ r - 1 := by
    have : 2 ^ 1 ≤ q ^ r := (Nat.pow_le_pow_left hq2 r).trans' (Nat.pow_le_pow_right (by norm_num) hr.le) |>.trans' (le_refl _)
    omega
  -- degré du polynôme minimal d'une racine primitive
  have hdeg : ∀ ξ : K, IsPrimitiveRoot ξ (q ^ r - 1) → (minpoly k ξ).natDegree = r := by
    intro ξ hξ
    have hint : IsIntegral k ξ := (IsAlgebraic.isIntegral (Algebra.IsAlgebraic.isAlgebraic ξ))
    have hξ0 : ξ ≠ 0 := hξ.ne_zero hQpos.ne'
    have h1 : ξ ^ q ^ r = ξ := by
      have := hξ.pow_eq_one
      calc ξ ^ q ^ r = ξ ^ (q ^ r - 1) * ξ := by rw [← pow_succ]; congr 1; omega
        _ = ξ := by rw [this, one_mul]
    have hd1 : (minpoly k ξ).natDegree ∣ r := (bq4_pow_card_pow_eq_self_iff ξ hint r).1 h1
    have h2 : ξ ^ q ^ (minpoly k ξ).natDegree = ξ := (bq4_pow_card_pow_eq_self_iff ξ hint _).2 dvd_rfl
    have hdpos : 0 < (minpoly k ξ).natDegree := minpoly.natDegree_pos hint
    have h3 : ξ ^ (q ^ (minpoly k ξ).natDegree - 1) = 1 := by
      have hqd : 1 ≤ q ^ (minpoly k ξ).natDegree := Nat.one_le_pow _ _ (by omega)
      have : ξ ^ (q ^ (minpoly k ξ).natDegree - 1) * ξ = ξ * 1 := by
        rw [← pow_succ, Nat.sub_add_cancel hqd, h2, mul_one]
      exact mul_right_cancel₀ hξ0 (by rw [this]; ring)
    have h4 : q ^ r - 1 ∣ q ^ (minpoly k ξ).natDegree - 1 := hξ.dvd_of_pow_eq_one _ h3
    have h5 : q ^ r - 1 ≤ q ^ (minpoly k ξ).natDegree - 1 := Nat.le_of_dvd (by
      have : 1 ≤ q ^ (minpoly k ξ).natDegree := Nat.one_le_pow _ _ (by omega)
      have h6 : 2 ≤ q ^ (minpoly k ξ).natDegree := (Nat.le_self_pow hdpos.ne' q).trans' hq2
      omega) h4
    have h7 : r ≤ (minpoly k ξ).natDegree := by
      by_contra hlt
      push_neg at hlt
      have : q ^ (minpoly k ξ).natDegree < q ^ r := Nat.pow_lt_pow_right (by omega) hlt
      have := Nat.one_le_pow r q (by omega)
      omega
    exact le_antisymm (Nat.le_of_dvd (by omega) hd1) h7
  set P := primitiveRoots (q ^ r - 1) K with hP
  have hPmem : ∀ ξ ∈ P, IsPrimitiveRoot ξ (q ^ r - 1) := fun ξ h => (mem_primitiveRoots hQpos).1 h
  have hmaps : ∀ ξ ∈ P, minpoly k ξ ∈ (monicsOfDegree k r).filter (IsPrimitiveLabel r) := by
    intro ξ hξ
    have hint : IsIntegral k ξ := (IsAlgebraic.isIntegral (Algebra.IsAlgebraic.isAlgebraic ξ))
    have hξ0 : ξ ≠ 0 := (hPmem ξ hξ).ne_zero hQpos.ne'
    have hirr := minpoly.irreducible hint
    refine mem_filter.2 ⟨bq4_mem_monics.2 ⟨minpoly.monic hint, hdeg ξ (hPmem ξ hξ)⟩,
      ⟨minpoly.monic hint, hirr.squarefree, hdeg ξ (hPmem ξ hξ), minpoly.coeff_zero_ne_zero hint hξ0⟩,
      hirr, ξ, minpoly.aeval k ξ, hPmem ξ hξ⟩
  have hfib : ∀ c ∈ (monicsOfDegree k r).filter (IsPrimitiveLabel r), (P.filter fun ξ => minpoly k ξ = c).card ≤ r := by
    intro c hc
    obtain ⟨hcm, hcp⟩ := mem_filter.1 hc
    obtain ⟨hcmon, hcdeg⟩ := bq4_mem_monics.1 hcm
    calc (P.filter fun ξ => minpoly k ξ = c).card ≤ (c.aroots K).toFinset.card := by
          refine card_le_card fun ξ hξ => ?_
          obtain ⟨-, hξc⟩ := mem_filter.1 hξ
          refine Multiset.mem_toFinset.2 ((mem_aroots).2 ⟨hcmon.ne_zero, ?_⟩)
          rw [← hξc]; exact minpoly.aeval k ξ
      _ ≤ Multiset.card (c.aroots K) := Multiset.toFinset_card_le _
      _ ≤ (c.map (algebraMap k K)).natDegree := card_roots' _
      _ = r := by rw [natDegree_map, hcdeg]
  calc Nat.totient (q ^ r - 1) = P.card := hcard.symm
    _ ≤ r * ((monicsOfDegree k r).filter (IsPrimitiveLabel r)).card :=
        card_le_mul_card_image_of_maps_to hmaps r hfib

section Final
open ComplexOrder

theorem bq4_coeff_one_gen {G : Type*} [Group G] (t : G) :
    (1 : MonoidAlgebra ℂ G).coeff t = if t = 1 then 1 else 0 := by
  rw [MonoidAlgebra.one_def, MonoidAlgebra.coeff_single, Finsupp.single_apply]
  simp only [eq_comm]

theorem bq4_term_lower {ι : Type*} [Fintype ι] {k : ι → Type*} [∀ w, Field (k w)] [∀ w, Finite (k w)]
    {n : Type*} [Fintype n] {q r : ℕ} (hq : ∀ w, Nat.card (k w) = q) (hr : Fintype.card n = r) (hrq : r ≤ q)
    (c : ∀ w, (k w)[X]) (hc : ∀ w, IsLabel r (c w)) :
    ∏ _w : ι, ((1 - (r : ℝ) / q) / (q : ℝ) ^ r) ≤ ((tupleIdem n c).coeff 1).re := by
  classical
  have key : (((∏ _w : ι, ((1 - (r : ℝ) / q) / (q : ℝ) ^ r) : ℝ)) : ℂ) ≤ (tupleIdem n c).coeff 1 := by
    have e : (tupleIdem n c).coeff 1 = ∏ w, (labelIdem n (c w)).coeff 1 := rfl
    rw [e, Complex.ofReal_prod]
    refine Finset.prod_le_prod₀ (fun w _ => ?_) (fun w _ => ?_)
    · have hq0 : (0:ℝ) < q := by
        have h1 : 1 < Nat.card (k w) := Finite.one_lt_card
        rw [hq w] at h1
        exact_mod_cast (by omega : 0 < q)
      have : (0:ℝ) ≤ (1 - (r : ℝ) / q) / (q : ℝ) ^ r := by
        apply div_nonneg _ (by positivity)
        rw [sub_nonneg, div_le_one hq0]; exact_mod_cast hrq
      exact_mod_cast this
    · have hl := (labelChar_degree_bounds (AlgebraicClosure (k w)) (hr ▸ hc w : IsLabel (Fintype.card n) (c w))
        (T := faithfulChar (k w))).2
      rw [hq w, hr] at hl
      refine hl.trans_eq ?_
      unfold labelIdem
      rw [if_pos (hr ▸ hc w), coeff_groupAlgElem]
      rfl
  have := (Complex.le_def.1 key).1
  rwa [Complex.ofReal_re] at this

theorem own_bad_share_le {n : Type*} {ι : Type*} [Fintype n] [Fintype ι] {k : ι → Type*}
    [∀ w, Field (k w)] [∀ w, Finite (k w)] {q M r f : ℕ} [NeZero M] (ε L : ℝ)
    (hq : ∀ w, Nat.card (k w) = q) (hr : Fintype.card n = r) (hf : Fintype.card ι = f)
    (hn : 1 < r) (h2 : r < q) (hε : ε ≤ 1) (hs : (1 + M + 2 * r) / q ≤ ε)
    (hL : 2 * r * (2 * (r * Real.log q) + 1) * L ≤ f) :
    ((1 - ∑ c ∈ goodTuples M r, tupleIdem (k := k) n c).coeff 1).re ≤ f * ε + Real.exp (-L) := by
  classical
  have h1 : 1 < q := hn.trans h2
  have hqR : (1:ℝ) < q := by exact_mod_cast h1
  have hrR : (1:ℝ) < r := by exact_mod_cast hn
  have hrqR : (r:ℝ) < q := by exact_mod_cast h2
  set m : ℝ := (1 - (r:ℝ) / q) / (q:ℝ) ^ r with hm
  have hm0 : 0 ≤ m := by
    apply div_nonneg _ (by positivity)
    rw [sub_nonneg, div_le_one (by linarith)]; exact hrqR.le
  set D : ℝ := 2 * r * (2 * (r * Real.log q) + 1) with hD
  have hlogq : 0 ≤ Real.log q := Real.log_nonneg hqR.le
  have hD1 : 1 ≤ D := by
    have : 1 ≤ (2 * (r * Real.log q) + 1) := by nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ r) hlogq]
    rw [hD]; nlinarith
  have hLf : L ≤ f := by
    have hf0 : (0:ℝ) ≤ f := Nat.cast_nonneg _
    by_contra hlt
    push Not at hlt
    nlinarith
  -- allowed labels, primitive labels, non-primitive labels
  set A : ∀ w : ι, Finset (k w)[X] := fun w => monicsOfDegree (k w) r with hA
  set U : ∀ w : ι, Finset (k w)[X] := fun w => A w \ bq4Bad (k w) M r with hU
  set Qn : ∀ w : ι, Finset (k w)[X] := fun w => (A w).filter fun c => ¬ IsPrimitiveLabel r c with hQn
  have hAcard : ∀ w, ((A w).card : ℝ) = (q:ℝ) ^ r := by
    intro w
    have := bq4_card_monics (k := k w) r
    rw [hq w] at this
    simp only [hA]; exact_mod_cast this
  have hpow : (q:ℝ) ^ r = q * (q:ℝ) ^ (r - 1) := by
    rw [← pow_succ']; congr 1; omega
  have hQp : (0:ℝ) < (q:ℝ) ^ (r - 1) := by positivity
  have hUb : ∀ w, 1 - ε ≤ ((U w).card : ℝ) * m := by
    intro w
    have hb := bq4_bad_card (k := k w) M r (by omega)
    rw [hq w] at hb
    have hsd : (A w).card - (bq4Bad (k w) M r).card ≤ (U w).card := Finset.le_card_sdiff _ _
    have hcU : (q:ℝ) ^ r - (1 + M + r) * (q:ℝ) ^ (r - 1) ≤ ((U w).card : ℝ) := by
      have h3 : (A w).card ≤ (U w).card + (bq4Bad (k w) M r).card := by omega
      have h4 : ((A w).card : ℝ) ≤ ((U w).card : ℝ) + ((bq4Bad (k w) M r).card : ℝ) := by exact_mod_cast h3
      have h5 : ((bq4Bad (k w) M r).card : ℝ) ≤ (1 + M + r) * (q:ℝ) ^ (r - 1) := by exact_mod_cast hb
      rw [hAcard w] at h4
      linarith
    have e1 : ((q:ℝ) ^ r - (1 + M + r) * (q:ℝ) ^ (r - 1)) * m = (1 - (1 + M + r) / q) * (1 - r / q) := by
      rw [hm, hpow]; field_simp
    have hab : (1 + M + 2 * r : ℝ) / q = (1 + M + r) / q + r / q := by rw [← add_div]; ring_nf
    have h5 : 0 ≤ ((1 + M + r : ℝ) / q) * (r / q) := by positivity
    calc 1 - ε ≤ (1 - (1 + M + r) / q) * (1 - r / q) := by nlinarith
      _ = _ := e1.symm
      _ ≤ _ := mul_le_mul_of_nonneg_right hcU hm0
  have hQb : ∀ w, ((Qn w).card : ℝ) * m ≤ 1 - L / f := by
    intro w
    have hfpos : (0:ℝ) < f := by
      have : 0 < Fintype.card ι := Fintype.card_pos_iff.2 ⟨w⟩
      rw [hf] at this; exact_mod_cast this
    set Pn : ℕ := ((A w).filter fun c => IsPrimitiveLabel r c).card with hPn
    have hsplit : Pn + (Qn w).card = (A w).card := Finset.card_filter_add_card_filter_not _
    have hQr : ((Qn w).card : ℝ) = (q:ℝ) ^ r - Pn := by
      have : ((Pn : ℝ)) + ((Qn w).card : ℝ) = ((A w).card : ℝ) := by exact_mod_cast hsplit
      rw [hAcard w] at this; linarith
    have hqr1 : (2:ℝ) ≤ (q:ℝ) ^ r := by
      calc (2:ℝ) ≤ q := by exact_mod_cast h1
        _ = (q:ℝ) ^ 1 := (pow_one _).symm
        _ ≤ (q:ℝ) ^ r := pow_le_pow_right₀ hqR.le (by omega)
    have htot : Nat.totient (q ^ r - 1) ≤ r * Pn := by
      have := bq4_card_primitive (k := k w) hn
      rw [hq w] at this
      exact this
    have hN : ((q ^ r - 1 : ℕ) : ℝ) = (q:ℝ) ^ r - 1 := by
      rw [Nat.cast_sub (Nat.one_le_pow _ _ (by omega))]; push_cast; ring
    have hNpos : 0 < q ^ r - 1 := by
      have : 2 ≤ q ^ r := by exact_mod_cast hqr1
      omega
    have hlt := le_totient_mul_log hNpos
    have hlog : Real.log ((q ^ r - 1 : ℕ) : ℝ) ≤ r * Real.log q := by
      rw [← Real.log_pow]
      refine Real.log_le_log (by rw [hN]; linarith) ?_
      rw [hN]; push_cast; linarith
    have hDP : (q:ℝ) ^ r ≤ D * Pn := by
      have h6 : ((Nat.totient (q ^ r - 1) : ℕ) : ℝ) ≤ r * Pn := by exact_mod_cast htot
      have h7 : (2 * Real.log ((q ^ r - 1 : ℕ) : ℝ) + 1) ≤ 2 * (r * Real.log q) + 1 := by linarith
      have h8 : 0 ≤ 2 * Real.log ((q ^ r - 1 : ℕ) : ℝ) + 1 := by
        have : 0 ≤ Real.log ((q ^ r - 1 : ℕ) : ℝ) := Real.log_nonneg (by rw [hN]; linarith)
        linarith
      have h9 : ((q ^ r - 1 : ℕ) : ℝ) ≤ (r * Pn) * (2 * (r * Real.log q) + 1) :=
        hlt.trans (mul_le_mul h6 h7 h8 (by positivity))
      rw [hN] at h9
      rw [hD]; nlinarith
    have hLD : L / f ≤ 1 / D := by
      rw [div_le_div_iff₀ hfpos (by linarith)]; linarith
    have hDP' : 1 / D ≤ Pn / (q:ℝ) ^ r := by
      rw [div_le_div_iff₀ (by linarith) (by linarith)]; linarith
    have hPle : (Pn : ℝ) ≤ (q:ℝ) ^ r := by
      have : (Pn : ℝ) ≤ ((A w).card : ℝ) := by exact_mod_cast (by omega : Pn ≤ (A w).card)
      rwa [hAcard w] at this
    have hmle : m ≤ 1 / (q:ℝ) ^ r := by
      rw [hm]
      apply div_le_div_of_nonneg_right _ (by positivity)
      have : (0:ℝ) ≤ r / q := by positivity
      linarith
    rw [hQr]
    calc ((q:ℝ) ^ r - Pn) * m ≤ ((q:ℝ) ^ r - Pn) * (1 / (q:ℝ) ^ r) :=
          mul_le_mul_of_nonneg_left hmle (by linarith)
      _ = 1 - Pn / (q:ℝ) ^ r := by field_simp
      _ ≤ 1 - L / f := by linarith
  -- l'assemblage
  set G : Finset (∀ w, (k w)[X]) := goodTuples M r with hG
  have hmem : ∀ c ∈ G, ∀ w, IsLabel r (c w) := by
    intro c hc w
    have hc' := hc
    simp only [hG, goodTuples, Finset.mem_filter] at hc'
    exact (hc'.2.1 w).1
  have hcoef : ((1 - ∑ c ∈ G, tupleIdem (k := k) n c).coeff 1).re = 1 - ∑ c ∈ G, ((tupleIdem n c).coeff 1).re := by
    have e : (1 - ∑ c ∈ G, tupleIdem (k := k) n c).coeff 1 = 1 - ∑ c ∈ G, (tupleIdem n c).coeff 1 := by
      rw [MonoidAlgebra.coeff_sub, Finsupp.sub_apply, MonoidAlgebra.coeff_sum, Finsupp.finset_sum_apply,
        bq4_coeff_one_gen, if_pos rfl]
    rw [e, Complex.sub_re, Complex.one_re, Complex.re_sum]
  have hlow : ∀ c ∈ G, m ^ f ≤ ((tupleIdem n c).coeff 1).re := by
    intro c hc
    have := bq4_term_lower hq hr h2.le c (hmem c hc)
    rwa [Finset.prod_const, Finset.card_univ, hf] at this
  have hsum : (G.card : ℝ) * m ^ f ≤ ∑ c ∈ G, ((tupleIdem n c).coeff 1).re := by
    have := Finset.card_nsmul_le_sum G (fun c => ((tupleIdem n c).coeff 1).re) (m ^ f) hlow
    rwa [nsmul_eq_mul] at this
  have hsub : Fintype.piFinset U ⊆ G ∪ Fintype.piFinset Qn := by
    intro c hc
    rw [Fintype.mem_piFinset] at hc
    by_cases hex : ∃ w, IsPrimitiveLabel r (c w)
    · refine mem_union_left _ ?_
      simp only [hG, goodTuples, Finset.mem_filter]
      refine ⟨Fintype.mem_piFinset.2 fun w => (mem_sdiff.1 (hc w)).1, fun w => ?_, hex⟩
      obtain ⟨hcw, hnb⟩ := mem_sdiff.1 (hc w)
      exact bq4_label_of_not_bad (by omega) hcw hnb
    · refine mem_union_right _ (Fintype.mem_piFinset.2 fun w => ?_)
      exact mem_filter.2 ⟨(mem_sdiff.1 (hc w)).1, fun hp => hex ⟨w, hp⟩⟩
  have hcard : ∏ w, ((U w).card : ℝ) ≤ (G.card : ℝ) + ∏ w, ((Qn w).card : ℝ) := by
    have h := (card_le_card hsub).trans (card_union_le _ _)
    rw [Fintype.card_piFinset, Fintype.card_piFinset] at h
    exact_mod_cast h
  have hpU : (1 - ε) ^ f ≤ ∏ w, (((U w).card : ℝ) * m) := by
    have := Finset.prod_le_prod₀ (s := (Finset.univ : Finset ι)) (f := fun _ => 1 - ε)
      (g := fun w => ((U w).card : ℝ) * m) (fun _ _ => by linarith) (fun w _ => hUb w)
    rwa [Finset.prod_const, Finset.card_univ, hf] at this
  have hpQ : ∏ w, (((Qn w).card : ℝ) * m) ≤ (1 - L / f) ^ f := by
    have := Finset.prod_le_prod₀ (s := (Finset.univ : Finset ι)) (f := fun w => ((Qn w).card : ℝ) * m)
      (g := fun _ => 1 - L / f) (fun w _ => by positivity) (fun w _ => hQb w)
    rwa [Finset.prod_const, Finset.card_univ, hf] at this
  have hpU' : ∏ w, (((U w).card : ℝ) * m) = (∏ w, ((U w).card : ℝ)) * m ^ f := by
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, hf]
  have hpQ' : ∏ w, (((Qn w).card : ℝ) * m) = (∏ w, ((Qn w).card : ℝ)) * m ^ f := by
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, hf]
  have hbern : 1 - f * ε ≤ (1 - ε) ^ f := by
    have := one_add_mul_sub_le_pow (a := 1 - ε) (by linarith) f
    linarith
  have hexp : (1 - L / f) ^ f ≤ Real.exp (-L) := Real.one_sub_div_pow_le_exp_neg hLf
  have hmf : 0 ≤ m ^ f := pow_nonneg hm0 f
  have hfin : (∏ w, ((U w).card : ℝ)) * m ^ f ≤ (G.card : ℝ) * m ^ f + (∏ w, ((Qn w).card : ℝ)) * m ^ f := by
    have := mul_le_mul_of_nonneg_right hcard hmf
    linarith
  rw [hcoef]
  linarith
end Final
end BadShare
end RHClosure

example : (type_of% @RHClosure.own_Fits_exists_translate_finrank_comap_le.{0}) =
    (type_of% @Filling.Fits.exists_translate_finrank_comap_le.{0}) := rfl

assert_avoids RHClosure.own_Fits_exists_translate_finrank_comap_le : Filling.Fits.exists_translate_finrank_comap_le
audit_external RHClosure.own_Fits_exists_translate_finrank_comap_le
#print axioms RHClosure.own_Fits_exists_translate_finrank_comap_le

example : (type_of% @RHClosure.own_bad_share_le.{0, 0, 0}) = (type_of% @bad_share_le.{0, 0, 0}) := rfl

assert_avoids RHClosure.own_bad_share_le : bad_share_le
audit_external RHClosure.own_bad_share_le
#print axioms RHClosure.own_bad_share_le
