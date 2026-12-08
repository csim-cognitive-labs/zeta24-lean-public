import Bridge.StepAK
import Bridge.StepBP6
import Bridge.StepBP7
import Bridge.StepBJ4
import Lib.General.LinearAlgebra.CommonEigenvectors
import Lib.Adelic.CuspForms.LevelForms
import New.Selmer.FitTwists
import New.Rows.HeckeValueHeight
import New.Rows.ComparisonForms

/-!
# E517 (BR7) : entrées externes de `own_heightLe_liftVolume_ratio`

* `own_exists_auerbach` : lemme d'Auerbach (maximisation du déterminant, formule de Cramer de Mathlib).
* `own_weylNormSq_nonneg`, `own_LevelForm_norm_map_inner_le` : positivité et Cauchy-Schwarz conjugué.
* `own_heightLe_inv_heckeValueProd_div` : sur notre calcul de hauteurs propre (`StepBP6`), copie propre de
  `own_IsFitFamily_heightLe_of_eq_zpow_mul` (sans l'instance externe `instFactPrimeValNat_lib`).
* `own_exists_comparison_forms` : formes de comparaison, assemblage en `have` nommés.
-/

set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3

section BR7auerbach
open Module Matrix Submodule Module.Basis
namespace RHClosure

theorem own_exists_auerbach {K U A L ι} [Field K] [AddCommGroup U] [Module K U] [Module.Finite K U]
    [Fintype ι] {_ : TopologicalSpace A} [CompactSpace A] [NormedField L] (b : Basis ι K U) (ℓ : A →
    Dual K U) (h : ∀ v, (∀ a, ℓ a v = 0) → v = 0) (φ : K →+* L) (hc : ∀ v, Continuous fun a ↦ φ
    (ℓ a v)) : ∃ᵉ (S : ι → A) (z), (∀ k, coord z k = ℓ (S k)) ∧ ∀ a k, ‖φ (ℓ a (z k))‖ ≤ 1 := by
  classical
  -- the matrix of the forms `ℓ (S k)` in the basis `b`
  let M : (ι → A) → Matrix ι ι K := fun S => Matrix.of fun k j => ℓ (S k) (b j)
  -- step 1 : some tuple of forms has nonzero determinant
  have h1 : ∃ S : ι → A, (M S).det ≠ 0 := by
    let r : A → (ι → K) := fun a j => ℓ a (b j)
    have hspan : Submodule.span K (Set.range r) = ⊤ := by
      by_contra hne
      obtain ⟨f, hf0, hf⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 hne)
      let v : ι → K := fun j => f (fun i => if j = i then 1 else 0)
      have hfv : ∀ x : ι → K, f x = ∑ j, v j * x j := by
        intro x
        rw [LinearMap.pi_apply_eq_sum_univ f x]
        exact Finset.sum_congr rfl fun j _ => by rw [smul_eq_mul, mul_comm]
      have hv : v ≠ 0 := by
        intro hv0
        apply hf0
        refine LinearMap.ext fun x => ?_
        rw [hfv x]
        simp [hv0]
      apply hv
      have hu : (∑ j, v j • b j) = 0 := by
        apply h
        intro a
        have := hf (Submodule.subset_span ⟨a, rfl⟩)
        rw [LinearMap.mem_ker, hfv] at this
        simpa [r, map_sum, mul_comm] using this
      funext j
      have := congrArg (fun u => b.repr u j) hu
      simp only [Basis.repr_sum_self, map_zero, Finsupp.coe_zero, Pi.zero_apply] at this
      exact this
    -- extract a basis of `ι → K` among the rows `r a`
    obtain ⟨B, hBsub, hBspan, hBli⟩ := exists_linearIndependent K (Set.range r)
    have hBtop : ⊤ ≤ Submodule.span K (Set.range (Subtype.val : B → (ι → K))) := by
      rw [Subtype.range_coe, hBspan, hspan]
    let bs : Basis B K (ι → K) := Basis.mk hBli hBtop
    have : Finite B := Module.Finite.finite_basis bs
    have : Fintype B := Fintype.ofFinite B
    have hcard : Fintype.card ι = Fintype.card B := by
      rw [← Module.finrank_eq_card_basis bs, Module.finrank_fintype_fun_eq_card]
    let e : ι ≃ B := Fintype.equivOfCardEq hcard
    have hpre : ∀ i : ι, ∃ a : A, r a = (e i).1 := fun i => hBsub (e i).2
    choose S hS using hpre
    refine ⟨S, ?_⟩
    have hrows : LinearIndependent K (M S).row := by
      have : (M S).row = fun i => (e i).1 := by
        funext i
        funext j
        simp only [Matrix.row, M, Matrix.of_apply]
        exact congrFun (hS i) j
      rw [this]
      exact hBli.comp e e.injective
    have hu := (Matrix.linearIndependent_row_iff_isUnit).1 hrows
    exact ((Matrix.isUnit_iff_isUnit_det _).1 hu).ne_zero
  obtain ⟨S0, hS0⟩ := h1
  -- step 2 : the maximiser of `‖φ (det)‖`
  have hcont : Continuous fun S : ι → A => ‖φ (M S).det‖ := by
    have hentry : ∀ k j : ι, Continuous fun S : ι → A => φ (ℓ (S k) (b j)) := fun k j =>
      (hc (b j)).comp (continuous_apply k)
    have hmat : Continuous fun S : ι → A => (φ.mapMatrix (M S)) := by
      refine continuous_matrix fun k j => ?_
      simpa [M] using hentry k j
    have := hmat.matrix_det
    refine continuous_norm.comp ?_
    simpa [RingHom.map_det] using this
  have hex : ∃ S : ι → A, ∀ T : ι → A, ‖φ (M T).det‖ ≤ ‖φ (M S).det‖ := by
    obtain ⟨S, -, hS⟩ := isCompact_univ.exists_isMaxOn ⟨S0, Set.mem_univ _⟩
      hcont.continuousOn
    exact ⟨S, fun T => hS (Set.mem_univ T)⟩
  obtain ⟨S, hSmax⟩ := hex
  have hdetS : (M S).det ≠ 0 := by
    intro h0
    have h2 := hSmax S0
    rw [h0, map_zero, norm_zero] at h2
    exact hS0 (by simpa using h2)
  have hφdet : 0 < ‖φ (M S).det‖ := norm_pos_iff.2 ((map_ne_zero φ).2 hdetS)
  -- step 3 : the basis `z` dual to the forms `ℓ (S k)`
  let N := M S
  have hNunit : IsUnit N := (Matrix.isUnit_iff_isUnit_det N).2 (isUnit_iff_ne_zero.2 hdetS)
  letI : Invertible N := Matrix.invertibleOfIsUnitDet N (isUnit_iff_ne_zero.2 hdetS)
  let eqv : U ≃ₗ[K] (ι → K) := b.equivFun.trans (Matrix.toLinearEquiv' N inferInstance)
  have heqv : ∀ (v : U) (k : ι), eqv v k = ℓ (S k) v := by
    intro v k
    have hv : v = ∑ j, b.repr v j • b j := (b.sum_repr v).symm
    conv_rhs => rw [hv]
    simp only [eqv, LinearEquiv.trans_apply, Matrix.toLinearEquiv'_apply, Matrix.toLin'_apply,
      Matrix.mulVec, dotProduct, Basis.equivFun_apply, map_sum, map_smul, smul_eq_mul, N, M,
      Matrix.of_apply]
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  let z : Basis ι K U := (Pi.basisFun K ι).map eqv.symm
  have hz : ∀ (v : U) (k : ι), z.repr v k = ℓ (S k) v := by
    intro v k
    have : z.repr v = (Pi.basisFun K ι).repr (eqv v) := by
      simp only [z, Basis.map_repr, LinearEquiv.trans_apply, LinearEquiv.symm_symm]
    rw [this]
    simpa using heqv v k
  have hcoord : ∀ k, z.coord k = ℓ (S k) := fun k => by
    refine LinearMap.ext fun v => ?_
    rw [Basis.coord_apply]
    exact hz v k
  refine ⟨S, z, hcoord, fun a k => ?_⟩
  -- step 4 : Cramer's rule
  have hexp : ∀ v, ℓ a v = ∑ i, ℓ a (z i) * ℓ (S i) v := by
    intro v
    conv_lhs => rw [← z.sum_repr v]
    simp only [map_sum, map_smul, smul_eq_mul]
    exact Finset.sum_congr rfl fun i _ => by rw [hz v i, mul_comm]
  have hupd : M (Function.update S k a) =
      (M S).updateRow k (∑ i, ℓ a (z i) • (M S) i) := by
    ext i j
    by_cases hik : i = k
    · subst hik
      simp only [M, Matrix.of_apply, Function.update_self, Matrix.updateRow_self, Finset.sum_apply,
        Pi.smul_apply, smul_eq_mul]
      exact hexp (b j)
    · simp only [M, Matrix.of_apply, Function.update_of_ne hik, Matrix.updateRow_ne hik]
  have hdet : (M (Function.update S k a)).det = ℓ a (z k) * (M S).det := by
    rw [hupd, Matrix.det_updateRow_sum, smul_eq_mul]
  have hle := hSmax (Function.update S k a)
  rw [hdet, map_mul, norm_mul] at hle
  by_contra hgt
  push_neg at hgt
  nlinarith


end RHClosure
end BR7auerbach

section BR7weyl
open LevelPlaces Finset Matrix ComplexOrder
namespace RHClosure
variable {E n : Type} [Field E] [CMType E] [Fintype n] {S : LevelPlaces E}
  {H : Subgroup (∀ i, GL n (ResField (S.placeAt i)))} {χ : H →* ℂ}
  {κ : NumberField.InfinitePlace E → ℕ → ℕ} {e : NumberField.InfinitePlace E → ℤ}

theorem own_weylNormSq_nonneg {Φ : Type} [Fintype Φ] {m : Φ → Type} [∀ τ, Fintype (m τ)] {κ : Φ → ℕ → ℕ}
    (ξ : WeylIndexFam m κ → ℂ) : 0 ≤ weylNormSq ξ := by
  have h := (weylGram_posDef (n := m) (κ := κ)).posSemidef.re_dotProduct_nonneg ξ
  exact h

theorem br7_posSemidef_cs {ι : Type} [Fintype ι] {M : Matrix ι ι ℂ} (h : M.PosSemidef)
    (x y : ι → ℂ) :
    ‖star x ⬝ᵥ M *ᵥ y‖ ^ 2 ≤ (star y ⬝ᵥ M *ᵥ y).re * (star x ⬝ᵥ M *ᵥ x).re := by
  let := M.toSeminormedAddCommGroup h
  let := M.toInnerProductSpace h
  have hcs := inner_mul_inner_self_le (𝕜 := ℂ) y x
  have e1 : ∀ a b : ι → ℂ, inner ℂ a b = star a ⬝ᵥ M *ᵥ b := fun a b => by
    first | rfl | exact dotProduct_comm _ _
  have hs : ‖star y ⬝ᵥ M *ᵥ x‖ = ‖star x ⬝ᵥ M *ᵥ y‖ := by
    rw [← e1, ← e1]; exact norm_inner_symm _ _
  rw [e1, e1, e1, e1, hs, ← sq] at hcs
  exact hcs

theorem br7_term (σ : ℂ ≃+* ℂ) (u v : WeylIndex n κ → ℂ) :
    ‖σ (gramForm u v)‖ ≤ √(weylNormSq (σ ∘ v)) *
      √(weylNormSq (((starRingAut.trans σ).trans starRingAut) ∘ u)) := by
  have h1 : σ (gramForm u v) = star (((starRingAut.trans σ).trans starRingAut) ∘ u) ⬝ᵥ
      (weylGramOver (R := ℂ)).mulVec (σ ∘ v) := by
    rw [gramForm_apply]
    simp only [dotProduct, mulVec, map_sum, map_mul, Pi.star_apply, Function.comp_apply]
    simp only [weylGramOver, Matrix.map_apply, map_intCast, RingEquiv.trans_apply, starRingAut_apply, star_star]
  have h2 := br7_posSemidef_cs (weylGram_posDef (n := fun _ => n) (κ := κ)).posSemidef (((starRingAut.trans σ).trans starRingAut) ∘ u) (σ ∘ v)
  rw [h1]
  have hA : weylNormSq (σ ∘ v) = (star (σ ∘ v) ⬝ᵥ (weylGramOver (R := ℂ)) *ᵥ (σ ∘ v)).re := rfl
  have hB : weylNormSq (((starRingAut.trans σ).trans starRingAut) ∘ u) =
      (star (((starRingAut.trans σ).trans starRingAut) ∘ u) ⬝ᵥ (weylGramOver (R := ℂ)) *ᵥ
        (((starRingAut.trans σ).trans starRingAut) ∘ u)).re := rfl
  rw [hA, hB, ← Real.sqrt_mul (by
    simpa using (weylGram_posDef (n := fun _ => n) (κ := κ)).posSemidef.re_dotProduct_nonneg _)]
  exact Real.le_sqrt_of_sq_le h2

theorem br7_weighted_cs {ι : Type} [Fintype ι] (w : ι → ℚ) (hw : ∀ i, 0 ≤ w i) (z : ι → ℂ)
    (A B : ι → ℝ) (hA : ∀ i, 0 ≤ A i) (hB : ∀ i, 0 ≤ B i)
    (hz : ∀ i, ‖z i‖ ≤ √(A i) * √(B i)) :
    ‖∑ i, (w i : ℂ) * z i‖ ≤ √(∑ i, (w i : ℝ) * A i) * √(∑ i, (w i : ℝ) * B i) := by
  have hwr : ∀ i, (0 : ℝ) ≤ (w i : ℝ) := fun i => by exact_mod_cast hw i
  have hterm : ∀ i, ‖(w i : ℂ) * z i‖ ≤ √((w i : ℝ) * A i) * √((w i : ℝ) * B i) := by
    intro i
    rw [norm_mul, Real.sqrt_mul (hwr i), Real.sqrt_mul (hwr i)]
    have hnw : ‖(w i : ℂ)‖ = (w i : ℝ) := by
      rw [show ((w i : ℚ) : ℂ) = (((w i : ℚ) : ℝ) : ℂ) by norm_cast, Complex.norm_real,
        Real.norm_of_nonneg (hwr i)]
    rw [hnw]
    calc (w i : ℝ) * ‖z i‖ ≤ (w i : ℝ) * (√(A i) * √(B i)) := mul_le_mul_of_nonneg_left (hz i) (hwr i)
      _ = √(w i : ℝ) * √(A i) * (√(w i : ℝ) * √(B i)) := by
        have : √(w i : ℝ) * √(w i : ℝ) = (w i : ℝ) := Real.mul_self_sqrt (hwr i)
        calc (w i : ℝ) * (√(A i) * √(B i)) = (√(w i : ℝ) * √(w i : ℝ)) * (√(A i) * √(B i)) := by rw [this]
          _ = _ := by ring
  calc ‖∑ i, (w i : ℂ) * z i‖ ≤ ∑ i, ‖(w i : ℂ) * z i‖ := norm_sum_le _ _
    _ ≤ ∑ i, √((w i : ℝ) * A i) * √((w i : ℝ) * B i) := Finset.sum_le_sum fun i _ => hterm i
    _ ≤ _ := Real.sum_sqrt_mul_sqrt_le _ (fun i => mul_nonneg (hwr i) (hA i))
          (fun i => mul_nonneg (hwr i) (hB i))

theorem own_norm_map_inner_le (φ φ' : S.LevelForm H χ κ e) (σ : ℂ ≃+* ℂ) :
    ‖σ (inner ℂ φ' φ)‖ ≤ √(φ.normSqAt σ) *
      √(φ'.normSqAt ((starRingAut.trans σ).trans starRingAut)) := by
  simp only [inner, LevelForm.innerAt_eq_stdClassSum, LevelForm.normSqAt, classSum,
    finsum_eq_sum_of_fintype, map_sum]
  simp only [Rat.smul_def, map_mul, map_ratCast, inv_one]
  refine br7_weighted_cs (ι := DoubleCoset.Quotient (stdSpace E n).Γf (levelOf S.placeAt H)) (fun x => ((Nat.card (classAut stdRatPoints (levelOf S.placeAt H)
    (Quotient.out x)) : ℕ) : ℚ)⁻¹) (fun x => by positivity) _ (fun x => weylNormSq (σ ∘ φ.1.1 (Quotient.out x)))
    (fun x => weylNormSq (((starRingAut.trans σ).trans starRingAut) ∘ φ'.1.1 (Quotient.out x)))
    (fun x => own_weylNormSq_nonneg _) (fun x => own_weylNormSq_nonneg _) fun x => ?_
  exact br7_term σ _ _

end RHClosure
end BR7weyl

section BR7heights
attribute [-instance] complexPlace instSecondCountableTopologyComplex_lib instContinuousAddComplex_lib
  instValuativeArcComplex
attribute [-instance] IsAICLocal.toIsDomain instIsAICLocal instIsAICOfIsAlgClosed
attribute [-instance] instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_lib instFactPrimeValNat_lib
open AutChar DoubleCoset Finset Fintype LValueData Matrix LevelPlaces Real Data.Pair
namespace RHClosure
variable {P} {D : Data P}

theorem br7_HeightLe_prod {ι : Type*} {s : Finset ι} {c : ι → ℝ} {y : ι → PrimePadicIso → ℂ}
    (h : ∀ i ∈ s, HeightLe (c i) (y i)) : HeightLe (∑ i ∈ s, c i) (∏ i ∈ s, y i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using own_HeightLe_one_zero_clean
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    exact own_HeightLe_mul_clean (h a (Finset.mem_insert_self a s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem br7_norm_natCast_padicAlgCl {l : ℕ} [Fact l.Prime] (n : ℕ) (h : l.Coprime n) :
    ‖((n : ℕ) : PadicAlgCl l)‖ = 1 := by
  have h1 := norm_algebraMap' (PadicAlgCl l) (n : ℚ_[l])
  rw [map_natCast] at h1
  rw [h1]
  exact Padic.norm_natCast_eq_one_iff.2 h

/-- Copie propre (sans l'instance externe `instFactPrimeValNat_lib`) de
`own_IsFitFamily_heightLe_of_eq_zpow_mul` de `StepBQ2`. -/
theorem own_IsFitFamily_heightLe_of_eq_zpow_mul_clean {c c' : ℝ} {y y' : PrimePadicIso → ℂ}
    {θ : PrimePadicIso → D.MFoldTwist} (o : D.IsFitFamily θ) (h : HeightLe c y) (hc : c ≤ c')
    (hy : ∀ ι, y' ι ≠ 0 → ∃ k : ℤ, y' ι = ((θ ι).levelNorm : ℂ) ^ k * y ι) : HeightLe c' y' := by
  refine own_HeightLe_mono_clean h hc fun ι => ?_
  by_cases h0 : y' ι = 0
  · rw [h0, map_zero, norm_zero]; exact norm_nonneg _
  · obtain ⟨k, hk⟩ := hy ι h0
    have hN : ‖ι.2 ((θ ι).levelNorm : ℂ)‖ = 1 := by
      haveI : Fact (Nat.Prime ι.1.1) := ⟨ι.1.2⟩
      rw [map_natCast]
      exact br7_norm_natCast_padicAlgCl _ (o.1 ι)
    rw [hk, map_mul, map_zpow₀, norm_mul, norm_zpow, hN, _root_.one_zpow, one_mul]

theorem br7_identity {θ : PrimePadicIso → D.MFoldTwist} (j : D.LiftIndex) (ι : PrimePadicIso) :
    ((Data.heckeValueProd j ((θ ι).powTwist j) / Data.heckeValueProd j 1)⁻¹ : ℂ) ≠ 0 →
    ∃ k : ℤ, ((Data.heckeValueProd j ((θ ι).powTwist j) / Data.heckeValueProd j 1)⁻¹ : ℂ) =
      (((θ ι).levelNorm : ℕ) : ℂ) ^ k *
      ((∏ z ∈ Finset.Ioc (7 * (D.m / 2)) D.heckeCount,
          (((Data.linePair j none).lowerPoint z).ratio ((θ ι).powTwist j))⁻¹) *
        ∏ x ∈ Finset.univ.sigma (fun s : Option ℤˣ => Finset.Ioc 0 (Option.elim s (7 * (D.m / 2)) D.eSign)),
          (((Data.linePair j x.1).lowerPoint x.2).ratio ((θ ι).powTwist j) (x.1.getD 1))⁻¹) ^ 2 := by
  intro hne
  have hfac : ∀ ϑ : D.Twist, Data.heckeValueProd j ϑ = ∏ i : Option ℤˣ,
      ((ϑ.levelNorm : ℂ) ^ (Data.linePair j i).z ^ 2 *
        (lValueProd {w | D.IsChosen w} (Data.linePair j i).ν⁻¹ (Data.linePair j i).z *
          ∏ z ∈ Finset.Icc 1 (Data.linePair j i).z,
            (((Data.linePair j i).lowerPoint z).ratio ϑ.toTameChar (i.getD 1)) ^ 2)) := by
    intro ϑ
    unfold Data.heckeValueProd
    refine Finset.prod_congr rfl fun i _ => ?_
    have := Data.Pair.lValueProd_eq (Data.linePair j i) (i.getD 1) ϑ.toTameChar
    exact this
  -- abbreviations
  set N : ℂ := (((θ ι).levelNorm : ℕ) : ℂ) with hN
  let L : Option ℤˣ → ℂ := fun i => lValueProd {w | D.IsChosen w} (Data.linePair j i).ν⁻¹ (Data.linePair j i).z
  let ρ : Option ℤˣ → ℕ → ℂ := fun i z => ((Data.linePair j i).lowerPoint z).ratio ((θ ι).powTwist j).toTameChar (i.getD 1)
  have hρ1 : ∀ (i : Option ℤˣ) (z : ℕ),
      ((Data.linePair j i).lowerPoint z).ratio (1 : D.Twist).toTameChar (i.getD 1) = 1 := by
    intro i z
    have h0 := (Data.Pair.ratio_ne_zero_and_real (p := (Data.linePair j i).lowerPoint z) (ϑ := (1 : D.Twist).toTameChar) (s := i.getD 1)).1
    simp only [Data.Pair.ratio] at h0 ⊢
    simp [Data.twist_one_spec] at h0 ⊢
    exact h0
  let R : Option ℤˣ → ℂ := fun i => ∏ z ∈ Finset.Icc 1 (Data.linePair j i).z, ρ i z ^ 2
  have hN1 : (((1 : D.Twist).levelNorm : ℕ) : ℂ) = 1 := by
    simp [Data.twist_one_spec]
  have hDen : Data.heckeValueProd j 1 = ∏ i, L i := by
    rw [hfac 1]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [hN1, one_pow, one_mul]
    simp only [hρ1, one_pow, Finset.prod_const_one, mul_one, L]
  have hNum : Data.heckeValueProd j ((θ ι).powTwist j) =
      N ^ (∑ i, (Data.linePair j i).z ^ 2) * ((∏ i, L i) * ∏ i, R i) := by
    rw [hfac ((θ ι).powTwist j), Finset.prod_congr rfl (fun i _ => by rw [show ((((θ ι).powTwist j).levelNorm : ℕ) : ℂ) = N from rfl]),
      Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  have hLne : ∏ i, L i ≠ 0 := by
    intro h0
    apply hne
    rw [hNum, hDen, h0]
    simp
  have hρne : ∀ i z, ρ i z ≠ 0 := fun i z =>
    (Data.Pair.ratio_ne_zero_and_real (p := (Data.linePair j i).lowerPoint z)
      (ϑ := ((θ ι).powTwist j).toTameChar) (s := i.getD 1)).1
  -- reindexing of the exponents-2 products
  have hz0 : (Data.linePair j none).z = D.heckeCount := rfl
  have hzs : ∀ s : ℤˣ, (Data.linePair j (some s)).z = D.eSign s := fun s => rfl
  have hle : 7 * (D.m / 2) ≤ D.heckeCount := by unfold Data.heckeCount; omega
  have hA : (∏ z ∈ Finset.Ioc 0 (7 * (D.m / 2)), ρ none z) * (∏ z ∈ Finset.Ioc (7 * (D.m / 2)) D.heckeCount, ρ none z)
      = ∏ z ∈ Finset.Icc 1 D.heckeCount, ρ none z := by
    rw [Finset.prod_Ioc_consecutive _ (Nat.zero_le _) hle]
    rfl
  have hB : (∏ x ∈ Finset.univ.sigma (fun s : Option ℤˣ => Finset.Ioc 0 (Option.elim s (7 * (D.m / 2)) D.eSign)),
        ρ x.1 x.2) = (∏ z ∈ Finset.Ioc 0 (7 * (D.m / 2)), ρ none z) *
        ∏ s : ℤˣ, ∏ z ∈ Finset.Ioc 0 (D.eSign s), ρ (some s) z := by
    rw [Finset.prod_sigma, Fintype.prod_option]
    rfl
  have hRprod : ∏ i, R i = ((∏ z ∈ Finset.Ioc (7 * (D.m / 2)) D.heckeCount, ρ none z) *
      ∏ x ∈ Finset.univ.sigma (fun s : Option ℤˣ => Finset.Ioc 0 (Option.elim s (7 * (D.m / 2)) D.eSign)),
        ρ x.1 x.2) ^ 2 := by
    rw [Fintype.prod_option, hB]
    simp only [R, hz0, hzs, Finset.prod_pow, ← hA]
    have hI : ∀ n : ℕ, Finset.Icc 1 n = Finset.Ioc 0 n := fun n => by ext; simp [Nat.succ_le_iff]
    simp only [hI]
    ring
  -- conclusion
  have hDne : ∏ i, L i ≠ 0 := hLne
  refine ⟨-(∑ i, (Data.linePair j i).z ^ 2 : ℕ), ?_⟩
  rw [hNum, hDen, hRprod]
  have hinv : (∏ z ∈ Finset.Ioc (7 * (D.m / 2)) D.heckeCount, (ρ none z)⁻¹) *
      (∏ x ∈ Finset.univ.sigma (fun s : Option ℤˣ => Finset.Ioc 0 (Option.elim s (7 * (D.m / 2)) D.eSign)),
        (ρ x.1 x.2)⁻¹) = ((∏ z ∈ Finset.Ioc (7 * (D.m / 2)) D.heckeCount, ρ none z) *
        ∏ x ∈ Finset.univ.sigma (fun s : Option ℤˣ => Finset.Ioc 0 (Option.elim s (7 * (D.m / 2)) D.eSign)),
          ρ x.1 x.2)⁻¹ := by
    rw [Finset.prod_inv_distrib, Finset.prod_inv_distrib, mul_inv]
  have hcancel : ∀ a b : ℂ, a * ((∏ i, L i) * b) / (∏ i, L i) = a * b := fun a b => by
    field_simp
  rw [show ((∑ i, (Data.linePair j i).z ^ 2 : ℕ) : ℤ) = ((∑ i, (Data.linePair j i).z ^ 2 : ℕ) : ℤ) from rfl,
    _root_.zpow_neg, zpow_natCast]
  change _ = _ * (((∏ z ∈ Finset.Ioc (7 * (D.m / 2)) D.heckeCount, (ρ none z)⁻¹) *
      (∏ x ∈ Finset.univ.sigma (fun s : Option ℤˣ => Finset.Ioc 0 (Option.elim s (7 * (D.m / 2)) D.eSign)),
        (ρ x.1 x.2)⁻¹))) ^ 2
  rw [hinv, hcancel, mul_inv, inv_pow]

theorem own_heightLe_inv_heckeValueProd_div {θ} (hf : D.IsFitFamily θ) (j : D.LiftIndex) :
    HeightLe (10 * D.m * D.x ^ 999 + D.k * (6 * D.B₀ - D.dirCost)) fun ι ↦
      (Data.heckeValueProd j ((θ ι).powTwist j) / Data.heckeValueProd j 1)⁻¹ := by
  let pN : Finset ℕ := Finset.Ioc (7 * (D.m / 2)) D.heckeCount
  let sg : Finset ((_ : Option ℤˣ) × ℕ) := Finset.univ.sigma (fun s : Option ℤˣ => Finset.Ioc 0 (Option.elim s (7 * (D.m / 2)) D.eSign))
  have hNone : HeightLe (∑ z ∈ pN, (6 * D.B₀ - D.dirCost))
      (∏ z ∈ pN, fun ι : PrimePadicIso => (((Data.linePair j none).lowerPoint z).ratio ((θ ι).powTwist j))⁻¹) :=
    br7_HeightLe_prod fun z _ => Data.heightLe_inv_ratio hf j ((Data.linePair j none).lowerPoint z)
      (by simp [Data.Pair.IsRankOne, Data.Pair.HasLiftRank, Data.Pair.lowerPoint, Data.linePair]; grind [Data.heckeCount, Data.le_m])
  have hSig : HeightLe (∑ x ∈ sg, D.x ^ 999)
      (∏ x ∈ sg, fun ι : PrimePadicIso => (((Data.linePair j x.1).lowerPoint x.2).ratio ((θ ι).powTwist j) (x.1.getD 1))⁻¹) :=
    br7_HeightLe_prod fun x _ => hf.3 j _ (x.1.getD 1)
      (by cases x.1 <;> exact Data.omega_zpow_ne_one _ (by simp [Int.natAbs_mul]; grind))
  have hprod := own_HeightLe_pow_clean (own_HeightLe_mul_clean hNone hSig) 2
  have hcost : (((2 : ℕ) : ℝ)) * ((∑ z ∈ pN, (6 * D.B₀ - D.dirCost)) + ∑ x ∈ sg, D.x ^ 999) ≤
      10 * D.m * D.x ^ 999 + D.k * (6 * D.B₀ - D.dirCost) := by
    have hcp : pN.card * 2 = D.k := by
      simp only [pN, Nat.card_Ioc]
      unfold Data.heckeCount
      obtain ⟨a, ha⟩ := Data.k_even (D := D)
      omega
    have hcs : sg.card * 2 = 10 * D.m := by
      have huniv : (Finset.univ : Finset ℤˣ) = {1, -1} := by
        ext u
        simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
        exact Int.units_eq_one_or u
      simp only [sg, Finset.card_sigma, Nat.card_Ioc]
      rw [Fintype.sum_option, huniv, Finset.sum_pair (by decide)]
      simp only [Option.elim, Data.eSign]
      obtain ⟨a, ha⟩ := Data.m_even (D := D)
      have hm1 : ¬ ((-1 : ℤˣ) = 1) := by decide
      simp only [if_true, hm1, if_false]
      omega
    have hcp' : (pN.card : ℝ) * 2 = D.k := by exact_mod_cast hcp
    have hcs' : (sg.card : ℝ) * 2 = 10 * D.m := by exact_mod_cast hcs
    simp only [Finset.sum_const, nsmul_eq_mul]
    push_cast
    have e1 : (pN.card : ℝ) * 2 * (6 * D.B₀ - D.dirCost) = D.k * (6 * D.B₀ - D.dirCost) := by rw [hcp']
    have e2 : (sg.card : ℝ) * 2 * D.x ^ 999 = 10 * D.m * D.x ^ 999 := by rw [hcs']
    linarith [e1, e2]
  refine own_IsFitFamily_heightLe_of_eq_zpow_mul_clean hf hprod hcost fun ι hne => ?_
  obtain ⟨k, hk⟩ := br7_identity (θ := θ) j ι hne
  refine ⟨k, ?_⟩
  rw [hk]
  simp only [Pi.pow_apply, Pi.mul_apply, Finset.prod_apply]
  rfl

end RHClosure
end BR7heights

section BR7comparison
noncomputable section
open Finset Real ComplexConjugate Data WeilData Submodule Function.Embedding MeasureTheory LinearMap
  Fintype LevelPlaces AuxPair
namespace RHClosure
variable {P} {D : Data P} (j : D.LiftIndex)

theorem own_exists_comparison_forms : ∃ (γ : _ → ℂ) (A : Tables j →ₗ[ℂ] D.goodForms _) (gl : ∀ _, _
    →ₗ[ℂ] _), (∀ ϑ, γ ϑ ≠ 0 ∧ ‖γ ϑ / γ 1‖ ^ 2 = Data.heckeValueProd j ϑ / Data.heckeValueProd j 1) ∧
  (∀ ϑ : D.Twist, (D.goodLift ϑ j).adjoint ∘ₗ gl ϑ = γ ϑ • A) ∧ Function.Surjective A ∧ (∀ (ϑ :
  D.Twist) y, AuxPair.IsTested _ D.e₀ (D.goodLift ϑ j).rangeᗮ (gl ϑ (A.adjoint y))) ∧
  (∀ ϑ ζ l [Fact l.Prime] (φ : PadicPlace l), l.Coprime ϑ.levelNorm → (∀ a, weylGauge (ι :=
  ⟨φ.ιₚ.comp conj⟩) _ 0 a.2.out (star (ζ a)) ≤ 1) → gl ϑ ζ ∈ LevelForm.integralForms φ) ∧ ∀ ζ σ,
  smallHookNumber j * (gl 1 ζ).normSqAt σ ≤ exp (2 * (D.r * D.B₀)) * ∑ a, weylNormSq (σ ∘ ζ a) := by
  choose C κ hn e0 using cosetKernelSum_eq_fNatural (a := D.CarrierIndex ⊕ BigIndex j) j
  -- (1) specialise the kernel-sum identity to the matrices `fromCols 1 0` and `stackOverGenScalar`
  have e : ∀ ϑ i g, D.fNatural j i g = κ ϑ * cosetKernelSum _ (bigChar ϑ.toTameChar j)
      ((splittingV j ϑ).stackOverGenScalar i.1) (.trans inl inl) (lineMultiplier ϑ.toTameChar j i) g := by
    intro ϑ i g
    exact e0 ϑ (.fromCols 1 0) i g ((splittingV j ϑ).stackOverGenScalar i.1)
      (by erw [Matrix.fromCols_mul_fromRows, Matrix.zero_mul]; simp)
  -- (2) the constants κ ϑ do not vanish: otherwise F♮ = 0 and the rows would have rank 0
  have hκ : ∀ ϑ, κ ϑ ≠ 0 := by
    intro ϑ h0
    apply own_finrank_rows_ne_zero D
    change D.rowDim = 0
    rw [own_finrank_rows_eq_finrank_goodForms D j]
    refine finrank_zero_iff_forall_zero.2 fun F => ?_
    refine eq_zero_of_integral_fNatural_tableTheta F fun i ζ => ?_
    simp [e ϑ, h0]
  -- (3) the identity `U` relating the adjoints of the comparison forms at ϑ and at 1
  have U : ∀ ϑ F ζ, conj (κ ϑ) * inner ℂ F ((D.goodLift ϑ.toTameChar j).adjoint (comparisonForm j ϑ ζ)) =
      Nat.card (splittingV j 1).congruenceGroup * D.gProd ^ (splittingV j 1).loss * conj (lineScale j).1 *
      ∑ i, conj (glueLattice j 1 i).1.weilScalar *
      ∫ g, conj (F.1.1 g * D.fNatural j i g) * tableTheta j (ζ ⟨i, ·⟩) g ∂(D.spaceW j).quotMeasure :=
    fun ϑ => inner_adjoint_comparisonForm j ϑ (e ϑ)
  -- (4) the constants: C and the Hecke value products do not vanish
  have hCne : ∀ ϑ, C / Data.heckeValueProd j ϑ ≠ 0 := fun ϑ => by
    rw [← hn ϑ]
    exact pow_ne_zero _ (by exact_mod_cast (norm_ne_zero_iff.2 (hκ ϑ)))
  have hC : C ≠ 0 := fun h => hCne 1 (by rw [h, zero_div])
  have hH : ∀ ϑ, Data.heckeValueProd j ϑ ≠ 0 := fun ϑ h => hCne ϑ (by rw [h, div_zero])
  have hγ1 : conj (κ 1 / κ 1) = 1 := by rw [div_self (hκ 1), map_one]
  refine ⟨fun ϑ => conj (κ 1 / κ ϑ), (D.goodLift (1 : D.Twist).toTameChar j).adjoint ∘ₗ
    comparisonForm j 1, comparisonForm j, fun ϑ => ⟨?_, ?_⟩, fun ϑ => ?_, ?_, ?_,
    comparisonForm_mem_integralForms j, normSqAt_comparisonForm_le j⟩
  · exact (map_ne_zero _).2 (div_ne_zero (hκ 1) (hκ ϑ))
  · have hnorm : ‖conj (κ 1 / κ ϑ) / conj (κ 1 / κ 1)‖ = ‖κ 1‖ / ‖κ ϑ‖ := by
      rw [hγ1, div_one, RCLike.norm_conj, norm_div]
    show ((‖conj (κ 1 / κ ϑ) / conj (κ 1 / κ 1)‖ : ℝ) : ℂ) ^ 2 = _
    rw [hnorm, Complex.ofReal_div, div_pow, hn 1, hn ϑ]
    have := hH 1
    have := hH ϑ
    field_simp
  · refine LinearMap.ext fun ζ => ext_inner_left ℂ fun F => ?_
    have hk : conj (κ ϑ) ≠ 0 := (map_ne_zero _).2 (hκ ϑ)
    have hU := (U ϑ F ζ).trans (U 1 F ζ).symm
    simp only [LinearMap.comp_apply, LinearMap.smul_apply, inner_smul_right]
    rw [map_div₀, div_mul_eq_mul_div, eq_div_iff hk]
    linear_combination hU
  · refine LinearMap.range_eq_top.1 (Submodule.orthogonal_eq_bot_iff.1 (bot_unique fun F m => ?_))
    refine eq_zero_of_integral_fNatural_tableTheta F fun i ζ => ?_
    let ζ' : Tables j := WithLp.toLp 2 fun b => ite (b.1 = i) ζ 0 b.2
    have h1 : inner ℂ F ((D.goodLift (1 : D.Twist).toTameChar j).adjoint (comparisonForm j 1 ζ')) = 0 :=
      inner_eq_zero_symm.1 (m _ ⟨ζ', rfl⟩)
    have h2 := (U 1 F ζ').symm.trans (mul_eq_zero_of_right _ h1)
    rw [Fintype.sum_eq_single i (by simp +contextual [tableTheta, ← modKernelBilin_apply, ζ'])] at h2
    simpa [(lineScale j).2.1, DividedLattice.weilScalar, NeZero.ne, ζ'] using h2
  · intro ϑ F w hw hS Ξ m
    rw [← adjoint_inner_left, adjoint_inner_right, inner_eq_zero_symm]
    have hU := U 1 F ((comparisonForm j ϑ).adjoint Ξ)
    simpa [hκ, tableTheta_adjoint_eq_zero _ _ m] using hU

end RHClosure
end
end BR7comparison

universe br7u1 br7u2 br7u3 br7u4 br7u5

example : (type_of% @RHClosure.own_exists_auerbach.{br7u1, br7u2, br7u3, br7u4, br7u5}) =
    (type_of% @exists_auerbach.{br7u1, br7u2, br7u3, br7u4, br7u5}) := rfl
example : (type_of% @RHClosure.own_weylNormSq_nonneg) = (type_of% @weylNormSq_nonneg) := rfl
example : (type_of% @RHClosure.own_norm_map_inner_le) = (type_of% @LevelPlaces.LevelForm.norm_map_inner_le) := rfl
example : (type_of% @RHClosure.own_heightLe_inv_heckeValueProd_div) =
    (type_of% @Data.heightLe_inv_heckeValueProd_div) := rfl
example : (type_of% @RHClosure.own_IsFitFamily_heightLe_of_eq_zpow_mul_clean) =
    (type_of% @Data.IsFitFamily.heightLe_of_eq_zpow_mul) := rfl
example : (type_of% @RHClosure.own_exists_comparison_forms) = (type_of% @exists_comparison_forms) := rfl

assert_avoids RHClosure.own_exists_auerbach : exists_auerbach
assert_avoids RHClosure.own_weylNormSq_nonneg : weylNormSq_nonneg
assert_avoids RHClosure.own_norm_map_inner_le : LevelPlaces.LevelForm.norm_map_inner_le
assert_avoids RHClosure.own_heightLe_inv_heckeValueProd_div : Data.heightLe_inv_heckeValueProd_div
assert_avoids RHClosure.own_heightLe_inv_heckeValueProd_div : Data.IsFitFamily.heightLe_of_eq_zpow_mul
assert_avoids RHClosure.own_IsFitFamily_heightLe_of_eq_zpow_mul_clean : Data.IsFitFamily.heightLe_of_eq_zpow_mul
assert_avoids RHClosure.own_exists_comparison_forms : exists_comparison_forms

audit_external RHClosure.own_exists_auerbach
audit_external RHClosure.own_weylNormSq_nonneg
audit_external RHClosure.own_norm_map_inner_le
audit_external RHClosure.own_IsFitFamily_heightLe_of_eq_zpow_mul_clean
audit_external RHClosure.own_heightLe_inv_heckeValueProd_div
audit_external RHClosure.own_exists_comparison_forms
#print axioms RHClosure.own_exists_auerbach
#print axioms RHClosure.own_weylNormSq_nonneg
#print axioms RHClosure.own_norm_map_inner_le
#print axioms RHClosure.own_IsFitFamily_heightLe_of_eq_zpow_mul_clean
#print axioms RHClosure.own_heightLe_inv_heckeValueProd_div
#print axioms RHClosure.own_exists_comparison_forms
