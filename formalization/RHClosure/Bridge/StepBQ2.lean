import Bridge.StepAK
import Bridge.StepBK1
import Bridge.StepBJ1
import Bridge.StepBP7
import New.Rows.LiftVolumeHeight

/-!
# E516 (BQ2) : `Data.heightLe_liftVolume_ratio` par notre calcul des hauteurs

`RHClosure.own_heightLe_liftVolume_ratio` a l'énoncé de `Data.heightLe_liftVolume_ratio`
(New/Rows/LiftVolumeHeight.lean du paquet externe GRH, Levent Alpöge avec Claude, Apache 2.0), sans l'appeler.
-/

set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3

open Module ComplexConjugate Finset Function PolyRep IsAlgClosed LinearMap Matrix NumberField
  AuxPair Real Space LevelPlaces.LevelForm Data

section BQ2lin

variable {T U V} [NormedAddCommGroup T] [InnerProductSpace ℂ T] [Module.Finite ℂ T]
  [NormedAddCommGroup U] [InnerProductSpace ℂ U] [Module.Finite ℂ U] [NormedAddCommGroup V]
  [InnerProductSpace ℂ V] [Module.Finite ℂ V] {gl : T →ₗ[ℂ] V} {u : U →ₗ[ℂ] V} {A} {γ : ℂ} (k : ℂ)

namespace RHClosure

theorem own_adjoint_comp_eq_conj_smul (h : u.adjoint ∘ₗ gl = γ • A) :
    gl.adjoint ∘ₗ u = conj γ • A.adjoint := by
  have h1 : (u.adjoint ∘ₗ gl).adjoint = gl.adjoint ∘ₗ u := by
    rw [LinearMap.adjoint_comp, LinearMap.adjoint_adjoint]
  have h2 : (γ • A).adjoint = conj γ • A.adjoint := by
    exact map_smulₛₗ (LinearMap.adjoint (𝕜 := ℂ) (E := T) (F := U)) γ A
  rw [← h1, h, h2]


theorem own_det_compressedGramOp : u.normDet ^ 2 * (compressedGramOp k u.range gl).det =
    k ^ finrank ℂ u.range * (gl.adjoint ∘ₗ u).normDet ^ 2 := by
  -- the restriction of gl* to the range L of u
  set L : Submodule ℂ V := u.range with hL
  set R : L →ₗ[ℂ] T := gl.adjoint.domRestrict L with hR
  -- pr_L ∘ gl is the adjoint of R
  have hpr : (L.orthogonalProjectionOnto.toLinearMap ∘ₗ gl) = R.adjoint := by
    rw [eq_adjoint_iff]
    intro x y
    simp only [LinearMap.coe_comp, Function.comp_apply, hR, LinearMap.domRestrict_apply]
    change inner ℂ (L.orthogonalProjectionOnto (gl x)) y = _
    rw [Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right, LinearMap.adjoint_inner_right]
  have hcg : compressedGramOp k L gl = k • (R.adjoint ∘ₗ R) := by
    rw [compressedGramOp, hpr]
  have h1 : (gl.adjoint ∘ₗ u).normDet = R.normDet * u.normDet := normDet_comp u gl.adjoint
  have h2 : ((R.normDet ^ 2 : ℝ) : ℂ) = (R.adjoint ∘ₗ R).det := normDet_sq R
  rw [hcg, LinearMap.det_smul, ← h2, h1]
  push_cast
  ring


end RHClosure
end BQ2lin

namespace RHClosure

theorem bq2_norm_det_le_of_eigen {L : Type*} [AddCommGroup L] [Module ℂ L] [FiniteDimensional ℂ L]
    (F : End ℂ L) (σ : ℂ ≃+* ℂ) {B : ℝ}
    (h : ∀ α : ℂ, Module.End.HasEigenvalue F α → ‖σ α‖ ≤ B) :
    ‖σ (LinearMap.det F)‖ ≤ B ^ finrank ℂ L := by
  have hc : Multiset.card F.charpoly.roots = finrank ℂ L := by
    rw [← LinearMap.charpoly_natDegree, ← IsAlgClosed.card_roots_eq_natDegree]
  let f : ℂ →*₀ ℝ := normHom.comp (σ : ℂ →+* ℂ).toMonoidWithZeroHom
  have hf : ∀ x, f x = ‖σ x‖ := fun x => rfl
  have e1 : ‖σ F.charpoly.roots.prod‖ = (F.charpoly.roots.map f).prod := by
    rw [← map_multiset_prod f F.charpoly.roots]; rfl
  rw [End.det_eq_prod_roots_charpoly_of_splits (IsAlgClosed.splits _), e1, ← hc]
  refine Multiset.prod_map_le_pow_card (fun x _ => by rw [hf]; exact norm_nonneg _) fun α hα => ?_
  rw [hf]
  exact h α ((Module.End.hasEigenvalue_iff_isRoot_charpoly F α).2 (Polynomial.mem_roots'.1 hα).2)


theorem bq2_rayleigh_numeric {k N E s X a1 a2 : ℝ} (hk : 0 < k) (hN : 0 < N) (hE : 0 ≤ E)
    (h1 : k * a1 ≤ E * N) (h2 : k * a2 ≤ E * N) (hX : X ≤ √a1 * √a2) (hs : s * N = k * X) :
    s ≤ E := by
  have hb : 0 ≤ E * N / k := by positivity
  have h1' : a1 ≤ E * N / k := by rw [le_div_iff₀ hk]; linarith
  have h2' : a2 ≤ E * N / k := by rw [le_div_iff₀ hk]; linarith
  have hroot : √a1 * √a2 ≤ E * N / k :=
    calc √a1 * √a2 ≤ √(E * N / k) * √(E * N / k) :=
          mul_le_mul (Real.sqrt_le_sqrt h1') (Real.sqrt_le_sqrt h2') (Real.sqrt_nonneg _)
            (Real.sqrt_nonneg _)
      _ = E * N / k := Real.mul_self_sqrt hb
  have : s * N ≤ E * N := by
    calc s * N = k * X := hs
      _ ≤ k * (E * N / k) := mul_le_mul_of_nonneg_left (hX.trans hroot) hk.le
      _ = E * N := by field_simp
  exact le_of_mul_le_mul_right this hN
/-- The determinant of the compressed Gram operator in a basis `z` of `L` whose coordinate
functionals are `x ↦ ⟨g k, gl* x⟩` is the determinant of the pairing matrix `⟨gl (g a), pr_L gl gl* (k z_b)⟩`. -/
theorem bq2_det_eq_det_pairing {T V : Type*} [NormedAddCommGroup T] [InnerProductSpace ℂ T]
    [FiniteDimensional ℂ T] [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
    (gl : T →ₗ[ℂ] V) (L : Submodule ℂ V) (k : ℂ) {d : ℕ} (z : Basis (Fin d) ℂ L) (g : Fin d → T)
    (e : ∀ a, z.coord a = innerₛₗ ℂ (g a) ∘ₗ gl.adjoint.domRestrict L) :
    LinearMap.det (compressedGramOp k L gl) =
      (Matrix.of fun a b => inner ℂ (gl (g a))
        (L.starProjection (gl (gl.adjoint ((k • z b : L) : V))))).det := by
  rw [← LinearMap.det_toMatrix z (compressedGramOp k L gl)]
  congr 1
  ext a b
  have h1 : ((compressedGramOp k L gl) (z b) : V) =
      L.starProjection (gl (gl.adjoint ((k • z b : L) : V))) := by
    simp only [compressedGramOp, LinearMap.smul_apply, LinearMap.comp_apply,
      LinearMap.domRestrict_apply, Submodule.coe_smul, map_smul]
    rfl
  rw [LinearMap.toMatrix_apply, ← Basis.coord_apply, e a, LinearMap.comp_apply,
    LinearMap.domRestrict_apply, Matrix.of_apply]
  change inner ℂ (g a) (gl.adjoint ((compressedGramOp k L gl) (z b) : V)) = _
  rw [LinearMap.adjoint_inner_right, h1]
theorem bq2_norm_natCast_padicAlgCl {l : ℕ} [Fact l.Prime] (n : ℕ) (h : l.Coprime n) :
    ‖((n : ℕ) : PadicAlgCl l)‖ = 1 := by
  have h1 := norm_algebraMap' (PadicAlgCl l) (n : ℚ_[l])
  rw [map_natCast] at h1
  rw [h1]
  exact Padic.norm_natCast_eq_one_iff.2 h

theorem own_IsFitFamily_heightLe_of_eq_zpow_mul {P} {D : Data P} {c c' : ℝ} {y y' : PrimePadicIso → ℂ}
    {θ : PrimePadicIso → D.MFoldTwist} (o : D.IsFitFamily θ) (h : HeightLe c y) (hc : c ≤ c')
    (hy : ∀ ι, y' ι ≠ 0 → ∃ k : ℤ, y' ι = ((θ ι).levelNorm : ℂ) ^ k * y ι) : HeightLe c' y' := by
  refine own_HeightLe_mono h hc fun ι => ?_
  by_cases h0 : y' ι = 0
  · rw [h0, map_zero, norm_zero]; exact norm_nonneg _
  · obtain ⟨k, hk⟩ := hy ι h0
    have hN : ‖ι.2 ((θ ι).levelNorm : ℂ)‖ = 1 := by
      rw [map_natCast]
      exact bq2_norm_natCast_padicAlgCl _ (o.1 ι)
    rw [hk, map_mul, map_zpow₀, norm_mul, norm_zpow, hN, _root_.one_zpow, one_mul]



section BQ2arch

variable {P} {D : Data P} {j : D.LiftIndex} {ϑ : D.Twist} {gl : Tables j →ₗ[ℂ]
  (D.auxPair ϑ.toTameChar j).FormV} {L : Submodule ℂ (D.auxPair ϑ.toTameChar j).FormV} {β}

theorem eigen_bound (sep : ∀ z : L, gl.adjoint z = 0 → z = 0)
  (tst : ∀ (z : SubmoduleElem L), (D.auxPair ϑ.toTameChar j).IsTested D.e₀ Lᗮ (gl ((adjoint gl) z)))
  (e : L = (D.goodLift ϑ j).range) (S : ∀ ζ σ,
  smallHookNumber j * (gl ζ).normSqAt σ ≤ exp β * ∑ a, weylNormSq (σ ∘ ζ a)) (σ : ℂ ≃+* ℂ)
  (α : ℂ) (z : SubmoduleElem L) (hz : (compressedGramOp (smallHookNumber j) L gl).HasEigenvector α z) :
  ‖σ α‖ ≤ exp β := by
  obtain ⟨w, hw, t⟩ := (frequently_isSplit_notMem_places (D.auxPair ϑ j)).exists
  set ζ : Tables j := gl.adjoint z.1 with hζ
  set ζ' : Tables j := .toLp 2 fun x => star ∘ σ.symm ∘ star ∘ σ ∘ ζ.ofLp x with hζ'
  set k : ℝ := (smallHookNumber j : ℝ) with hk
  have hk0 : 0 < k := by
    rw [hk]; exact_mod_cast hookNumber_pos
  -- (A) the eigen-equation read in V
  have hA : α • z.1 = (k : ℂ) • L.starProjection (gl ζ) := by
    have h1 := congrArg Subtype.val hz.apply_eq_smul
    have h2 : ((compressedGramOp (smallHookNumber j) L gl) z).1 = (k : ℂ) • L.starProjection (gl ζ) := by
      simp only [compressedGramOp, LinearMap.smul_apply, LinearMap.comp_apply,
        LinearMap.domRestrict_apply, Submodule.coe_smul]
      have hkc : ((k : ℝ) : ℂ) = ((smallHookNumber j : ℤ) : ℂ) := by rw [hk]; push_cast; rfl
      rw [hkc]
      rfl
    rw [h2] at h1
    exact h1.symm
  -- (D) the pairing of ζ' with ζ
  have hD : σ (inner ℂ ζ' ζ) = ((∑ i, weylNormSq (σ ∘ ζ.ofLp i) : ℝ) : ℂ) := by
    simp only [inner, dotProduct, mulVec, map_apply, Complex.star_def, Pi.star_apply,
      Function.comp_apply, RingHomCompTriple.comp_apply, RingHom.id_apply, map_sum, map_mul,
      map_intCast, RingEquiv.apply_symm_apply, Complex.ofReal_sum, coe_weylNormSq,
      mul_comm (conj _), ζ']
  -- (H) positivity of the norm of ζ
  have hNpos : 0 < ∑ i, weylNormSq (σ ∘ ζ.ofLp i) := by
    have hζne : ζ ≠ 0 := fun h0 => hz.2 (sep z h0)
    obtain ⟨i, hi⟩ : ∃ i, ζ.ofLp i ≠ 0 := by
      by_contra hcon
      push Not at hcon
      exact hζne (PiLp.ext hcon)
    refine Finset.sum_pos' (fun a _ => weylNormSq_nonneg _) ⟨i, mem_univ i, ?_⟩
    refine weylGram_posDef.re_dotProduct_pos ?_
    intro h0
    apply hi
    exact funext fun x => (by simpa using congrFun h0 x : ζ.ofLp i x = 0)
  set N : ℝ := ∑ i, weylNormSq (σ ∘ ζ.ofLp i) with hN
  -- (E) both sides of the eigen-equation tested against gl ζ'
  have hE1 : σ (inner ℂ (gl ζ') (α • z.1)) = σ α * (N : ℂ) := by
    rw [inner_smul_right, map_mul, ← LinearMap.adjoint_inner_right gl ζ' z.1, hD]
  have hE2 : σ (inner ℂ (gl ζ') ((k : ℂ) • L.starProjection (gl ζ))) =
      (k : ℂ) * σ (inner ℂ (gl ζ') (L.starProjection (gl ζ))) := by
    rw [inner_smul_right, map_mul]
    congr 1
    have : (k : ℂ) = ((smallHookNumber j : ℤ) : ℂ) := by rw [hk]; push_cast; rfl
    rw [this, map_intCast]
  have hE : ‖σ α‖ * N = k * ‖σ (inner ℂ (gl ζ') (L.starProjection (gl ζ)))‖ := by
    have := congrArg (‖·‖) (hE1.symm.trans ((congrArg (fun v => σ (inner ℂ (gl ζ') v)) hA).trans hE2))
    simp only [norm_mul, Complex.norm_real, Real.norm_of_nonneg hNpos.le,
      Complex.norm_real, Real.norm_of_nonneg hk0.le] at this
    exact this
  -- (G) the three norm estimates
  have hCS := norm_map_inner_le (σ := σ) (φ := L.starProjection (gl ζ)) (φ' := gl ζ')
  have hP := AuxPair.normSqAt_starProjection_le (σ := σ) _ hw t
    D.isCentralProj_e₀ (e ▸ D.range_goodLift_le fun _ _ a _ k m ↦ ⟨D.range_tupleIdem_le k m,
    heckePolyOnForms_testValue_eq_zero _ _ (D.lifts_auxLift _ a.2)⟩) (tst z)
  have hS1 := S ζ σ
  have hS2 := S ζ' ((starRingAut.trans σ).trans starRingAut)
  have hsum2 : ∑ a, weylNormSq (⇑((starRingAut.trans σ).trans starRingAut) ∘ ζ'.ofLp a) = N := by
    refine Finset.sum_congr rfl fun a _ => ?_
    congr 1
    funext x
    simp [ζ']
  rw [hsum2] at hS2
  exact bq2_rayleigh_numeric hk0 hNpos (Real.exp_pos β).le
    (le_trans (mul_le_mul_of_nonneg_left hP hk0.le) hS1) hS2 hCS hE



end BQ2arch

section BQ2pa

variable {P} {D : Data P} {j : D.LiftIndex} {ϑ : D.Twist} {gl : Tables j →ₗ[ℂ]
  (D.auxPair ϑ.toTameChar j).FormV} {L : Submodule ℂ _} {β} (sep : ∀ z : L, gl.adjoint z = 0 → z = 0)
  (tst : ∀ (z : SubmoduleElem L), (D.auxPair ϑ.toTameChar j).IsTested D.e₀ Lᗮ (gl ((adjoint gl) z)))

include sep tst in
theorem own_norm_det_compressedGramOp_arch_le (e : L = (D.goodLift ϑ j).range) (S : ∀ ζ σ,
  smallHookNumber j * (gl ζ).normSqAt σ ≤ exp β * ∑ a, weylNormSq (σ ∘ ζ a)) (σ : ℂ ≃+* ℂ) : ‖σ
  (compressedGramOp (smallHookNumber j) L gl).det‖ ≤ exp (finrank ℂ L * β) := by
  rw [Real.exp_nat_mul]
  refine bq2_norm_det_le_of_eigen _ σ fun α hα => ?_
  obtain ⟨z, hz⟩ := hα.exists_hasEigenvector
  exact eigen_bound sep tst e S σ α z hz

include sep tst in
theorem own_norm_det_compressedGramOp_padic_le (ι : PrimePadicIso) (int : ∀ ζ (φ : PadicPlace ι.1),
  (∀ a, weylGauge (ι := ⟨φ.ιₚ.comp conj⟩) _ 0
  a.2.out (star (ζ a)) ≤ 1) → gl ζ ∈ integralForms φ) (h : DenominatorLe ι.2 _ D.e₀ L β) :
  ‖ι.2 (compressedGramOp (smallHookNumber j) L gl).det‖ ≤ exp (finrank ℂ L * (D.r * β)) := by
  choose δ hγ _ using fun c : D.SmallClasses ↦ exists_mul_mem_integralAbove ι.1 c.out 1
  let f (a : _ × _) : Tables j := .toLp 2 fun b ↦ (star (weightRep _ 0 _ (δ b.2)⁻¹
    (star (((ite (b = a.1) (of fun i k ↦ fockPairing ℤ (nablaBasis ℤ _ _ i)
    (nablaBasis ℤ _ (untwistedAuxPair j).colsMinus k)) 0).map (↑)).col a.2))) :)
  have Y a ζ : inner ℂ (f a) ζ = smallHookNumber j * conj (weightRep _ 0 _ (δ a.1.2) (star (ζ a.1))
    a.2) := by erw [PiLp.inner_apply, Fintype.sum_eq_single a.1, show inner .. = gramForm _ _ from
    dotProduct_comm .., ← conj_gramForm, ← star_star (R := _ → ℂ) (ζ _), ← gramForm_map_weightRep
    (e := 0) conj (δ a.1.2)] <;> simp +contextual [f, comp_def, gramForm_apply, ← mulVec_single_one,
    -mulVec_single, ← map_mul_intCast, weylGram_mul_fockPairing, ← diagonal_intCast]
  choose c z e hz using exists_auerbach (finBasis ..) (fun a ↦ innerₛₗ ℂ (f a) ∘ₗ
    gl.adjoint.domRestrict _) (fun v h ↦ sep v (PiLp.ext fun c ↦ star_injective (R := _ → ℂ)
    ((Representation.apply_bijective ..).1 (by ext; simpa [Y] using h (c, _)))))
    (complexToCp ι.2) fun _ ↦ continuous_bot
  have hdet := bq2_det_eq_det_pairing gl L (smallHookNumber j : ℂ) z (f ∘ c) e
  have hy : ∀ (a : Fin (finrank ℂ L)) (φ : PadicPlace ι.1), gl (f (c a)) ∈ integralForms φ := by
    intro a φ
    apply int
    intro a'
    rw [← weylGauge_embFin, @weylGauge_le_one_iff (hk := hγ _)]
    simp only [star_star, Representation.self_inv_apply, Pi.star_apply, col_apply, map_apply,
      star_intCast, map_intCast, IsUltrametricDist.norm_intCast_le_one, implies_true, f]
  have hy' : ∀ a : Fin (finrank ℂ L), gl (gl.adjoint (((smallHookNumber j : ℂ) • z a : L) : _)) ∈
      integralForms ⟨(algebraMap _ ℂ_[ι.1]).comp ι.2.toRingHom⟩ := by
    intro a
    apply int
    intro a'
    rw [← weylGauge_embFin, @weylGauge_le_one_iff (hk := hγ _)]
    simpa only [RingEquiv.toRingHom_eq_coe, SetLike.val_smul, map_smul, PiLp.smul_apply, star_smul,
      star_intCast, Pi.smul_apply, smul_eq_mul, RingHom.coe_comp, RingHom.coe_coe,
      Function.comp_apply, map_mul, map_intCast, norm_mul, norm_algebraMap', coe_comp,
      coe_innerₛₗ_apply, Y, domRestrict_apply] using fun i ↦ hz (_, i) a
  have key := h (finrank ℂ L) rfl (fun a => gl (f (c a)))
    (fun a => gl (gl.adjoint (((smallHookNumber j : ℂ) • z a : L) : _))) hy
    (fun a => ⟨hy' a, tst _⟩)
  rw [card_rowIndex D] at key
  rw [hdet]
  exact key

end BQ2pa

theorem bq2_heightLe_of_bounds {c a : ℝ} {e : ℕ → ℝ} {u1 : ℂ} {uf : PrimePadicIso → ℂ}
    (h1 : u1 ≠ 0) (arch : ∀ σ : ℂ ≃+* ℂ, ‖σ u1‖ ≤ Real.exp a)
    (pad : ∀ ι : PrimePadicIso, ‖ι.2 (uf ι)‖ ≤ Real.exp (e ι.1))
    (tail : ∀ᶠ M in Filter.atTop, a + ∑ l ∈ range M with l.Prime, e l ≤ c) :
    HeightLe c (fun ι => uf ι / u1) := by
  refine ⟨u1, a, e, h1, arch, fun ι => ?_, tail⟩
  have : u1 * (uf ι / u1) = uf ι := by field_simp
  rw [this]; exact pad ι

theorem bq2_ratio_alg {a1 a2 u1 u2 h K c1 c2 w : ℂ} (n : ℕ) (hh : h ≠ 0) (hK : K ≠ 0)
    (hc1 : c1 ≠ 0) (hc2 : c2 ≠ 0) (hu1 : u1 ≠ 0) (hu2 : u2 ≠ 0)
    (V1 : a1 * u1 = h ^ n * (c1 ^ n * K) ^ 2) (V2 : a2 * u2 = h ^ n * (c2 ^ n * K) ^ 2)
    (hw : w = (c2 / c1) ^ 2) : a1 / a2 = u2 / u1 * (w⁻¹) ^ n := by
  have e1 : a1 = h ^ n * (c1 ^ n * K) ^ 2 / u1 := by field_simp; linear_combination V1
  have e2 : a2 = h ^ n * (c2 ^ n * K) ^ 2 / u2 := by field_simp; linear_combination V2
  have ew : (w⁻¹) ^ n = (c1 ^ n) ^ 2 / (c2 ^ n) ^ 2 := by
    have hq : w⁻¹ = (c1 / c2) ^ 2 := by rw [hw, ← inv_pow, inv_div]
    rw [hq, ← pow_mul, mul_comm 2 n, pow_mul, div_pow, div_pow]
  rw [e1, e2, ew]
  field_simp

theorem own_heightLe_liftVolume_ratio {P} {D : Data P} {θ} (O : D.IsFitFamily θ) (j : D.LiftIndex) :
  HeightLe (D.rowDim * (D.k * (D.logB * D.B₀ - D.dirCost))) fun ι ↦
  D.liftVolume 1 j / D.liftVolume (θ ι) j := by
  obtain ⟨β, hβsum, hβden⟩ := O.denominator_le j
  obtain ⟨γ, A, gl, hγ, ad, sur, tst0, int, S⟩ := exists_comparison_forms j
  set n : ℕ := finrank ℂ (D.goodForms (D.spaceW j)) with hn
  have hrow : D.rowDim = n := own_finrank_rows_eq_finrank_goodForms D j
  have hinj : ∀ ϑ : D.TameChar, Function.Injective (D.goodLift ϑ j) := fun ϑ =>
    (D.auxLift_injective (ϑ := ϑ) (j := j)).comp (Submodule.injective_subtype _)
  have hd : ∀ ϑ : D.TameChar, finrank ℂ (D.goodLift ϑ j).range = n := fun ϑ =>
    LinearMap.finrank_range_of_inj (hinj ϑ)
  have hone : (1 : D.MFoldTwist).pow j = TameChar.one := by
    rw [TameChar.pow]; congr <;> apply one_pow
  -- (1) the comparison forms see the tested vectors G y
  have tst : ∀ (ϑ : D.Twist) (y : D.goodForms (D.spaceW j)),
      (D.auxPair ϑ.toTameChar j).IsTested D.e₀ (D.goodLift ϑ.toTameChar j).rangeᗮ
        (gl ϑ ((gl ϑ).adjoint (D.goodLift ϑ.toTameChar j y))) := by
    intro ϑ y
    have e : (gl ϑ).adjoint (D.goodLift ϑ.toTameChar j y) = A.adjoint (conj (γ ϑ) • y) := by
      have := LinearMap.congr_fun (own_adjoint_comp_eq_conj_smul (ad ϑ)) y
      simpa only [LinearMap.comp_apply, LinearMap.smul_apply, map_smul] using this
    rw [e]
    exact tst0 ϑ _
  -- (2) the determinants u ϑ
  let u : D.Twist → ℂ := fun ϑ =>
    (compressedGramOp (smallHookNumber j) (D.goodLift ϑ.toTameChar j).range (gl ϑ)).det
  have hhook : ((smallHookNumber j : ℤ) : ℂ) ≠ 0 := by
    exact_mod_cast hookNumber_ne_zero
  have hKne : (A.adjoint).normDet ≠ 0 := by
    rw [Ne, normDet_eq_zero_iff_ker_ne_bot, not_not, ← orthogonal_range, range_eq_top.2 sur]
    exact Submodule.top_orthogonal_eq_bot
  have V : ∀ ϑ : D.Twist, ((D.goodLift ϑ.toTameChar j).normDet : ℂ) ^ 2 * u ϑ =
      ((smallHookNumber j : ℤ) : ℂ) ^ n * ((‖γ ϑ‖ ^ n * (A.adjoint).normDet : ℝ) : ℂ) ^ 2 := by
    intro ϑ
    have h1 := own_det_compressedGramOp (smallHookNumber j : ℂ) (u := D.goodLift ϑ.toTameChar j)
      (gl := gl ϑ)
    rw [hd, own_adjoint_comp_eq_conj_smul (ad ϑ), normDet_smul] at h1
    simp only [RCLike.norm_conj] at h1
    exact h1
  have hu : ∀ ϑ : D.Twist, u ϑ ≠ 0 := by
    intro ϑ h0
    have h1 := V ϑ
    rw [h0, mul_zero] at h1
    have hg : ((‖γ ϑ‖ ^ n * (A.adjoint).normDet : ℝ) : ℂ) ≠ 0 := by
      have : ‖γ ϑ‖ ^ n * (A.adjoint).normDet ≠ 0 :=
        mul_ne_zero (pow_ne_zero _ (norm_ne_zero_iff.2 (hγ ϑ).1)) hKne
      exact_mod_cast this
    exact mul_ne_zero (pow_ne_zero _ hhook) (pow_ne_zero _ hg) h1.symm
  -- (3) separation: gl* is injective on the range of the lift
  have sep : ∀ ϑ : D.Twist, ∀ z : SubmoduleElem (D.goodLift ϑ.toTameChar j).range,
      (gl ϑ).adjoint z.1 = 0 → z = 0 := by
    intro ϑ z hz
    have hf : (compressedGramOp (smallHookNumber j) (D.goodLift ϑ.toTameChar j).range (gl ϑ)) z =
        0 := by
      simp only [compressedGramOp, LinearMap.smul_apply, LinearMap.comp_apply,
        LinearMap.domRestrict_apply, hz, map_zero, smul_zero]
    exact (LinearMap.equivOfDetNeZero _ (hu ϑ)).injective (by simpa using hf)
  have tstL : ∀ ϑ : D.Twist, ∀ z : SubmoduleElem (D.goodLift ϑ.toTameChar j).range,
      (D.auxPair ϑ.toTameChar j).IsTested D.e₀ (D.goodLift ϑ.toTameChar j).rangeᗮ
        (gl ϑ ((gl ϑ).adjoint z.1)) := by
    rintro ϑ ⟨_, y, rfl⟩
    exact tst ϑ y
  -- (4) archimedean and p-adic bounds
  have arch : ∀ σ : ℂ ≃+* ℂ, ‖σ (u 1)‖ ≤ Real.exp ((n : ℝ) * (2 * (D.r * D.B₀))) := by
    intro σ
    have h := own_norm_det_compressedGramOp_arch_le (D := D) (j := j) (ϑ := 1) (gl := gl 1)
      (L := (D.goodLift (1 : D.Twist).toTameChar j).range) (β := 2 * (D.r * D.B₀))
      (sep 1) (tstL 1) rfl S σ
    have hf : finrank ℂ (SubmoduleElem (D.goodLift (1 : D.Twist).toTameChar j).range) = n :=
      hd _
    rw [hf] at h
    exact h
  have pad : ∀ ι : PrimePadicIso,
      ‖ι.2 (u ((θ ι).powTwist j))‖ ≤ Real.exp ((n : ℝ) * (D.r * β ι.1)) := by
    intro ι
    have h := own_norm_det_compressedGramOp_padic_le (D := D) (j := j) (ϑ := (θ ι).powTwist j)
      (gl := gl ((θ ι).powTwist j))
      (L := (D.goodLift ((θ ι).powTwist j).toTameChar j).range) (β := β ι.1)
      (sep _) (tstL _) ι (fun ζ φ h => int _ ζ _ φ (O.1 ι) h) (hβden ι).1
    have hf : finrank ℂ (SubmoduleElem (D.goodLift ((θ ι).powTwist j).toTameChar j).range) = n :=
      hd _
    rw [hf] at h
    exact h
  have tail : ∀ᶠ M in Filter.atTop, (n : ℝ) * (2 * (D.r * D.B₀)) +
      ∑ l ∈ range M with l.Prime, ((n : ℝ) * (D.r * β l)) ≤ n * (3 * (D.r * D.B₀)) := by
    refine Filter.Eventually.of_forall fun M => ?_
    rw [← Finset.mul_sum, ← Finset.mul_sum]
    have h1 := hβsum (range M |>.filter Nat.Prime) (fun l hl => (mem_filter.1 hl).2)
    have hnr : (0 : ℝ) ≤ n * D.r := by positivity
    nlinarith
  have hH1 : HeightLe ((n : ℝ) * (3 * (D.r * D.B₀)))
      (fun ι : PrimePadicIso => u ((θ ι).powTwist j) / u 1) :=
    bq2_heightLe_of_bounds (e := fun l => (n : ℝ) * (D.r * β l)) (hu 1) arch pad tail
  -- (5) the Hecke-value factor
  have hH2 := own_HeightLe_pow (heightLe_inv_heckeValueProd_div O j) n
  -- (6) the exact identity between the volume ratio and the product of the two families
  have hid : ∀ ι : PrimePadicIso, D.liftVolume 1 j / D.liftVolume (θ ι) j =
      ((fun ι : PrimePadicIso => u ((θ ι).powTwist j) / u 1) *
        (fun ι : PrimePadicIso => (heckeValueProd j ((θ ι).powTwist j) / heckeValueProd j 1)⁻¹) ^ n)
        ι := by
    intro ι
    have e1 : D.liftVolume 1 j = ((D.goodLift (1 : D.Twist).toTameChar j).normDet : ℂ) ^ 2 := by
      unfold Data.liftVolume
      rw [hone]
    have e2 : D.liftVolume (θ ι) j =
        ((D.goodLift ((θ ι).powTwist j).toTameChar j).normDet : ℂ) ^ 2 := rfl
    have V1 := V 1
    have V2 := V ((θ ι).powTwist j)
    push_cast at V1 V2
    have hc : ∀ ϑ : D.Twist, ((‖γ ϑ‖ : ℝ) : ℂ) ≠ 0 := fun ϑ => by
      exact_mod_cast norm_ne_zero_iff.2 (hγ ϑ).1
    have hw : heckeValueProd j ((θ ι).powTwist j) / heckeValueProd j 1 =
        (((‖γ ((θ ι).powTwist j)‖ : ℝ) : ℂ) / ((‖γ 1‖ : ℝ) : ℂ)) ^ 2 := by
      rw [← (hγ _).2, norm_div, Complex.ofReal_div]
    rw [e1, e2]
    exact bq2_ratio_alg n hhook (by exact_mod_cast hKne) (hc 1) (hc _) (hu 1) (hu _) V1 V2 hw
  -- (7) the numerical comparison of the heights
  have key : 3 * ((D.r : ℝ) * D.B₀) + (10 * D.m * D.x ^ 999 + D.k * (6 * D.B₀ - D.dirCost)) ≤
      D.k * (D.logB * D.B₀ - D.dirCost) := by
    have h := own_le_of_hasLogBound D (F := 3 * ((D.r : ℝ) * D.B₀) + 10 * D.m * D.x ^ 999 +
      6 * (D.k * D.B₀)) (G := D.k * (D.logB * D.B₀))
    nlinarith [h]
  have hcmp : (n : ℝ) * (3 * (D.r * D.B₀)) + n * (10 * D.m * D.x ^ 999 + D.k * (6 * D.B₀ - D.dirCost)) ≤
      D.rowDim * (D.k * (D.logB * D.B₀ - D.dirCost)) := by
    rw [hrow, ← mul_add]
    exact mul_le_mul_of_nonneg_left key (Nat.cast_nonneg n)
  exact own_IsFitFamily_heightLe_of_eq_zpow_mul O (own_HeightLe_mul hH1 hH2) hcmp
    fun ι _ => ⟨0, by rw [hid ι, zpow_zero, one_mul]⟩

end RHClosure

universe uq1 uq2 uq3

example : (type_of% @RHClosure.own_adjoint_comp_eq_conj_smul.{uq1, uq2, uq3}) =
    (type_of% @Data.adjoint_comp_eq_conj_smul.{uq1, uq2, uq3}) := rfl
example : (type_of% @RHClosure.own_det_compressedGramOp.{uq1, uq2, uq3}) =
    (type_of% @Data.det_compressedGramOp.{uq1, uq2, uq3}) := rfl
example : (type_of% @RHClosure.own_norm_det_compressedGramOp_arch_le) =
    (type_of% @Data.norm_det_compressedGramOp_arch_le) := rfl
example : (type_of% @RHClosure.own_norm_det_compressedGramOp_padic_le) =
    (type_of% @Data.norm_det_compressedGramOp_padic_le) := rfl
example : (type_of% @RHClosure.own_IsFitFamily_heightLe_of_eq_zpow_mul) =
    (type_of% @Data.IsFitFamily.heightLe_of_eq_zpow_mul) := rfl
example : (type_of% @RHClosure.own_heightLe_liftVolume_ratio) =
    (type_of% @Data.heightLe_liftVolume_ratio) := rfl

assert_avoids RHClosure.own_adjoint_comp_eq_conj_smul : Data.adjoint_comp_eq_conj_smul
assert_avoids RHClosure.own_det_compressedGramOp : Data.det_compressedGramOp
assert_avoids RHClosure.own_norm_det_compressedGramOp_arch_le : Data.norm_det_compressedGramOp_arch_le
assert_avoids RHClosure.own_norm_det_compressedGramOp_padic_le : Data.norm_det_compressedGramOp_padic_le
assert_avoids RHClosure.own_IsFitFamily_heightLe_of_eq_zpow_mul : Data.IsFitFamily.heightLe_of_eq_zpow_mul
assert_avoids RHClosure.own_heightLe_liftVolume_ratio : Data.heightLe_liftVolume_ratio
assert_avoids RHClosure.own_heightLe_liftVolume_ratio : Data.adjoint_comp_eq_conj_smul
assert_avoids RHClosure.own_heightLe_liftVolume_ratio : Data.det_compressedGramOp
assert_avoids RHClosure.own_heightLe_liftVolume_ratio : Data.norm_det_compressedGramOp_arch_le
assert_avoids RHClosure.own_heightLe_liftVolume_ratio : Data.norm_det_compressedGramOp_padic_le

audit_external RHClosure.own_adjoint_comp_eq_conj_smul
audit_external RHClosure.own_det_compressedGramOp
audit_external RHClosure.own_IsFitFamily_heightLe_of_eq_zpow_mul
audit_external RHClosure.own_norm_det_compressedGramOp_arch_le
audit_external RHClosure.own_norm_det_compressedGramOp_padic_le
audit_external RHClosure.own_heightLe_liftVolume_ratio
#print axioms RHClosure.own_adjoint_comp_eq_conj_smul
#print axioms RHClosure.own_det_compressedGramOp
#print axioms RHClosure.own_IsFitFamily_heightLe_of_eq_zpow_mul
#print axioms RHClosure.own_norm_det_compressedGramOp_arch_le
#print axioms RHClosure.own_norm_det_compressedGramOp_padic_le
#print axioms RHClosure.own_heightLe_liftVolume_ratio
