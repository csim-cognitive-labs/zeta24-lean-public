import Bridge.StepAK
import Bridge.StepBP6
import Bridge.StepBJ1
import New.Exchange.CrudeRows

/-!
# E516 (BQ5) : `Data.crude_rows` et ses petites entrées, par nos preuves

Cible : `Data.crude_rows` (`New/Exchange/CrudeRows.lean`, paquet externe GRH de Levent Alpöge avec Claude).
Les définitions du paquet sont gardées ; les théorèmes sont redémontrés ici, sauf ceux listés en fin de rapport.
-/

set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option linter.deprecated false

open Fintype Function Matrix MeasureTheory Real Space Submodule

seal HCParam.dsKernel

namespace RHClosure

section Aux
variable {P : Parameters}

theorem bq5_le_sq_of_le_mul_sqrt {W M : ℝ} (hW : 0 ≤ W) (h : W ≤ M * √W) : W ≤ M ^ 2 := by
  rcases hW.eq_or_lt with h0 | hpos
  · rw [← h0]; exact sq_nonneg M
  · have hs : 0 < √W := Real.sqrt_pos.2 hpos
    have h1 : √W ≤ M := by
      have : √W * √W ≤ M * √W := by rwa [Real.mul_self_sqrt hW]
      exact le_of_mul_le_mul_right this hs
    calc W = √W ^ 2 := (Real.sq_sqrt hW).symm
      _ ≤ M ^ 2 := pow_le_pow_left₀ hs.le h1 2


theorem bq5_scale (D : Data P) :
    ((((D.b₁ * D.r ^ 4 : ℕ) : ℝ) ^ (D.b₁ * D.r ^ 4)) ^ 3 * exp (D.x ^ 99 * D.b ^ 2) *
      exp (D.x ^ 200 * D.b ^ 2) * √(exp (D.x ^ 99 * D.b ^ 2))) ^ 2 ≤ exp (D.x₁ ^ 2 * D.b ^ 2) := by
  set L : ℕ := D.b₁ * D.r ^ 4 with hLdef
  have hL : (0 : ℝ) < (L : ℝ) := own_hasLogBound_pos D
  have h1 : ((L : ℝ) ^ L) = exp (L * log L) := by
    conv_lhs => rw [← Real.exp_log hL]
    exact (Real.exp_nat_mul _ _).symm
  have hM : ((L : ℝ) ^ L) ^ 3 * exp (D.x ^ 99 * D.b ^ 2) * exp (D.x ^ 200 * D.b ^ 2) *
      √(exp (D.x ^ 99 * D.b ^ 2)) =
      exp (3 * (L * log L) + D.x ^ 99 * D.b ^ 2 + D.x ^ 200 * D.b ^ 2 + (D.x ^ 99 * D.b ^ 2) / 2) := by
    rw [h1, ← Real.exp_nat_mul, ← Real.exp_half, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
    norm_num
  rw [hM, ← Real.exp_nat_mul]
  refine Real.exp_le_exp.2 ?_
  have hsc : 6 * (L : ℝ) * log L + 3 * (D.x ^ 99 * D.b ^ 2) + 2 * (D.x ^ 200 * D.b ^ 2) ≤
      D.x₁ ^ 2 * D.b ^ 2 := own_le_of_hasLogBound D
  push_cast
  linarith

end Aux

section Route
open Data
variable {P : Parameters} {D : Data P} {n n' N : ℕ} {c c' : D.MFoldTwist → ℂ}

theorem own_costsSquares_mul (h : D.CostsSquares n c) (h' : D.CostsSquares n' c') (e : n + n' ≤ N) :
    D.CostsSquares N (c * c') := by
  intro θ o
  have h3 := own_HeightLe_mul_clean (h θ o) (h' θ o)
  have hle : (n : ℝ) * (2 * D.t * D.x ^ 999) + n' * (2 * D.t * D.x ^ 999) ≤
      N * (2 * D.t * D.x ^ 999) := by
    have hK : (0 : ℝ) ≤ 2 * D.t * D.x ^ 999 := by
      have hx : 0 < D.x := own_hasLogBound_pos D
      positivity
    have : ((n + n' : ℕ) : ℝ) ≤ N := by exact_mod_cast e
    push_cast at this
    nlinarith
  refine own_HeightLe_mono_clean h3 hle fun ι => ?_
  refine le_of_eq ?_
  congr 1
  simp only [Pi.mul_apply]
  have key : ((‖c (θ ι) * c' (θ ι) / (c 1 * c' 1)‖ ^ 2 : ℝ) : ℂ)⁻¹ =
      ((‖c (θ ι) / c 1‖ ^ 2 : ℝ) : ℂ)⁻¹ * ((‖c' (θ ι) / c' 1‖ ^ 2 : ℝ) : ℂ)⁻¹ := by
    rw [← mul_inv, ← Complex.ofReal_mul, ← mul_pow, ← norm_mul, div_mul_div_comm]
  exact congrArg ι.2 key

theorem own_costsSquares_one : D.CostsSquares 0 (1 : D.MFoldTwist → ℂ) := by
  intro θ o
  refine own_HeightLe_mono_clean (c := 0) own_HeightLe_one_zero_clean (by simp) fun ι => ?_
  simp

theorem own_hasRoute_comp {i j k : ℕ} (hi : i ≤ D.m) (hj : j ≤ D.m) (hk : k ≤ D.m) {a b : ℕ}
    (r1 : D.HasRoute hi hj a) (r2 : D.HasRoute hj hk b) : D.HasRoute hi hk (a + b) := by
  obtain ⟨c, hc, X⟩ := r1
  obtain ⟨d, hd, H⟩ := r2
  refine ⟨fun x => c x * d x, ?_, ?_⟩
  · have e : (fun x => ((c x * d x : ℂˣ) : ℂ)) = (fun x => ((c x : ℂˣ) : ℂ)) * (fun x => ((d x : ℂˣ) : ℂ)) := by
      funext x; simp only [Units.val_mul, Pi.mul_apply]
    rw [e]
    exact own_costsSquares_mul hc hd le_rfl
  · intro n Λ hΛ
    obtain ⟨Φ, hΦ, X'⟩ := X n Λ hΛ
    obtain ⟨Ψ, hΨ, H'⟩ := H (n + a) Φ hΦ
    refine ⟨Ψ, fun ϑ => by rw [← add_assoc]; exact hΨ ϑ, ?_⟩
    intro T hT g
    obtain ⟨β, hβ⟩ := X' (fun x => T x / (d x.1 : ℂ)) (H' T hT) g
    refine ⟨β, fun x => ?_⟩
    rw [hβ x, Units.val_mul]
    ring

theorem own_gridPeriod_climb (D : Data P) {j} (h : j ≤ D.m) : D.HasRoute zero_le h (2 * j * j) := by
  induction j with
  | zero => 
    refine ⟨1, ?_, ?_⟩
    · exact own_costsSquares_one
    · intro n Λ hΛ
      refine ⟨Λ, fun ϑ => by simpa using hΛ ϑ, fun T hT g => ?_⟩
      obtain ⟨β, hβ⟩ := hT g
      exact ⟨β, fun x => by simpa using hβ x⟩
  | succ j ih =>
    have hj : j < D.m := h
    have r := own_hasRoute_comp _ _ _ (ih hj.le) (D.hasRoute_succ hj)
    have e : 2 * j * j + (4 * j + 2) = 2 * (j + 1) * (j + 1) := by ring
    rw [e] at r
    exact r

end Route

section SmallInputs
variable {P : Parameters}
open Data

theorem bq5_card_blockIndex (S T : Type) [Fintype S] [Fintype T] (j : ℕ) :
    Fintype.card (BlockIndex S T j) = Fintype.card S + j * Fintype.card T := by
  induction j with
  | zero =>
    rw [zero_mul, add_zero]
    exact Fintype.card_congr (Equiv.refl _)
  | succ j ih =>
    have e : Fintype.card (BlockIndex S T (j + 1)) = Fintype.card (BlockIndex S T j ⊕ T) :=
      Fintype.card_congr (Equiv.refl _)
    rw [e, Fintype.card_sum, ih]
    ring

theorem own_card_Y_le (D : Data P) {j} (hj : j ≤ D.m) : Fintype.card (D.Y j) ≤ D.n D.m := by
  have hm : 10000 ≤ D.m := own_nat_le_of_hasLogBound D
  have hk : 0 < D.k := own_nat_le_of_hasLogBound D
  have hjt : j * D.t ≤ D.m * D.t := Nat.mul_le_mul_right _ hj
  have hcard : Fintype.card (D.Y j) = Fintype.card D.RowIndex + j * D.t := by
    have := bq5_card_blockIndex D.RowIndex (Fin D.t) j
    simpa only [Fintype.card_fin] using this
  have hrow : Fintype.card D.RowIndex = D.ϱ + (D.k - 1 + 1 + 1 + D.ϱ) := by
    simp only [Data.RowIndex, Fintype.card_sum, Fintype.card_fin, Fintype.card_unique, Data.n, zero_mul, add_zero]
  have hϱ : D.ϱ * 2 + 2 ≤ D.m := by unfold Data.ϱ; omega
  have hk1 : D.k - 1 + 1 = D.k := by omega
  have hmt : D.m * (D.t + 1) = D.m * D.t + D.m := by ring
  have hn : D.n D.m = D.k + D.m * (D.t + 1) := rfl
  rw [hcard, hrow, hn, hk1, hmt]
  omega


theorem own_classAut_eq_bot_of_le_chosenLevel (D : Data P) {n : Type} [Fintype n]
    {K : Subgroup (Gf D.E n)} (hK : K ≤ D.chosenLevel) (h : Fintype.card n ≤ 2 * D.n D.m) :
    ∀ g, classAut stdRatPoints K g = ⊥ := by
  intro g
  refine classAut_eq_bot D.isConjApart_chosen.1 ?_ hK g
  have hlt : (2 * (2 * D.n D.m)) ^ 2 + 1 ≤ D.gProd := own_nat_le_of_hasLogBound D
  have hf : D.f ≠ 0 := by
    have : 1 ≤ D.f := own_nat_le_of_hasLogBound D
    omega
  have hnum : numInfPlaces D.E = D.f := rfl
  grw [Data.prod_q_chosenPlace, h, finrank_eq_two_mul_card_infinitePlace, pow_mul]
  rw [hnum]
  exact Nat.pow_lt_pow_left (by omega) hf

end SmallInputs

section LevelFormInputs
open Matrix NumberField MvPolynomial ComplexConjugate ComplexOrder Subgroup PolyRep Finset

theorem own_smul_classSum_mem {G : Type*} {W : Type*} [Group G] {Γ K : Subgroup G} [AddCommGroup W]
    [Module ℚ W] [TopologicalSpace G] [HasFiniteType Γ K] {S : Type*} [SetLike S W]
    [AddSubmonoidClass S W] (p : S) {M : ℕ}
    (hM : ∀ g : G, Nat.card (classAut Γ K g) ∣ M) {f : G → W} (hf : ∀ g, f g ∈ p) :
    M • classSum Γ K f ∈ p := by
  have hfin : Finite (DoubleCoset.Quotient (Γ : Set G) (K : Set G)) := HasFiniteType.finite_classes
  have := Fintype.ofFinite (DoubleCoset.Quotient (Γ : Set G) (K : Set G))
  have hterm : ∀ c : DoubleCoset.Quotient (Γ : Set G) (K : Set G),
      M • ((Nat.card (classAut Γ K (Quotient.out c)) : ℚ)⁻¹ • f (Quotient.out c)) ∈ p := by
    intro c
    obtain ⟨q, hq⟩ := hM (Quotient.out c)
    have hpos : 0 < Nat.card (classAut Γ K (Quotient.out c)) := by
      have := HasFiniteType.finite_aut (Γ := Γ) (K := K) (Quotient.out c)
      exact Nat.card_pos
    have h1 : M • ((Nat.card (classAut Γ K (Quotient.out c)) : ℚ)⁻¹ • f (Quotient.out c)) =
        q • f (Quotient.out c) := by
      rw [← Nat.cast_smul_eq_nsmul ℚ, ← Nat.cast_smul_eq_nsmul ℚ q, smul_smul, hq]
      push_cast
      have : (Nat.card (classAut Γ K (Quotient.out c)) : ℚ) ≠ 0 := by exact_mod_cast hpos.ne'
      field_simp
    rw [h1]
    exact nsmul_mem (hf _) q
  unfold classSum
  rw [finsum_eq_sum_of_fintype, Finset.smul_sum]
  exact sum_mem fun c _ => hterm c

theorem own_norm_inner_le_one {E n : Type} [Field E] [CMType E] [Fintype n] {S : LevelPlaces E}
    {H : Subgroup ((i : S.ChosenIndex ⊕ S.TwistIndex) → GL n (ResField (S.placeAt i)))}
    {χ : ↥H →* ℂ} {κ : InfinitePlace E → ℕ → ℕ} {e : InfinitePlace E → ℤ}
    (φ φ' : S.LevelForm H χ κ e) {l : ℕ} [Fact (Nat.Prime l)] (j : PadicPlace l) {A : ℕ}
    (hA : ∀ (g : Gf E n), Nat.card ↥(classAut stdRatPoints (levelOf S.placeAt H) g) ∣ A)
    (a : φ ∈ LevelPlaces.LevelForm.integralForms { ιₚ := ιₚ.comp (starRingEnd ℂ) })
    (b : φ' ∈ LevelPlaces.LevelForm.integralForms j) : ‖ιₚ (A • inner ℂ φ φ')‖ ≤ 1 := by
  have hin : inner ℂ φ φ' = LevelPlaces.LevelForm.innerAt (1 : ℂ ≃+* ℂ) φ φ' := rfl
  have hcs := LevelPlaces.LevelForm.innerAt_eq_stdClassSum (1 : ℂ ≃+* ℂ) φ φ'
  have hmem : A • stdClassSum (levelOf S.placeAt H)
      (fun g => gramForm (((1 : ℂ ≃+* ℂ) : ℂ → ℂ) ∘ φ.1.1 g) (((1 : ℂ ≃+* ℂ) : ℂ → ℂ) ∘ φ'.1.1 g)) ∈
      (embValRing (ι := j)) :=
    own_smul_classSum_mem (embValRing (ι := j)) hA
      (fun g => gramForm_mem_embValRing j (a g) (b g))
  rw [hin, hcs]
  exact hmem

end LevelFormInputs

section CrudeRows
open Data
variable {P : Parameters} (D : Data P)

theorem own_crude_rows : ∃ c : _ → ℂˣ, D.CostsSquares (2 * D.m * D.m) (c ·) ∧ span ℂ {y |
    (∀ ϑ l [Fact l.Prime] ι, l.Coprime ϑ.levelNorm →
  (c ϑ / c 1 : ℂ) • D.iotaAtLevel ϑ y ∈ LevelPlaces.LevelForm.integralForms (l := l) ι) ∧
  ∀ (σ : ℂ ≃+* ℂ) g, weylNormSq (σ ∘ (D.ι .one y).1 g) ≤ exp (D.x₁ ^ 2 * D.b ^ 2)} = ⊤ := by
  -- Étage 1 : entrées externes (existences), puis route de coût 2 m^2
  obtain ⟨Λ, hΛ, g, α, r, hr, J⟩ := D.exists_isTidy_integral_eq_gridPeriod
  obtain ⟨N, n, C, B⟩ := D.exists_mul_endPeriod_mem_embValRing
  obtain ⟨c, hc, Hroute⟩ := own_gridPeriod_climb D (le_refl D.m)
  obtain ⟨Φ, hΦ, Hper⟩ := Hroute _ Λ hΛ
  obtain ⟨A, L, l, m, o⟩ :=
    exists_dual_pairing_of_isHCParam D.isHCParam_Y ((D.endWeightData _).2.2.2 0 bot_le)
  obtain ⟨β0, H⟩ := Hper _ (D.gridPeriod_eq_endPeriod Φ) g
  refine ⟨c, hc, eq_top_mono ?_ hr⟩
  have J2 := fun ϑ Ξ φ => (J ϑ Ξ φ).trans (congrArg (α * ·) (H (ϑ, Ξ, φ.1)))
  clear J
  set β := α * β0 with hβdef
  -- une unité t avec β t = β / β
  obtain ⟨t, f⟩ : ∃ t : ℂˣ, β * (t : ℂ) = β / β := by
    by_cases h0 : β = 0
    · exact ⟨1, by simp [h0]⟩
    · exact ⟨Units.mk0 β⁻¹ (inv_ne_zero h0), by
        rw [Units.val_mk0, div_self h0, mul_inv_cancel₀ h0]⟩
  choose a b _ using (boxes_endWeightData_le (D := D))
  let e := (D.gridSpace 0 ..).algFormEquiv ((D.endWeightData true).2.2.2 0 bot_le)
    (principalLevel _ D.gridLevelGen)
  let ξ ϑ x v : levelSpace (algFormRep (D.endWeightData false).1 (endDetExp false 0))
    (levelY ϑ D.m) := deltaForm _ _ 1 x v
  let Ξ ϑ x v := (D.endToAlgForm false).symm (ξ ϑ x v).1
  have h' ϑ x v : D.endToAlgForm _ (Ξ ϑ x v) = _ := (endToAlgForm ..).4 _
  -- les formes courtes engendrent tout l'espace de niveau principal
  have hS0 := span_isShort_eq_top (B := (D.x ^ 99 * D.b ^ 2).exp)
    (K := principalLevel (D.GridIndex true 0 D.m) D.gridLevelGen)
    (κ := (D.endWeightData true).1) (e := (D.endWeightData true).2.1 0)
    (own_classAut_eq_bot_of_le_chosenLevel D (principalLevel_le_chosenLevel
    piGBar_dvd_gridLevelGen) (a _ zero_le)) P.cycloConductor_mem_different
    (M := 2 * D.n D.m * Fintype.card (NumberField.InfinitePlace D.E) + D.b₁ * D.r ^ 4)
    (by grw [b, a] <;> simp)
    (by
      grw [shortBasisConst, a _ zero_le]
      have hsc : (6 * (2 * D.n D.m * Fintype.card (NumberField.InfinitePlace D.E) + D.b₁ * D.r ^ 4) : ℝ) *
          Real.log ((6 * (P.N₁ D.s * P.d) * (numInfPlaces D.E * (2 * D.n D.m)) ^ 2 : ℕ) : ℝ) ≤
          D.x ^ 99 * D.b ^ 2 := own_le_of_hasLogBound D
      refine Real.le_exp_of_log_le ?_
      rw [Real.log_pow]
      push_cast at hsc ⊢
      exact hsc)
  have hSpre : span ℂ (⇑e.symm ⁻¹' {φ | IsShort ((D.x ^ 99 * D.b ^ 2).exp) φ.1}) = ⊤ := by
    have hm := congrArg (Submodule.map e.toLinearMap) hS0
    rw [Submodule.map_span, Submodule.map_top] at hm
    rw [← e.image_eq_preimage_symm]
    exact hm.trans (LinearMap.range_eq_top.2 e.surjective)
  refine (le_of_eq ?_).trans ((Submodule.map_span_le r
    (⇑e.symm ⁻¹' {φ | IsShort ((D.x ^ 99 * D.b ^ 2).exp) φ.1}) _).2 ?_)
  · rw [LinearMap.range_eq_map]
    exact congrArg (Submodule.map r) hSpre.symm
  have E : ∀ (ϑ : D.MFoldTwist) x v (φ : D.gridLevelForms D.m),
      FixedByEndLevels ϑ (·.rec (Ξ ϑ x v) φ.1) := by
    intro ϑ x v φ z
    cases z
    · exact h' ϑ x v ▸ levelSpace_anti (Subgroup.map_mono fun k b ↦ funext fun i ↦ by
        simpa using! (congrArg (·.1.map (modulusResidue _ (places_levelModulus.ge ⟨i, rfl⟩))) b))
        (ξ ϑ x v).2
    · exact levelSpace_anti (endLevel_le_principalLevel ..) (e.symm φ).2
  have hδ0 : ∀ (ϑ : D.MFoldTwist) x v (φ : D.gridLevelForms D.m),
      v ⬝ᵥ A.map (↑) *ᵥ (D.ι ϑ (r φ)).1 x =
      (card (WeylIndex (D.Y D.m) D.columnsY) : ℂ) * (α * (β0 * (endPeriod (Φ ϑ) (·.rec (Ξ ϑ x v) φ.1) / c ϑ))) := by
    intro ϑ x v φ
    obtain ⟨p, q⟩ := J2 ϑ (Ξ ϑ x v) φ, ((D.iotaAtLevel ϑ (r φ)).algFormRep_eq_self_of_mem (k := ·))
    erw [← ofAlgForm_toAlgForm D.isHCParam_Y (liftChainY _ _ _),
      integral_mul_eq_classIntegral D.isHCParam_Y (D.levelY ϑ _) (isAutomorphic_algFormCoeff _) _
      (l _ _), classIntegral_eq_classSum, classSum_deltaForm fun _ ↦ .mk' (· ⬝ᵥ _) (by simp)] at p
    have hidx : (stdLevelIndex (D.levelY ϑ D.m) : ℂ) ≠ 0 := by simp
    have hcard : (card (WeylIndex (D.Y D.m) D.columnsY) : ℂ) ≠ 0 := by simp [-card_pi]
    have p2 : (stdLevelIndex (D.levelY ϑ D.m) : ℂ) * (((card (WeylIndex (D.Y D.m) D.columnsY) : ℂ) *
        (stdLevelIndex (D.levelY ϑ D.m) : ℂ))⁻¹ * (v ⬝ᵥ A.map (↑) *ᵥ (D.ι ϑ (r φ)).1 x)) =
        α * (β0 * (endPeriod (Φ ϑ) (·.rec (Ξ ϑ x v) φ.1) / c ϑ)) := p
    rw [← p2]
    field_simp
    · intro γ k
      rw [levelSpace_smoothFormRep_apply (χ := 1) (by simpa)]
      simpa using! L ..
    · intro _ h g
      simpa using! congr($((ξ ..).2 ⟨_, h⟩).1 g ⬝ᵥ _ *ᵥ $(q _ h).1 g)
  have hδ : ∀ (η : ℤ) (ϑ : D.MFoldTwist) x v (φ : D.gridLevelForms D.m),
      v ⬝ᵥ A.map (↑) *ᵥ (((c ϑ).1 / c 1) • D.ι ϑ ((t.1 * c 1 * η * N / card
      (WeylIndex (D.Y D.m) D.columnsY)) • r φ)).1 x =
      η * (β / β * (N * endPeriod (Φ ϑ) (·.rec (Ξ ϑ x v) φ.1))) := by
    intro η ϑ x v φ
    have h1 : (((c ϑ).1 / c 1 : ℂ)) • D.ι ϑ ((t.1 * c 1 * η * N / card
      (WeylIndex (D.Y D.m) D.columnsY)) • r φ) = (((c ϑ).1 / c 1 : ℂ) * (t.1 * c 1 * η * N / card
      (WeylIndex (D.Y D.m) D.columnsY))) • D.ι ϑ (r φ) := by
      rw [map_smul, smul_smul]
    rw [h1]
    have h2 : ∀ (S : ℂ), (S • D.ι ϑ (r φ)).1 x = S • (D.ι ϑ (r φ)).1 x := fun S => rfl
    rw [h2, Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul, hδ0 ϑ x v φ]
    have hc1 : ((c ϑ : ℂˣ) : ℂ) ≠ 0 := Units.ne_zero _
    have hc1' : ((c 1 : ℂˣ) : ℂ) ≠ 0 := Units.ne_zero _
    have hcard : (card (WeylIndex (D.Y D.m) D.columnsY) : ℂ) ≠ 0 := by simp [-card_pi]
    rw [← f]
    field_simp
    have hb : β = α * β0 := rfl
    rw [hb]
    ring
  obtain ⟨C0, hC0⟩ := m
  intro φ k
  have hhook : ((hookNumber (D.endWeightData false).fst (rankAt fun x => D.Y D.m) : ℤ) : ℂ) ≠ 0 := by
    simp
  have hcard : (card (WeylIndex (D.Y D.m) D.columnsY) : ℂ) ≠ 0 := by simp [-card_pi]
  have hs₀ : (t.1 * c 1 * (hookNumber (D.endWeightData false).fst (rankAt fun x => D.Y D.m) : ℤ) * N /
      card (WeylIndex (D.Y D.m) D.columnsY) : ℂ) ≠ 0 := by
    have hN : (N : ℂ) ≠ 0 := by exact_mod_cast n
    exact div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero t.ne_zero (Units.ne_zero _)) hhook) hN) hcard
  refine (smul_mem_iff _ hs₀).1 (subset_span ⟨?_, ?_⟩)
  · intro ϑ p hp ι hq
    set F := (((c ϑ).1 / c 1 : ℂ) • D.iotaAtLevel ϑ.toTameChar ((t.1 * c 1 *
      (hookNumber (D.endWeightData false).fst (rankAt fun x => D.Y D.m) : ℤ) * N /
      card (WeylIndex (D.Y D.m) D.columnsY) : ℂ) • r φ)) with hF
    have hbd : ∀ x ∈ integralAbove (D.Y D.m) p, ∀ i, ‖ιₚ (F.1.1 x i)‖ ≤ 1 := by
      intro x hx i
      have e1 := congrFun (hC0 (F.1.1 x)) i
      have e2 := hδ (hookNumber (D.endWeightData false).fst (rankAt fun x => D.Y D.m)) ϑ x
        (fun j => (C0 i j : ℂ)) φ
      simp only [Pi.smul_apply, smul_eq_mul] at e1
      have e3 : F.1.1 x i = β / β * (N * endPeriod (Φ ϑ)
          (·.rec (Ξ ϑ.toTameChar x fun j => (C0 i j : ℂ)) φ.1)) :=
        mul_left_cancel₀ hhook (e1.symm.trans e2)
      have hNE : (N : ℂ) * endPeriod (Φ ϑ) (·.rec (Ξ ϑ.toTameChar x fun j => (C0 i j : ℂ)) φ.1)
          ∈ embValRing := by
        refine B (hΦ ϑ) (E ϑ x _ φ) hq (fun z g => ?_)
        cases z
        · show weylGauge _ _ g ((D.endToAlgForm false (Ξ ϑ.toTameChar x fun j => (C0 i j : ℂ))).1 g) ≤ 1
          rw [h' ϑ.toTameChar x (fun j => (C0 i j : ℂ))]
          have hd : weylGauge (D.endWeightData false).fst (D.endDetExp false 0) g
              ((ξ ϑ.toTameChar x fun j => (C0 i j : ℂ)).1.1 g) ≤
              weylGauge (D.endWeightData false).fst (D.endDetExp false 0) x (fun j => (C0 i j : ℂ)) :=
            weylGauge_deltaForm_le (K := D.levelY ϑ.toTameChar D.m) (χ := 1) (by simp)
          refine hd.trans ?_
          exact (weylGauge_le_one_iff _ hx).2 (fun j => by
            rw [map_intCast]; exact IsUltrametricDist.norm_intCast_le_one _ _)
        · simpa using! k.1 p g
      have hbb : (β / β : ℂ) ∈ embValRing := by
        by_cases h0 : β = 0
        · rw [h0, div_zero]; exact zero_mem _
        · rw [div_self h0]; exact one_mem _
      show F.1.1 x i ∈ embValRing
      rw [e3]
      exact mul_mem hbb hNE
    exact fun g => weylGauge_le_one_of_integralAbove F.1 hbd g
  · intro σ x
    obtain ⟨w, u, v⟩ := o ((σ ∘ (D.ι .one ((t.1 * c 1 * (hookNumber (D.endWeightData false).fst
      (rankAt fun x => D.Y D.m) : ℤ) * N / card (WeylIndex (D.Y D.m) D.columnsY) : ℂ) • r φ)).1 x))
    rw [← u]
    have hW0 : 0 ≤ weylNormSq w := weylNormSq_nonneg w
    have hdel : ∀ g, weylNormSq (σ ∘ (ξ (1 : D.MFoldTwist).toTameChar x (σ.symm ∘ w)).1.1 g) ≤
        weylNormSq w := by
      intro g
      have hbot := own_classAut_eq_bot_of_le_chosenLevel D
        (levelY_le_chosenLevel (1 : D.MFoldTwist).toTameChar D.m) (a false zero_le)
      have hd := weylNormSq_deltaForm_le (K := D.levelY (1 : D.MFoldTwist).toTameChar D.m) (χ := 1) (e := D.endDetExp false 0)
        (by simp) σ x (σ.symm ∘ w) g
      refine hd.trans ?_
      simp [hbot x, comp_def]
    have s := D.endPeriod_le (hΦ 1) (E 1 x (σ.symm ∘ w) φ) σ
      (B := fun z => if z = true then (D.x ^ 99 * D.b ^ 2).exp else weylNormSq w) (by
      intro z g
      cases z
      · show weylNormSq (σ ∘ (D.endToAlgForm false (Ξ (1 : D.MFoldTwist).toTameChar x (σ.symm ∘ w))).1 g) ≤ weylNormSq w
        rw [h' _ x (σ.symm ∘ w)]
        exact hdel g
      · exact k.2 σ g)
    have hδ1 := hδ (hookNumber (D.endWeightData false).fst (rankAt fun x => D.Y D.m)) 1 x (σ.symm ∘ w) φ
    have hc1 : ((c 1 : ℂˣ) : ℂ) / (c 1 : ℂˣ) = 1 := div_self (Units.ne_zero _)
    rw [hc1, one_smul] at hδ1
    have hWc : ((weylNormSq w : ℝ) : ℂ) = σ (hookNumber (D.endWeightData false).fst (rankAt fun x => D.Y D.m) *
        (β / β * (N * endPeriod (Φ 1) (·.rec (Ξ (1 : D.MFoldTwist).toTameChar x (σ.symm ∘ w)) φ.1)))) := by
      rw [PolyRep.coe_weylNormSq w]
      refine ((v w).symm).trans (Eq.trans ?_ (congrArg σ hδ1))
      simp only [dotProduct, mulVec, map_sum, map_mul, Function.comp_apply,
        RingEquiv.apply_symm_apply, Matrix.map_apply, map_intCast]
      rfl
    have hH0 : (0 : ℝ) < (hookNumber (D.endWeightData false).fst (rankAt fun x => D.Y D.m) : ℝ) := by
      exact_mod_cast hookNumber_pos
    have hβ1 : ‖σ (β / β)‖ ≤ 1 := by
      by_cases h0 : β = 0
      · rw [h0, div_zero, map_zero, norm_zero]; exact zero_le_one
      · rw [div_self h0, map_one, norm_one]
    have hnorm : weylNormSq w ≤ (hookNumber (D.endWeightData false).fst (rankAt fun x => D.Y D.m) : ℝ) *
        (N * ‖σ (endPeriod (Φ 1) (·.rec (Ξ (1 : D.MFoldTwist).toTameChar x (σ.symm ∘ w)) φ.1))‖) := by
      have h1 : ‖((weylNormSq w : ℝ) : ℂ)‖ = weylNormSq w := by
        rw [Complex.norm_real, Real.norm_of_nonneg hW0]
      rw [← h1, hWc, map_mul, map_mul, map_mul, norm_mul, norm_mul, norm_mul, map_intCast,
        map_natCast, Complex.norm_intCast, Complex.norm_natCast, abs_of_pos hH0]
      exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (by positivity) hβ1) hH0.le
    have hhook : (hookNumber (D.endWeightData false).fst (rankAt fun x => D.Y D.m) : ℝ) ≤
        ((((D.b₁ * D.r ^ 4 : ℕ) : ℝ)) ^ (D.b₁ * D.r ^ 4)) ^ 3 := by
      have := hookNumber_le (κ := (D.endWeightData false).fst)
        (N := rankAt fun x => D.Y D.m) (b false zero_le)
      exact_mod_cast this
    simp only [Bool.false_eq_true, ↓reduceIte] at s
    have hW1 : weylNormSq w ≤ ((((D.b₁ * D.r ^ 4 : ℕ) : ℝ) ^ (D.b₁ * D.r ^ 4)) ^ 3 *
        exp (D.x ^ 99 * D.b ^ 2) * exp (D.x ^ 200 * D.b ^ 2) * √(exp (D.x ^ 99 * D.b ^ 2))) *
        √(weylNormSq w) := by
      calc weylNormSq w ≤ _ := hnorm
        _ ≤ ((((D.b₁ * D.r ^ 4 : ℕ) : ℝ) ^ (D.b₁ * D.r ^ 4)) ^ 3) * (exp (D.x ^ 99 * D.b ^ 2) *
            (exp (D.x ^ 200 * D.b ^ 2) * √(weylNormSq w) * √(exp (D.x ^ 99 * D.b ^ 2)))) :=
          mul_le_mul hhook (mul_le_mul C s (norm_nonneg _) (exp_pos _).le) (by positivity)
            (by positivity)
        _ = _ := by ring
    exact (bq5_le_sq_of_le_mul_sqrt hW0 hW1).trans (bq5_scale D)

end CrudeRows

end RHClosure

/-! ## Contrôles -/

section StatementChecks
set_option linter.unusedVariables false
example : (type_of% @RHClosure.own_costsSquares_mul) = (type_of% @Data.CostsSquares.mul) := rfl
example : (type_of% @RHClosure.own_costsSquares_one) = (type_of% @Data.CostsSquares.one) := rfl
example : (type_of% @RHClosure.own_gridPeriod_climb) = (type_of% @Data.gridPeriod_climb) := rfl
example : (type_of% @RHClosure.own_card_Y_le) = (type_of% @Data.card_Y_le) := rfl
example : (type_of% @RHClosure.own_classAut_eq_bot_of_le_chosenLevel) =
    (type_of% @Data.classAut_eq_bot_of_le_chosenLevel) := rfl
universe u v w in
example : (type_of% @RHClosure.own_smul_classSum_mem.{u, v, w}) =
    (type_of% @smul_classSum_mem.{w, v, u}) := rfl
example : (type_of% @RHClosure.own_norm_inner_le_one) =
    (type_of% @LevelPlaces.LevelForm.norm_inner_le_one) := rfl
example : (type_of% @RHClosure.own_crude_rows) = (type_of% @Data.crude_rows) := rfl
end StatementChecks

#print axioms RHClosure.own_costsSquares_mul
#print axioms RHClosure.own_costsSquares_one
#print axioms RHClosure.own_gridPeriod_climb
#print axioms RHClosure.own_card_Y_le
#print axioms RHClosure.own_classAut_eq_bot_of_le_chosenLevel
#print axioms RHClosure.own_smul_classSum_mem
#print axioms RHClosure.own_norm_inner_le_one
#print axioms RHClosure.own_crude_rows

assert_avoids RHClosure.own_costsSquares_mul : Data.CostsSquares.mul
assert_avoids RHClosure.own_costsSquares_one : Data.CostsSquares.one
assert_avoids RHClosure.own_gridPeriod_climb : Data.gridPeriod_climb
assert_avoids RHClosure.own_card_Y_le : Data.card_Y_le BlockIndex.card
assert_avoids RHClosure.own_classAut_eq_bot_of_le_chosenLevel : Data.classAut_eq_bot_of_le_chosenLevel
assert_avoids RHClosure.own_smul_classSum_mem : smul_classSum_mem
assert_avoids RHClosure.own_norm_inner_le_one : LevelPlaces.LevelForm.norm_inner_le_one smul_classSum_mem
assert_avoids RHClosure.own_crude_rows : Data.crude_rows Data.gridPeriod_climb

audit_external RHClosure.own_costsSquares_mul
audit_external RHClosure.own_costsSquares_one
audit_external RHClosure.own_gridPeriod_climb
audit_external RHClosure.own_card_Y_le
audit_external RHClosure.own_classAut_eq_bot_of_le_chosenLevel
audit_external RHClosure.own_smul_classSum_mem
audit_external RHClosure.own_norm_inner_le_one
audit_external RHClosure.own_crude_rows
