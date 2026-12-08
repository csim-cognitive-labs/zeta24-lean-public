import Bridge.StepAK
import Bridge.StepBP7
import Bridge.StepBP6
import New.Exchange.ChainNorms
import New.Trace.LabelRigidity

/-!
# E516 (BQ6) : entrées de `own_volume_iota_eq_prod_liftVolume` ré-établies par nos preuves
-/

set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
open Finset Fintype Subgroup LevelPlaces

namespace RHClosure
open Data


theorem own_CostsSquares_mul {P} {D : Data P} {n n' N : ℕ} {c c' : D.MFoldTwist → ℂ}
    (h : D.CostsSquares n c) (h' : D.CostsSquares n' c') (e : n + n' ≤ N) :
    D.CostsSquares N (c * c') := by
  intro θ o
  have h1 := h θ o
  have h2 := h' θ o
  have hK : (0:ℝ) ≤ 2 * D.t * D.x ^ 999 := by
    have : (0:ℝ) ≤ D.x := (Real.exp_pos _).le
    positivity
  have h3 := own_HeightLe_mul_clean h1 h2
  refine own_HeightLe_mono_clean h3 ?_ fun ι ↦ ?_
  · have : ((n : ℝ) + n') ≤ N := by exact_mod_cast e
    nlinarith
  · refine le_of_eq ?_
    have key : ∀ x y : ℝ, (((x * y) ^ 2 : ℝ) : ℂ)⁻¹ = ((x ^ 2 : ℝ) : ℂ)⁻¹ * ((y ^ 2 : ℝ) : ℂ)⁻¹ := by
      intro x y
      rw [mul_pow, Complex.ofReal_mul, mul_inv]
    have e1 : ‖(c * c') (θ ι) / (c * c') 1‖ = ‖c (θ ι) / c 1‖ * ‖c' (θ ι) / c' 1‖ := by
      rw [Pi.mul_apply, Pi.mul_apply, mul_div_mul_comm, norm_mul]
    show ‖ι.2 (((‖(c * c') (θ ι) / (c * c') 1‖ ^ 2 : ℝ) : ℂ)⁻¹)‖ =
      ‖ι.2 (((‖c (θ ι) / c 1‖ ^ 2 : ℝ) : ℂ)⁻¹ * ((‖c' (θ ι) / c' 1‖ ^ 2 : ℝ) : ℂ)⁻¹)‖
    rw [e1, key]



/-- norm of a natural number, seen in `PadicAlgCl l` through a field isomorphism, is 1 when coprime. -/
theorem bq6_norm_iso_natCast_eq_one {l N : ℕ} [Fact l.Prime] (hc : l.Coprime N)
    (ι : ℂ ≃+* PadicAlgCl l) : ‖ι (N : ℂ)‖ = 1 := by
  have h1 : ι (N : ℂ) = ((N : ℚ_[l]) : PadicAlgCl l) := by
    rw [map_natCast, map_natCast]
  rw [h1, PadicAlgCl.norm_extends]
  exact Padic.norm_natCast_eq_one_iff.2 hc

theorem bq6_card_𝔪 {P} {D : Data P} (e : ℕ) (ϑ : D.TameChar) :
    Fintype.card (D.𝔪 ϑ e).ResRing = (∏ i, (D.chosen i).q) ^ e * ϑ.levelNorm := by
  have h := LevelPlaces.card_levelModulus_resRing (D.levelPlaces ϑ) e
  rw [h]
  exact congrArg₂ (· * ·) rfl (Finset.prod_coe_sort ϑ.Q (fun w => w.q))


theorem bq6_levelNorm_one {P} {D : Data P} : (1 : D.MFoldTwist).toTameChar.levelNorm = 1 := by
  have h := (Data.twist_one_spec (D := D)).2
  show ∏ w ∈ (Data.Twist.toTameChar 1).Q, w.q = 1
  rw [h, Finset.prod_empty]


theorem own_CostsSquares_of_norm_sq_eq_mul_card_zpow {P} {D : Data P} {c : D.MFoldTwist → ℂ} (e : ℕ) (C : ℝ) (k : ℤ)
    (h : ∀ ϑ : D.MFoldTwist, ‖c ϑ‖ ^ 2 = C * (Fintype.card (D.𝔪 ϑ.toTameChar e).ResRing : ℝ) ^ k) :
    D.CostsSquares 0 c := by
  intro θ o
  refine own_HeightLe_of_le_clean (e := fun _ => 0) (fun T _ => by simp only [Finset.sum_const_zero, Nat.cast_zero, zero_mul, le_refl]) fun ι => ?_
  rw [Real.exp_zero]
  set N : ℕ := (θ ι).toTameChar.levelNorm with hN
  set Q : ℕ := ∏ i, (D.chosen i).q with hQ
  have ha : (Fintype.card (D.𝔪 (θ ι).toTameChar e).ResRing) = Q ^ e * N := bq6_card_𝔪 e _
  have hb : (Fintype.card (D.𝔪 (1 : D.MFoldTwist).toTameChar e).ResRing) = Q ^ e := by
    rw [bq6_card_𝔪, bq6_levelNorm_one, mul_one]
  have hapos : 0 < Fintype.card (D.𝔪 (θ ι).toTameChar e).ResRing := Fintype.card_pos
  have hbpos : 0 < Fintype.card (D.𝔪 (1 : D.MFoldTwist).toTameChar e).ResRing := Fintype.card_pos
  have hNpos : 0 < N := by
    rw [ha] at hapos
    exact Nat.pos_of_mul_pos_left hapos
  have hQpos : 0 < Q ^ e := by rw [hb] at hbpos; exact hbpos
  by_cases hC : C = 0
  · have h0 : ‖c (θ ι)‖ ^ 2 = 0 := by rw [h, hC, zero_mul]
    have : ‖c (θ ι) / c 1‖ ^ 2 = 0 := by
      rw [norm_div, div_pow, h0, zero_div]
    rw [this]
    simp
  · have e1 : ‖c (θ ι) / c 1‖ ^ 2 = (N : ℝ) ^ k := by
      rw [norm_div, div_pow, h (θ ι), h 1, ha, hb]
      have hQ' : (0 : ℝ) < (Q : ℝ) ^ e := by exact_mod_cast hQpos
      have hN' : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hNpos
      push_cast
      rw [mul_zpow, mul_div_mul_left _ _ hC]
      exact mul_div_cancel_left₀ _ (zpow_ne_zero _ hQ'.ne')
    have hcop : (ι.1 : ℕ).Coprime N := o.coprime ι
    haveI : Fact (ι.1 : ℕ).Prime := ⟨ι.1.2⟩
    have hn1 : ‖ι.2 (N : ℂ)‖ = 1 := bq6_norm_iso_natCast_eq_one hcop ι.2
    have e2 : ((((N : ℝ) ^ k : ℝ) : ℂ))⁻¹ = (N : ℂ) ^ (-k) := by
      rw [Complex.ofReal_zpow, zpow_neg, Complex.ofReal_natCast]
    show ‖ι.2 ((((‖c (θ ι) / c 1‖ ^ 2 : ℝ) : ℂ))⁻¹)‖ ≤ 1
    rw [e1, e2, map_zpow₀, norm_zpow, hn1, one_zpow]
  

theorem own_relIndex_ne_zero_of_isLevel {n : Type*} {E : Type*} [Fintype n] [Field E] [NumberField E]
    [NumberField.IsCMField E] (K : Subgroup (Gf E n)) [h : IsLevel K] : K.relIndex (Kf E n) ≠ 0 := by
  haveI : CompactSpace (Kf E n) := isCompact_iff_compactSpace.1 isCompact_Kf
  have hop : IsOpen (K.subgroupOf (Kf E n) : Set (Kf E n)) := h.isOpen.preimage continuous_subtype_val
  have hfin := Subgroup.quotient_finite_of_isOpen (K.subgroupOf (Kf E n)) hop
  exact Subgroup.index_ne_zero_of_finite



theorem bq6_stdLevelIndex_levelY {P} (D : Data P) (ϑ : D.MFoldTwist) (j : ℕ) :
    stdLevelIndex (D.levelY ϑ.toTameChar j) = Data.triangleOrder false ϑ j :=
  (LevelPlaces.card_GL_levelModulus (D.levelPlaces ϑ.toTameChar) (N := D.Y j)).symm

theorem bq6_liftY_eq {P} (D : Data P) (ϑ : D.MFoldTwist) (j : ℕ) :
    D.liftY ϑ.toTameChar j = (Data.triangleOrder false ϑ j : ℂ) • D.triLift false ϑ 0 j := by
  unfold Data.liftY
  rw [bq6_stdLevelIndex_levelY]
  rfl

theorem bq6_chain_eq {P} (D : Data P) (ϑ : D.MFoldTwist) (j : ℕ) :
    compUpTo (D.liftY ϑ.toTameChar) j = weightedChain (D.triangleOrder false) (D.triLift false) ϑ 0 j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    show D.liftY ϑ.toTameChar j ∘ₗ compUpTo (D.liftY ϑ.toTameChar) j =
      ((Data.triangleOrder false ϑ j : ℂ) • D.triLift false ϑ 0 j) ∘ₗ weightedChain (D.triangleOrder false) (D.triLift false) ϑ 0 j
    rw [ih, bq6_liftY_eq]
    rfl

theorem own_inner_iotaAtLevel {P} (D : Data P) (ϑ : D.MFoldTwist) (x y : SubmoduleElem (D.principalForms (D.spaceY 0))) :
    let u := weightedChain (D.triangleOrder false) (D.triLift _) ϑ 0 D.m
    inner ℂ (D.iotaAtLevel ϑ.toTameChar x) (D.iotaAtLevel ϑ.toTameChar y) =
      stdLevelIndex (levelOf (D.levelPlaces ϑ.toTameChar).placeAt (Data.lastResLevel ϑ.toTameChar)) *
        Fintype.card (WeylIndex (D.Y D.m) D.columnsY) * inner ℂ (u x.1) (u y.1) := by
  intro u
  have key : ∀ z : SubmoduleElem (D.principalForms (D.spaceY 0)),
      ofAlgForm (D.paramY D.m) (D.signsY D.m) ((D.iotaAtLevel ϑ.toTameChar z).1) = (u z.1).1 := by
    intro z
    have h1 : ((D.iotaAtLevel ϑ.toTameChar z).1) =
        (Space.toAlgForm (D.spaceY D.m) D.isHCParam_Y) (D.liftChainY ϑ.toTameChar D.m z) := rfl
    rw [h1]
    have h2 := congrArg Subtype.val ((Space.toAlgForm (D.spaceY D.m) D.isHCParam_Y).symm_apply_apply
      (D.liftChainY ϑ.toTameChar D.m z))
    have h3 : D.liftChainY ϑ.toTameChar D.m z = u z.1 := by
      show (compUpTo (D.liftY ϑ.toTameChar) D.m) z.1 = _
      rw [bq6_chain_eq]
      rfl
    exact h2.trans (congrArg Subtype.val h3)
  rw [LevelPlaces.LevelForm.inner_eq_petersson (D.spaceY _) D.isHCParam_Y, key x, key y]
  rfl



theorem own_CostsSquares_one {P} {D : Data P} : D.CostsSquares 0 (1 : D.MFoldTwist → ℂ) :=
  own_CostsSquares_of_norm_sq_eq_mul_card_zpow 0 1 0 (fun ϑ ↦ by
    simp only [Pi.one_apply, norm_one, one_pow, zpow_zero, mul_one])

set_option backward.isDefEq.respectTransparency false in
theorem own_hasRigidLabels_spaceW {P} (D : Data P) (j : D.LiftIndex) : D.HasRigidLabels (D.spaceW j) := by
  intro p x
  apply D.occurringLabels_subsingleton _ (D.auxLift_injective .one) _ x 
  case hk => exact (fun _ ↦ by simpa [auxLift_principalRep] using! D.hasParahoricType_chosenGLRep fun _ ↦ rfl)
  case hχ => exact (fun _ ↦ by lia)
  case hψ => exact (by simpa using! D.omega_zpow_mul_pow_eq_one _ rfl)
  case hM => exact (by simp)
  on_goal 2 => exact (fun _ h _ a ↦
    D.lifts_auxLift _ h _ a.1 (by simp_all [auxPair, levelPlaces, IsSplitOffLevel]; tauto))

theorem bq6_levelIndex_pi {E n ι : Type} [Fintype n] [Field E] [NumberField E] [NumberField.IsCMField E]
    {w : ι → FinPlace E} [Fintype ι] [IsConjApart w] (H : ∀ i, Subgroup (GL n (ResField (w i)))) :
    stdLevelIndex (levelOf w (Subgroup.pi Set.univ H)) = ∏ i, (H i).index :=
  (relIndex_levelOf (w := w) (H := Subgroup.pi Set.univ H)).trans (index_pi_univ H)

/-- the order of the triangle at level n splits as chosen part times twist part -/
theorem bq6_triangleOrder_eq {P} (D : Data P) (ϑ : D.MFoldTwist) (n : ℕ) :
    Data.triangleOrder false ϑ n =
      (∏ a : (D.levelPlaces ϑ.toTameChar).ChosenIndex, Nat.card (GL (D.Y n) (ResField ((D.levelPlaces ϑ.toTameChar).chosenPlace a)))) *
      ∏ b : (D.levelPlaces ϑ.toTameChar).TwistIndex, Nat.card (GL (D.Y n) (ResField ((D.levelPlaces ϑ.toTameChar).twistPlace b))) := by
  rw [← bq6_stdLevelIndex_levelY D ϑ n]
  unfold Data.levelY stdLevelIndex
  rw [relIndex_levelOf, Subgroup.index_bot, Nat.card_pi, Fintype.prod_sum_type]
  rfl

theorem bq6_lastIndex_eq {P} (D : Data P) (ϑ : D.MFoldTwist) :
    stdLevelIndex (levelOf (D.levelPlaces ϑ.toTameChar).placeAt (Data.lastResLevel ϑ.toTameChar)) =
      (∏ a : (D.levelPlaces ϑ.toTameChar).ChosenIndex, Nat.card (GL (D.Y D.m) (ResField ((D.levelPlaces ϑ.toTameChar).chosenPlace a)))) *
      ∏ b : (D.levelPlaces ϑ.toTameChar).TwistIndex,
        (parabolic (R := ResField ((D.levelPlaces ϑ.toTameChar).twistPlace b)) (@blockNumber D.RowIndex (Fin D.t) D.m)).index := by
  unfold Data.lastResLevel stdLevelIndex
  rw [relIndex_levelOf, index_pi_univ, Fintype.prod_sum_type]
  simp only [Sum.isLeft_inl, Sum.isLeft_inr, Bool.cond_true, Bool.cond_false, inf_bot_eq, inf_top_eq,
    Subgroup.index_bot]
  rfl


theorem bq6_card_GL_split {E : Type} [Field E] [CMType E] (X : LevelPlaces E) (N : Type) [Fintype N] :
    Fintype.card (GL N (X.levelModulus 1).ResRing) =
      (∏ a : X.ChosenIndex, Nat.card (GL N (ResField (X.chosenPlace a)))) *
      ∏ b : X.TwistIndex, Nat.card (GL N (ResField (X.twistPlace b))) := by
  rw [LevelPlaces.card_GL_levelModulus]
  unfold stdLevelIndex
  rw [relIndex_levelOf, Subgroup.index_bot, Nat.card_pi, Fintype.prod_sum_type]
  rfl

theorem bq6_rangeParabolic_index {R : Type} [CommRing R] (N T : Type) [Fintype N] [Fintype T] :
    (rangeParabolic (R := R) (Function.Embedding.inl : N ↪ N ⊕ T)).index =
      (parabolic (R := R) (@blockNumber N T 1)).index := by
  let := Prop.linearOrder
  have hmap : (rangeParabolic (R := R) (Function.Embedding.inl : N ↪ N ⊕ T)).index =
      (parabolic (R := R) (fun x : N ⊕ T ↦ x ∉ Set.range (Function.Embedding.inl : N ↪ N ⊕ T))).index :=
    Subgroup.index_map_equiv _ invTransposeGL
  rw [hmap]
  congr 1
  ext g
  show Matrix.BlockTriangular _ _ ↔ Matrix.BlockTriangular _ _
  refine forall₂_congr fun i j => ?_
  rcases i with i | i <;> rcases j with j | j <;>
    simp [blockNumber, lt_iff_le_and_ne]

theorem bq6_auxLevelIndex {P} (D : Data P) (ϑ : D.MFoldTwist) :
    stdLevelIndex (D.auxPair ϑ.toTameChar 1).levelGroup =
      (∏ a : (D.levelPlaces ϑ.toTameChar).ChosenIndex,
        (MulAction.stabilizer (GL (D.RowIndex ⊕ Fin D.t) (ResField ((D.levelPlaces ϑ.toTameChar).chosenPlace a)))
          (inclMatrix (ResField ((D.levelPlaces ϑ.toTameChar).chosenPlace a)) (Function.Embedding.inl : D.RowIndex ↪ D.RowIndex ⊕ Fin D.t)).col).index) *
      ∏ b : (D.levelPlaces ϑ.toTameChar).TwistIndex,
        (parabolic (R := ResField ((D.levelPlaces ϑ.toTameChar).twistPlace b)) (@blockNumber D.RowIndex (Fin D.t) 1)).index := by
  show stdLevelIndex (levelOf (D.levelPlaces ϑ.toTameChar).placeAt (auxLevel (D.levelPlaces ϑ.toTameChar) _)) = _
  unfold auxLevel
  rw [bq6_levelIndex_pi, Fintype.prod_sum_type]
  congr 1
  exact Finset.prod_congr rfl fun b _ ↦
    bq6_rangeParabolic_index (R := ResField ((D.levelPlaces ϑ.toTameChar).twistPlace b)) D.RowIndex (Fin D.t)

theorem bq6_scalar_identity (m kk1 tr km : ℕ) (pq pA pB pi1 pim pG1 pGm L0 L1 Sa Lm : ℂ)
    (hpq : pq ≠ 0) (hpA : pA ≠ 0) (hpB : pB ≠ 0) (hpi1 : pi1 ≠ 0) (hL0 : L0 ≠ 0) (hL1 : L1 ≠ 0)
    (hSa : Sa ≠ 0) (hG1 : pG1 = pi1 * pA * pB * pq ^ kk1)
    (hGm : pGm = pim * pA * pB ^ m * pq ^ km) :
    Lm * pim = (L0 ^ (m + 1) * L1 ^ m / Sa ^ m) * ((pq ^ kk1 / pq ^ tr) ^ m / pq ^ km) *
      ((Sa * pi1 * pA ^ 2 * pq ^ tr / (L0 * pA)) ^ m) * (Lm * pGm) / ((L0 * pA) * (L1 * pG1) ^ m) := by
  subst hG1 hGm
  have e1 : pq ^ kk1 ≠ 0 := pow_ne_zero _ hpq
  have e2 : pq ^ tr ≠ 0 := pow_ne_zero _ hpq
  have e3 : pq ^ km ≠ 0 := pow_ne_zero _ hpq
  generalize pq ^ kk1 = K1 at *
  generalize pq ^ tr = T at *
  generalize pq ^ km = Km at *
  simp only [div_pow, mul_pow]
  rw [pow_succ]
  field_simp
  ring

theorem own_stdLevelIndex_lastResLevel_eq {P} (D : Data P) : ∃ C : ℂ, ∃ k : ℤ, ∀ ϑ : D.MFoldTwist,
    let w := Data.triangleOrder false ϑ
    (stdLevelIndex (levelOf (D.levelPlaces ϑ.toTameChar).placeAt (Data.lastResLevel ϑ.toTameChar)) : ℂ) =
      C * (Fintype.card (D.𝔪 ϑ.toTameChar 0).ResRing : ℂ) ^ k * (D.auxPair ϑ.toTameChar 1).gramFactor ^ D.m *
        (w D.m : ℂ) / ((w 0 : ℂ) * (w 1 : ℂ) ^ D.m) := by
  choose k K using card_parabolic_blockNumber.{0} D.RowIndex (Fin D.t)
  -- constants (they do not depend on the twist: the chosen places are fixed)
  let one := (1 : D.MFoldTwist).toTameChar
  let Lc : ℕ → ℕ := fun n => ∏ a : (D.levelPlaces one).ChosenIndex,
    Nat.card (GL (D.Y n) (ResField ((D.levelPlaces one).chosenPlace a)))
  let Sc : ℕ := ∏ a : (D.levelPlaces one).ChosenIndex,
    (MulAction.stabilizer (GL (D.RowIndex ⊕ Fin D.t) (ResField ((D.levelPlaces one).chosenPlace a)))
      (inclMatrix (ResField ((D.levelPlaces one).chosenPlace a))
        (Function.Embedding.inl : D.RowIndex ↪ D.RowIndex ⊕ Fin D.t)).col).index
  refine ⟨((Lc 0 : ℂ) ^ (D.m + 1) * (Lc 1 : ℂ) ^ D.m) / (Sc : ℂ) ^ D.m,
    ((k 1 : ℤ) - ((D.t * D.r : ℕ) : ℤ)) * D.m - k D.m, fun ϑ ↦ ?_⟩
  intro w
  -- notation for the factors attached to the places of the modulus Q of ϑ
  let F : (D.levelPlaces ϑ.toTameChar).TwistIndex → Type := fun b ↦
    ResField ((D.levelPlaces ϑ.toTameChar).twistPlace b)
  let qq : (D.levelPlaces ϑ.toTameChar).TwistIndex → ℕ := fun b ↦
    ((D.levelPlaces ϑ.toTameChar).twistPlace b).q
  let A : (D.levelPlaces ϑ.toTameChar).TwistIndex → ℕ := fun b ↦ Nat.card (GL D.RowIndex (F b))
  let B : (D.levelPlaces ϑ.toTameChar).TwistIndex → ℕ := fun b ↦ Nat.card (GL (Fin D.t) (F b))
  let G1 : (D.levelPlaces ϑ.toTameChar).TwistIndex → ℕ := fun b ↦ Nat.card (GL (D.Y 1) (F b))
  let Gm : (D.levelPlaces ϑ.toTameChar).TwistIndex → ℕ := fun b ↦ Nat.card (GL (D.Y D.m) (F b))
  let i1 : (D.levelPlaces ϑ.toTameChar).TwistIndex → ℕ := fun b ↦
    (parabolic (R := F b) (@blockNumber D.RowIndex (Fin D.t) 1)).index
  let im : (D.levelPlaces ϑ.toTameChar).TwistIndex → ℕ := fun b ↦
    (parabolic (R := F b) (@blockNumber D.RowIndex (Fin D.t) D.m)).index
  -- the index relations of the parabolic subgroups
  have hK1 : ∀ b, i1 b * (A b * B b ^ 1 * qq b ^ k 1) = G1 b := fun b ↦ by
    have h := Subgroup.index_mul_card (parabolic (R := F b) (@blockNumber D.RowIndex (Fin D.t) 1))
    rw [K 1 (F b), card_ResField] at h
    exact h
  have hKm : ∀ b, im b * (A b * B b ^ D.m * qq b ^ k D.m) = Gm b := fun b ↦ by
    have h := Subgroup.index_mul_card (parabolic (R := F b) (@blockNumber D.RowIndex (Fin D.t) D.m))
    rw [K D.m (F b), card_ResField] at h
    exact h
  -- positivity of the counted groups
  have hApos : ∀ b, 0 < A b := fun b ↦ Nat.card_pos
  have hBpos : ∀ b, 0 < B b := fun b ↦ Nat.card_pos
  have hqpos : ∀ b, 0 < qq b := fun b ↦ by
    have : 0 < Nat.card (F b) := Nat.card_pos
    rwa [card_ResField] at this
  have hi1pos : ∀ b, 0 < i1 b := fun b ↦ Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite
  have hLpos : ∀ n, 0 < Lc n := fun n ↦ Finset.prod_pos fun a _ ↦ Nat.card_pos
  have hSpos : 0 < Sc := Finset.prod_pos fun a _ ↦ Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite
  -- the three triangle orders and the index of the last level, as products over the places of Q
  have hw : ∀ n, (w n : ℂ) = (Lc n : ℂ) * ∏ b, (Nat.card (GL (D.Y n) (F b)) : ℂ) := fun n ↦ by
    have := bq6_triangleOrder_eq D ϑ n
    show ((Data.triangleOrder false ϑ n : ℕ) : ℂ) = _
    rw [this, Nat.cast_mul]; exact congrArg₂ (· * ·) rfl (Nat.cast_prod _ _)
  have hJ : (stdLevelIndex (levelOf (D.levelPlaces ϑ.toTameChar).placeAt (Data.lastResLevel ϑ.toTameChar)) : ℂ) =
      (Lc D.m : ℂ) * ∏ b, (im b : ℂ) := by
    rw [bq6_lastIndex_eq D ϑ, Nat.cast_mul]; exact congrArg₂ (· * ·) rfl (Nat.cast_prod _ _)
  have hgram : (D.auxPair ϑ.toTameChar 1).gramFactor =
      ((Sc * ∏ b, i1 b : ℕ) : ℂ) * ((∏ b, A b : ℕ) : ℂ) ^ 2 * ((∏ b, qq b : ℕ) : ℂ) ^ (D.t * D.r) /
        ((Lc 0 * ∏ b, A b : ℕ) : ℂ) := by
    unfold AuxPair.gramFactor
    rw [bq6_auxLevelIndex D ϑ]
    have e1 : Nat.card ((D.auxPair ϑ.toTameChar 1).TwistGL D.RowIndex) = ∏ b, A b := Nat.card_pi
    have e2 : Fintype.card (GL D.RowIndex ((D.auxPair ϑ.toTameChar 1).levelModulus 1).ResRing) =
        Lc 0 * ∏ b, A b := bq6_card_GL_split (D.levelPlaces ϑ.toTameChar) D.RowIndex
    have e3 : (∏ w, ((D.auxPair ϑ.toTameChar 1).twistPlace w).q) = ∏ b, qq b := rfl
    have e4 : (D.auxPair ϑ.toTameChar 1).rankDiff * Fintype.card D.RowIndex = D.t * D.r := by
      rw [AuxPair.rankDiff, Fintype.card_sum, Fintype.card_fin, card_rowIndex, Nat.add_sub_cancel_left]
    rw [e1, e2, e3, e4]
    rfl
  -- the cardinality of the residue ring of the modulus 𝔪 ϑ 0 is the product of the norms of Q
  have hN0 : (Fintype.card (D.𝔪 ϑ.toTameChar 0).ResRing : ℂ) = ((∏ b, qq b : ℕ) : ℂ) := by
    rw [RHClosure.bq6_card_𝔪 0 ϑ.toTameChar, pow_zero, one_mul]
    exact congrArg (Nat.cast : ℕ → ℂ) (Finset.prod_coe_sort ϑ.toTameChar.Q (fun w ↦ w.q)).symm
  have hz : ∀ pq : ℂ, pq ≠ 0 → pq ^ (((k 1 : ℤ) - ((D.t * D.r : ℕ) : ℤ)) * (D.m : ℤ) - (k D.m : ℤ)) =
      (pq ^ k 1 / pq ^ (D.t * D.r)) ^ D.m / pq ^ k D.m := by
    intro pq hpq
    rw [zpow_sub₀ hpq, zpow_mul, zpow_sub₀ hpq, zpow_natCast, zpow_natCast, zpow_natCast, zpow_natCast]
  -- the relations between the counted groups, in ℂ
  have hG1 : ∀ b, (G1 b : ℂ) = (i1 b : ℂ) * ((A b : ℂ) * (B b : ℂ) * (qq b : ℂ) ^ k 1) := fun b ↦ by
    have h := hK1 b
    rw [pow_one] at h
    exact_mod_cast h.symm
  have hGm : ∀ b, (Gm b : ℂ) = (im b : ℂ) * ((A b : ℂ) * (B b : ℂ) ^ D.m * (qq b : ℂ) ^ k D.m) := fun b ↦ by
    exact_mod_cast (hKm b).symm
  have hpq : (∏ b, (qq b : ℂ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun b _ ↦ Nat.cast_ne_zero.2 (hqpos b).ne'
  have hpA : (∏ b, (A b : ℂ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun b _ ↦ Nat.cast_ne_zero.2 (hApos b).ne'
  have hpB : (∏ b, (B b : ℂ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun b _ ↦ Nat.cast_ne_zero.2 (hBpos b).ne'
  have hpi1 : (∏ b, (i1 b : ℂ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun b _ ↦ Nat.cast_ne_zero.2 (hi1pos b).ne'
  have hprod1 : (∏ b, (G1 b : ℂ)) = (∏ b, (i1 b : ℂ)) * (∏ b, (A b : ℂ)) * (∏ b, (B b : ℂ)) *
      (∏ b, (qq b : ℂ)) ^ k 1 := by
    rw [Finset.prod_congr rfl fun b _ ↦ hG1 b, Finset.prod_mul_distrib, Finset.prod_mul_distrib,
      Finset.prod_mul_distrib, Finset.prod_pow]
    ring
  have hprodm : (∏ b, (Gm b : ℂ)) = (∏ b, (im b : ℂ)) * (∏ b, (A b : ℂ)) * (∏ b, (B b : ℂ)) ^ D.m *
      (∏ b, (qq b : ℂ)) ^ k D.m := by
    rw [Finset.prod_congr rfl fun b _ ↦ hGm b, Finset.prod_mul_distrib, Finset.prod_mul_distrib,
      Finset.prod_mul_distrib, Finset.prod_pow, Finset.prod_pow]
    ring
  have hscalar := bq6_scalar_identity D.m (k 1) (D.t * D.r) (k D.m) (∏ b, (qq b : ℂ)) (∏ b, (A b : ℂ))
    (∏ b, (B b : ℂ)) (∏ b, (i1 b : ℂ)) (∏ b, (im b : ℂ)) (∏ b, (G1 b : ℂ)) (∏ b, (Gm b : ℂ))
    (Lc 0 : ℂ) (Lc 1 : ℂ) (Sc : ℂ) (Lc D.m : ℂ) hpq hpA hpB hpi1
    (Nat.cast_ne_zero.2 (hLpos 0).ne') (Nat.cast_ne_zero.2 (hLpos 1).ne')
    (Nat.cast_ne_zero.2 hSpos.ne') hprod1 hprodm
  have hpq' : ((∏ b, qq b : ℕ) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.2 (Finset.prod_pos fun b _ ↦ hqpos b).ne'
  rw [hJ, hw D.m, hw 0, hw 1, hgram, hN0, hz _ hpq']
  simp only [Nat.cast_mul, Nat.cast_prod]
  exact hscalar

section triangle_own

noncomputable section

open MeasureTheory Matrix Complex ComplexConjugate Fintype LinearMap
open WeilData Space Modulus ComplexInnerProductSpace

seal U w Int.add instInv

attribute [local implicit_reducible] Data.GridIndex BlockIndex kernelPair

theorem own_exists_isTriangle {P} (D : Data P) (z : Bool) : ∃ d, IsTriangle D.m (D.triangleOrder z) D.CostsSquares (D.triLift z) d
    (fun i ↦ (D.triNegEquiv z i).toLinearIsometry.comp (D.triBase z).subtypeₗᵢ) (z = false) := by
  let b i ϑ n [Fintype n] := (D.gridChar ϑ (!z) (0 + i) n)⁻¹ * upsilonU1 ^ card n
  have L {i n} (h : i + n < D.m) := isEdgeFamily_of_paramsCorrespond (D.gridChar · _ _) false
    (D.paramsCorrespond_grid _ z i 0 n rfl)
  choose! Φ F using fun i n h ↦ Exists.intro _
    (isEdgeFamily_of_paramsCorrespond (b i) true (@paramsCorrespond_first_arrow n _ D i z h).1)
  have R {n i} h := Exists.intro _
    (isEdgeFamily_of_paramsCorrespond (b i) true (@paramsCorrespond_first_arrow n _ D i z h).2)
  choose! p H using fun i h ϑ ↦ (L h).exists_adjoint_first_arrow (gridSpace ..) (gridSpace ..) ϑ
    (inclusionDatum (triangleModulus z ϑ).ResRing) (F i 0 h)
  let e ϑ i : ∀ n, Matrix (D.GridIndex z 0 (n + 1)) _ _ → ℂ := Nat.rec (p i ϑ) fun _ ↦ nextDatum
  refine ⟨fun ϑ i n ↦ modDescent _ _ (b i ϑ) (Φ i n) (e ϑ i n) .., ⟨own_CostsSquares_one, fun h h' e ↦ own_CostsSquares_mul h h' e, fun i n h ↦ ?sq, fun i h ϑ y ↦ ?len⟩⟩
  case len =>
    refine ⟨H i h ϑ _, ?_⟩
    -- first the injectivity/membership statement of the Rallis inner product
    have hs := ((D.hasSum_inner_triLift z i h).choose_spec ϑ y).1
    -- the vector pulled back to the base corner has the right Gram pairing with the base
    have key : ∀ w : D.TriForm z (i + 1) 0,
        (∀ x : D.TriForm z 0 0, ⟪(D.triNegEquiv z (i + 1)).symm w, x⟫ =
          ⟪D.triLift z ϑ i 0 (D.triNegEquiv z i y.1), D.triLift z ϑ i 0 (D.triNegEquiv z i x)⟫) →
        ∃ v : ↥(D.triBase z), D.triNegEquiv z (i + 1) v.1 = w ∧ (v = 0 → y = 0) := by
      intro w hw
      obtain ⟨hmem, hzero⟩ := hs _ hw
      refine ⟨⟨_, hmem⟩, (D.triNegEquiv z (i + 1)).apply_symm_apply w, fun h0 ↦ hzero ?_⟩
      exact congrArg Subtype.val h0
    exact key _ fun x ↦ ((D.triNegEquiv z i.succ).symm.inner_map_eq_flip ..).trans (H i h ..).symm
  obtain ⟨⟨H, g⟩, h₀, h₁, h₀', h₁', ⟨P, h₂⟩, _, h₂'⟩ := exists_isTameFor_costsSquares_one ⟨_,
    fun _ ↦ (n + 1) * D.h, _, _, by simpa using!
    (hasWeight_upsilonU1_pow (n.succ * D.h)).inv.mul (D.chi_hasWeight.zpow n.succ), by simp_all,
    ⟨D.nat_le_of_hasLogBound, le_rfl⟩, by clear * -; grind, fun _ ↦ by
    grw [le_of_add_le_right h.le]; use D.le_of_hasLogBound⟩ (D.omega_zpow_ne_one _) (cond z D.b₁ 1)
    ⟨_, n.succ_pos, by omega⟩, @L (i + 1) n (by lia), L h, F _ _ h.le, F _ _ h, R h, R h.le
  simp only [triLift, n.succ_add] at h₁ ⊢
  obtain ⟨Q, rfl⟩ := (fun s t ↦ (⟨flipPoly t s (P.map conj), by
    apply P.induction_on <;> simp +contextual [flipPoly, Int.cast_smul_eq_zsmul, pairSign,
    -zsmul_eq_mul, smul_smul, ← Units.val_mul, mul_comm (t _)]⟩ : ∃ Q, flipPoly s t (Q.map conj) =
    P)) (D.gridSigns z (i + 1) 0 _) (D.gridSigns z i 0 _)
  have ht ϑ := H (cond z 1 ϑ)
  have S := one_square (gridSpace ..) (gridSpace ..) (gridSpace ..) (gridSpace ..) h₁' h₁ h₀ h₀'
    swapFirstTwo ?s (D.t - z.toNat) ?e ?t ?u ht ?v
  have T := one_square (gridSpace ..) (gridSpace ..) (gridSpace ..) (gridSpace ..) h₂ h₀ h₁ h₂'
    swapFirstTwo ?s' 0 rfl ?t' ?u' ht ?v'
  case s | s' =>
    clear * -; simp_rw [negCount_sumElim, card_neg_gridSigns_eq_sum, ← Finset.sum_add_distrib,
      entrySign_eq]
    grind
  case t | t' | e => clear * -; simp [card_neg_gridSigns_eq_sum, card_gridIndex]; grind [Bool]
  case u | u' => cases z <;> simp [card_gridIndex, Data.h, D.t_odd.pos] <;>
    nlinarith [D.k_add_t_add_one_le_h₂, D.r_add_six_le_t]
  case v | v' =>
    clear * -; intros; apply_fun Additive.ofMul
    cases z <;> simp [b, rankTwist, gridChar, liftChar, μ₀, TameChar.pow, twist_one_spec,
      card_gridIndex] at * <;> match_scalars <;> grind
  choose C κ c _ _ S using S; choose _ _ _ _ _ T using T
  use (conj <| c · / κ), fun ϑ y z ↦ by simpa [modDescent, modDatum_eq_sum _ _ (e _ _ _)] using!
    (S _ _ (innerₛₗ ℂ z)).sum_eq_nextDatum _
  rintro rfl
  choose c₁ n₁ e₁ using @exists_conj_modKernel_eq_swap
  choose _ _ hG using (SquareLaw.sum_fourier_eq_nextDatum (D.Y n) (Fin D.t)
    (isPrimitive_primAddChar _) <| isPrimitiveMulChar_of_isTameFor <| ht ·)
  obtain ⟨⟨_, M⟩, _, M₀⟩ := h₁'.petersson_descent_eq Q, h₂'.petersson_descent_eq _
  refine ⟨g (C := C / ‖κ‖ ^ 2) (by simp [*, field]), _, ?_, fun ϑ z ↦
    have A :=
      h₁.isArrow_modDatum.1.inner_formLift_adjoint h₁.isArrow_modDatum.2 (h₂.1 _).2 (h₁.1 true).2 z
    ⟨_, A, fun y ↦ by
    let u j := (triangleModulus false ϑ).flipScalar (D.GridIndex false 0 j)
    have K := by simpa using hG ϑ (e ϑ i n) (T ϑ (formRep _ _ (u n)⁻¹ y) (innerₛₗ ℂ z))
    simp_rw [← inner_smul_right, ← inner_sum, ← (modLift ..).map_smul, ← map_sum, ← map_smul₂] at K
    repeat erw [← map_sum₂, ← modDatum_eq_sum] at K
    have K := congr(conj $(M₀ ..)).trans (by erw [map_mul, ← A, inner_conj_symm, K, ((formRep
      ..).inv_self_apply (u _) _).symm.trans
      (congrArg _ (h₀.isArrow_modDatum.1.formRep_formLift_of_eq_smul (k := u _) (by
      erw [pairWeil_apply, G.onHom_scalarFin]) _)), (formRep ..).self_inv_apply, inner_eq_petersson,
      h₂.isArrow_modDatum.2.coe_formLift, funext (formRep_apply _ _),
      ← ThetaKernel.lift_omega_left _ (h₁'.1.form_mem_rapidFunctions _).1 (1, u _)])
    erw [← inner_formRep (u n)⁻¹, inner_eq_petersson, funext (formRep_apply _ _),
      h₀'.isArrow_modDatum.2.coe_formLift]
    simp [petersson, ↓conj_petersson] at K
    simp [Space.lift, ← integral_conj, u, rep_apply_apply, e₁, petersson, -θ_apply,
      ← pairTheta.eq_1, ← modKernel.eq_1, mul_assoc, mul_left_comm _ (c₁ ..)] at K M ⊢
    erw [K, (eq_inv_mul_iff_mul_eq₀ (by simpa using left_ne_zero_of_mul_eq_one (n₁ ..))).2 (M ..)]
    simp [← mul_assoc]; rfl⟩⟩
  apply_rules (transparency := .instances) [own_CostsSquares_mul _ _ (zero_add 0).le] <;> first
    | exact own_CostsSquares_of_norm_sq_eq_mul_card_zpow 1 _ 0 (by simp [*, lValueProd, div_pow]; rfl)
    | exact own_CostsSquares_of_norm_sq_eq_mul_card_zpow 1 1 (-.ofNat _) (by simp [field]; tauto)
    | exact own_CostsSquares_of_norm_sq_eq_mul_card_zpow 1 1 (.ofNat _) (by simp [inv_eq_iff_eq_inv, field]; tauto)

end

end triangle_own

/-- Injectivité de la chaîne, avec notre formule de norme `own_inner_iotaAtLevel` et notre `relIndex`. -/
theorem own_iotaAtLevel_injective_BQ6 {P} (D : Data P) (ϑ : D.MFoldTwist) :
    Function.Injective (D.iotaAtLevel ϑ.toTameChar) := by
  rw [injective_iff_map_eq_zero]
  intro y e
  have hin := own_inner_iotaAtLevel D ϑ y y
  rw [e, inner_zero_left] at hin
  have hidx0 : (stdLevelIndex (levelOf (D.levelPlaces ϑ.toTameChar).placeAt
      (Data.lastResLevel ϑ.toTameChar)) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.2 (own_relIndex_ne_zero_of_isLevel _)
  have hcard0 : (Fintype.card (WeylIndex (D.Y D.m) D.columnsY) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have hself : inner ℂ (weightedChain (Data.triangleOrder false) (D.triLift false) ϑ 0 D.m y.1)
      (weightedChain (Data.triangleOrder false) (D.triLift false) ϑ 0 D.m y.1) = 0 := by
    have := hin.symm
    rcases mul_eq_zero.1 this with h1 | h1
    · exact (mul_ne_zero hidx0 hcard0 h1).elim
    · exact h1
  have hu := inner_self_eq_zero.1 hself
  exact own_eq_zero_of_weightedChain (own_exists_isTriangle D false).choose_spec D.m 0
    (by omega) y hu

set_option backward.isDefEq.respectTransparency false in
theorem own_hasRigidLabels_spaceY_zero {P} (D : Data P) : D.HasRigidLabels (D.spaceY 0) :=
  fun p x ↦ by
  refine D.occurringLabels_subsingleton _ (own_iotaAtLevel_injective_BQ6 D 1)
    (D.exists_isSphericalWith_iota p).choose_spec x _ 1 (fun y ↦ ⟨blockNumber_eq_zero _, fun k g h e ↦ congr($(D.algFormRep_iota _
    _ y _ _ (reduceFamily_atSplit (.inl x) k) (Sum.rec ?_ (by simp)) ?_).1).trans
    (by rw [Finset.prod_eq_single (.inl x)] <;> simp_all [-Finset.prod_mul_distrib,
    Matrix.toSquareBlock, Matrix.toSquareBlockProp, -Matrix.GeneralLinearGroup.val_det_apply];
        rfl)⟩) (fun a b h ↦ by_contra fun e ↦ ((D.omega_zpow_ne_one (a - b)) _).2 x.2.2.1 ?_)
    (by simp) fun _ ↦ D.omega_zpow_mul_pow_eq_one _ (one_pow _)
  iterate 2 exact (by cases eq_or_ne · x <;> aesop)
  simp_all [TameChar.pow, (1 : D.MFoldTwist).1.ψ_eq_one x.2.1 nofun, chosen, sub_eq_add_neg,
    zpow_add]


section volume_own

open Fint LinearMap Module Polynomial Matrix

/-- Variante de `own_finrank_rows_eq_finrank_goodForms` avec nos deux énoncés de rigidité des labels. -/
theorem own_finrank_rows_eq_finrank_goodForms_BQ6 {P : Parameters} (D : Data P) (j : D.LiftIndex) :
    D.rowDim = finrank ℂ (D.goodForms (D.spaceW j)) := by
  have h := D.trace_heckeOnGood_eq (own_hasRigidLabels_spaceY_zero D) (own_hasRigidLabels_spaceW D j) 1
  rw [MonoidHom.map_one, MonoidHom.map_one, LinearMap.trace_one, LinearMap.trace_one] at h
  exact_mod_cast h

theorem own_volume_iota_eq_prod_liftVolume_BQ6 {P : Parameters} (D : Data P) :
    ∃ c, D.CostsSquares (D.m * D.m) c ∧ ∀ ϑ, D.𝔷 ϑ ≠ 0 ∧
      D.𝔷 ϑ = ‖c ϑ‖ ^ D.rowDim * ∏ j ∈ Icc 1 D.m, D.liftVolume ϑ j := by
  -- (1) constants of the single lifts (heavy input: theta lift + Rallis inner product)
  choose! A hA H using (@Data.auxLift_injective_and_hasSum_inner _ D ⟨·, ·⟩)
  -- (2) constants of the first arrows of the triangle
  choose! C _ g using D.hasSum_inner_triLift false
  -- (3) Hecke operators p ϑ i realising both Gram forms (heavy input)
  choose! p e e' using fun (ϑ : D.MFoldTwist) i h ↦
    D.exists_common_hecke_rallis (ϑ.pow _) _ (a' := _ * (D.auxPair ϑ 1).gramFactor)
    (V := D.spaceY 0) (fun _ ↦ (g i h ϑ · _)) (H (i + 1) (by simpa) _).2
  -- (4) the triangle and its chain Gram formula (heavy input exists_isTriangle)
  choose κ hκ T hT K using own_inner_weightedChain_eq (own_exists_isTriangle D false).choose_spec
    rfl (fun ϑ i ↦ C i • D.heckeOnGood _ _)
    (fun i h ϑ x ↦ (e ϑ i h x ·.1 |>.trans (inner_smul_right ..).symm)) _ _ (zero_add _)
  -- (5) index of the last level
  obtain ⟨γ, l, hidx⟩ := own_stdLevelIndex_lastResLevel_eq D
  -- volume of a single lift
  have hvol : ∀ (ϑ : D.MFoldTwist) (i : ℕ), i < D.m → D.liftVolume ϑ (i + 1) =
      (A (i + 1) * (D.auxPair ϑ.toTameChar 1).gramFactor) ^ D.rowDim *
        (D.heckeOnGood (D.spaceY 0) (p ϑ i)).det := by
    intro ϑ i hi
    have hmem : i + 1 ∈ D.LiftIndex := ⟨by omega, by omega⟩
    have h1 := own_normDet_sq_eq_pow_mul_det (D.goodLift (ϑ.pow (i + 1)) (i + 1))
      (D.heckeOnGood (D.spaceW (i + 1)) (p ϑ i))
      (a := A (i + 1) * (D.auxPair ϑ.toTameChar 1).gramFactor) (fun x y ↦ e' ϑ i hi x.1 y.1)
    have h2 : D.rowDim = finrank ℂ (D.goodForms (D.spaceW (i + 1))) :=
      own_finrank_rows_eq_finrank_goodForms_BQ6 D ⟨i + 1, hmem⟩
    have h3 := own_det_heckeOnGood_eq D (own_hasRigidLabels_spaceW D ⟨i + 1, hmem⟩)
      (own_hasRigidLabels_spaceY_zero D) (p ϑ i)
    have h3' : LinearMap.det ((D.heckeOnGood (D.spaceW (i + 1))) (p ϑ i)) =
        LinearMap.det ((D.heckeOnGood (D.spaceY 0)) (p ϑ i)) := h3
    calc D.liftVolume ϑ (i + 1)
        = ((D.goodLift (ϑ.pow (i + 1)) (i + 1)).normDet : ℂ) ^ 2 := rfl
      _ = (A (i + 1) * (D.auxPair ϑ.toTameChar 1).gramFactor) ^ finrank ℂ (D.goodForms (D.spaceW (i + 1))) *
            LinearMap.det ((D.heckeOnGood (D.spaceW (i + 1))) (p ϑ i)) := h1
      _ = (A (i + 1) * (D.auxPair ϑ.toTameChar 1).gramFactor) ^ D.rowDim *
            LinearMap.det ((D.heckeOnGood (D.spaceY 0)) (p ϑ i)) := by rw [h3', ← h2]
  -- volume of the chain
  have hΘ : ∀ ϑ : D.MFoldTwist, D.𝔷 ϑ =
      ((↑(stdLevelIndex (levelOf (D.levelPlaces ϑ.toTameChar).placeAt (Data.lastResLevel ϑ.toTameChar))) :
          ℂ) * ↑(Fintype.card (WeylIndex (D.Y D.m) D.columnsY)) *
        (κ ϑ * (↑(Data.triangleOrder false ϑ 0) * ↑(Data.triangleOrder false ϑ 1) ^ D.m /
          ↑(Data.triangleOrder false ϑ D.m)))) ^ D.rowDim * (T ϑ).det := by
    intro ϑ
    have h1 := own_normDet_sq_eq_pow_mul_det (D.Θ ϑ) (T ϑ)
      (a := (↑(stdLevelIndex (levelOf (D.levelPlaces ϑ.toTameChar).placeAt
          (Data.lastResLevel ϑ.toTameChar))) : ℂ) * ↑(Fintype.card (WeylIndex (D.Y D.m) D.columnsY)) *
        (κ ϑ * (↑(Data.triangleOrder false ϑ 0) * ↑(Data.triangleOrder false ϑ 1) ^ D.m /
          ↑(Data.triangleOrder false ϑ D.m))))
      (fun x y ↦ by
        have hi := own_inner_iotaAtLevel D ϑ x.1 y.1
        have hk := K ϑ x.1 y
        have hk' : inner ℂ ((weightedChain (Data.triangleOrder false) (D.triLift false) ϑ 0 D.m) x.1.1)
            ((weightedChain (Data.triangleOrder false) (D.triLift false) ϑ 0 D.m) y.1.1) =
            κ ϑ * (↑(Data.triangleOrder false ϑ 0) * ↑(Data.triangleOrder false ϑ 1) ^ D.m /
              ↑(Data.triangleOrder false ϑ D.m)) * inner ℂ x ((T ϑ) y) := hk
        calc inner ℂ ((D.Θ ϑ) x) ((D.Θ ϑ) y)
            = _ * _ * inner ℂ ((weightedChain (Data.triangleOrder false) (D.triLift false) ϑ 0 D.m) x.1.1)
              ((weightedChain (Data.triangleOrder false) (D.triLift false) ϑ 0 D.m) y.1.1) := hi
          _ = _ := by rw [hk']; ring)
    exact h1
  -- a nonnegative real number viewed in ℂ equals the cast of its norm
  have hreal : ∀ r : ℝ, 0 ≤ r → (r : ℂ) = ((‖(r : ℂ)‖ : ℝ) : ℂ) := by
    intro r hr
    rw [Complex.norm_real, Real.norm_of_nonneg hr]
  -- the constant part of c
  set c0 : ℂ := (∏ i ∈ range D.m, C i / A (i + 1)) *
    ↑(Fintype.card (WeylIndex (D.Y D.m) D.columnsY)) * γ with hc0
  have hf : D.CostsSquares 0 (fun ϑ : D.MFoldTwist ↦
      c0 * (↑(Fintype.card (D.𝔪 ϑ.toTameChar 0).ResRing) : ℂ) ^ l) := by
    refine own_CostsSquares_of_norm_sq_eq_mul_card_zpow 0 (‖c0‖ ^ 2) (l * 2) ?_
    intro ϑ
    rw [norm_mul, norm_zpow, Complex.norm_natCast, mul_pow]
    congr 1
    rw [← zpow_natCast, ← _root_.zpow_mul]
    rfl
  refine ⟨fun ϑ ↦ κ ϑ * (c0 * (↑(Fintype.card (D.𝔪 ϑ.toTameChar 0).ResRing) : ℂ) ^ l),
    own_CostsSquares_mul hκ hf (le_of_eq (Nat.add_zero _)), fun ϑ ↦ ⟨?_, ?_⟩⟩
  · -- nonvanishing: the chain is injective on rows
    have hker : LinearMap.ker (D.Θ ϑ) = ⊥ :=
      LinearMap.ker_eq_bot.2 ((own_iotaAtLevel_injective_BQ6 D ϑ).comp Subtype.coe_injective)
    have hnd : (D.Θ ϑ).normDet ≠ 0 := fun h0 ↦
      (LinearMap.normDet_eq_zero_iff_ker_ne_bot.1 h0) hker
    show ((D.Θ ϑ).normDet : ℂ) ^ 2 ≠ 0
    exact pow_ne_zero 2 (Complex.ofReal_ne_zero.2 hnd)
  · -- the equality of volumes
    -- notation: δ, Nl and the three weights, all nonzero or opaque
    set δ : ℂ := (D.auxPair ϑ.toTameChar 1).gramFactor with hδ
    set Nl : ℂ := (↑(Fintype.card (D.𝔪 ϑ.toTameChar 0).ResRing) : ℂ) ^ l with hNl
    have hw0 : ((Data.triangleOrder false ϑ 0 : ℕ) : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.2 (NeZero.ne _)
    have hw1 : ((Data.triangleOrder false ϑ 1 : ℕ) : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.2 (NeZero.ne _)
    have hwm : ((Data.triangleOrder false ϑ D.m : ℕ) : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.2 (NeZero.ne _)
    -- products over the m rows
    have hPA : ∏ i ∈ range D.m, A (i + 1) ≠ 0 := by
      rw [Finset.prod_ne_zero_iff]
      intro i hi
      have := Finset.mem_range.1 hi
      exact hA _ ⟨by omega, by omega⟩
    have hdiv : ∏ i ∈ range D.m, C i / A (i + 1) =
        (∏ i ∈ range D.m, C i) / ∏ i ∈ range D.m, A (i + 1) := by
      rw [Finset.prod_div_distrib]
    have hAδ : ∏ i ∈ range D.m, (A (i + 1) * δ) = (∏ i ∈ range D.m, A (i + 1)) * δ ^ D.m := by
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]
    -- (a) determinant of T
    have hdetT : (T ϑ).det = (∏ i ∈ range D.m, C i) ^ D.rowDim *
        ∏ i ∈ range D.m, (D.heckeOnGood (D.spaceY 0) (p ϑ i)).det := by
      rw [hT ϑ, ← Finset.range_eq_Ico]
      have : ∀ i ∈ range D.m, (C i • D.heckeOnGood (D.spaceY 0) (p ϑ i)).det =
          C i ^ D.rowDim * (D.heckeOnGood (D.spaceY 0) (p ϑ i)).det :=
        fun i _ ↦ LinearMap.det_smul _ _
      rw [Finset.prod_congr rfl this, Finset.prod_mul_distrib, Finset.prod_pow]
    -- (b) product of the lift volumes
    have hIcc : Icc 1 D.m = Ico 1 (D.m + 1) := by ext x; simp only [mem_Icc, mem_Ico]; omega
    have hlv : ∏ j ∈ Icc 1 D.m, D.liftVolume ϑ j = (∏ i ∈ range D.m, (A (i + 1) * δ)) ^ D.rowDim *
        ∏ i ∈ range D.m, (D.heckeOnGood (D.spaceY 0) (p ϑ i)).det := by
      rw [hIcc, Finset.prod_Ico_eq_prod_range, Nat.add_sub_cancel]
      have : ∀ i ∈ range D.m, D.liftVolume ϑ (1 + i) = (A (i + 1) * δ) ^ D.rowDim *
          (D.heckeOnGood (D.spaceY 0) (p ϑ i)).det := by
        intro i hi
        rw [add_comm]
        exact hvol ϑ i (Finset.mem_range.1 hi)
      rw [Finset.prod_congr rfl this, Finset.prod_mul_distrib, Finset.prod_pow]
    -- (c) the constant identity
    have hid := hidx ϑ
    dsimp only at hid
    have hkey : ((↑(stdLevelIndex (levelOf (D.levelPlaces ϑ.toTameChar).placeAt
          (Data.lastResLevel ϑ.toTameChar))) : ℂ) * ↑(Fintype.card (WeylIndex (D.Y D.m) D.columnsY)) *
        (κ ϑ * (↑(Data.triangleOrder false ϑ 0) * ↑(Data.triangleOrder false ϑ 1) ^ D.m /
          ↑(Data.triangleOrder false ϑ D.m)))) * ∏ i ∈ range D.m, C i =
        (κ ϑ * (c0 * Nl)) * ∏ i ∈ range D.m, (A (i + 1) * δ) := by
      rw [hid, hAδ, hc0, hdiv]
      field_simp
      ring
    -- (d) the identity in ℂ
    have hcomplex : D.𝔷 ϑ = (κ ϑ * (c0 * Nl)) ^ D.rowDim * ∏ j ∈ Icc 1 D.m, D.liftVolume ϑ j := by
      rw [hΘ ϑ, hdetT, hlv]
      calc _ = (((↑(stdLevelIndex (levelOf (D.levelPlaces ϑ.toTameChar).placeAt
          (Data.lastResLevel ϑ.toTameChar))) : ℂ) * ↑(Fintype.card (WeylIndex (D.Y D.m) D.columnsY)) *
          (κ ϑ * (↑(Data.triangleOrder false ϑ 0) * ↑(Data.triangleOrder false ϑ 1) ^ D.m /
            ↑(Data.triangleOrder false ϑ D.m)))) * ∏ i ∈ range D.m, C i) ^ D.rowDim *
          ∏ i ∈ range D.m, (D.heckeOnGood (D.spaceY 0) (p ϑ i)).det := by
            rw [mul_pow]; ring
        _ = ((κ ϑ * (c0 * Nl)) * ∏ i ∈ range D.m, (A (i + 1) * δ)) ^ D.rowDim *
          ∏ i ∈ range D.m, (D.heckeOnGood (D.spaceY 0) (p ϑ i)).det := by rw [hkey]
        _ = _ := by rw [mul_pow]; ring
    -- (e) pass to norms: both volumes are nonnegative reals
    have hz : D.𝔷 ϑ = (((D.Θ ϑ).normDet ^ 2 : ℝ) : ℂ) := by
      show ((D.Θ ϑ).normDet : ℂ) ^ 2 = _
      push_cast; rfl
    have hP : ∏ j ∈ Icc 1 D.m, D.liftVolume ϑ j =
        ((∏ j ∈ Icc 1 D.m, ((D.goodLift (ϑ.pow j) j).normDet ^ 2 : ℝ) : ℝ) : ℂ) := by
      rw [Complex.ofReal_prod]
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      show ((D.goodLift (ϑ.pow j) j).normDet : ℂ) ^ 2 = _
      push_cast; rfl
    have hP0 : 0 ≤ ∏ j ∈ Icc 1 D.m, ((D.goodLift (ϑ.pow j) j).normDet ^ 2 : ℝ) :=
      Finset.prod_nonneg fun j _ ↦ sq_nonneg _
    have hnorm : ‖D.𝔷 ϑ‖ = ‖κ ϑ * (c0 * Nl)‖ ^ D.rowDim *
        ‖∏ j ∈ Icc 1 D.m, D.liftVolume ϑ j‖ := by
      rw [hcomplex, norm_mul, norm_pow]
    have hz' : D.𝔷 ϑ = ((‖D.𝔷 ϑ‖ : ℝ) : ℂ) := by
      rw [hz]; exact hreal _ (sq_nonneg _)
    have hP' : ∏ j ∈ Icc 1 D.m, D.liftVolume ϑ j =
        ((‖∏ j ∈ Icc 1 D.m, D.liftVolume ϑ j‖ : ℝ) : ℂ) := by
      rw [hP]; exact hreal _ hP0
    calc D.𝔷 ϑ = ((‖D.𝔷 ϑ‖ : ℝ) : ℂ) := hz'
      _ = (((‖κ ϑ * (c0 * Nl)‖ ^ D.rowDim *
        ‖∏ j ∈ Icc 1 D.m, D.liftVolume ϑ j‖ : ℝ)) : ℂ) := by rw [hnorm]
      _ = _ := by rw [Complex.ofReal_mul, Complex.ofReal_pow, ← hP']


end volume_own

end RHClosure

/- Statements identical to the originals. -/
example : (type_of% @RHClosure.own_CostsSquares_mul) = (type_of% @Data.CostsSquares.mul) := rfl
example : (type_of% @RHClosure.own_CostsSquares_of_norm_sq_eq_mul_card_zpow) =
    (type_of% @Data.CostsSquares.of_norm_sq_eq_mul_card_zpow) := rfl
example : (type_of% @RHClosure.own_relIndex_ne_zero_of_isLevel.{0, 0}) =
    (type_of% @relIndex_ne_zero_of_isLevel.{0, 0}) := rfl
example : (type_of% @RHClosure.own_inner_iotaAtLevel) = (type_of% @Data.inner_iotaAtLevel) := rfl
example : (type_of% @RHClosure.own_stdLevelIndex_lastResLevel_eq) =
    (type_of% @Data.stdLevelIndex_lastResLevel_eq) := rfl
example : (type_of% @RHClosure.own_hasRigidLabels_spaceW) = (type_of% @Data.hasRigidLabels_spaceW) := rfl
example : (type_of% @RHClosure.own_hasRigidLabels_spaceY_zero) =
    (type_of% @Data.hasRigidLabels_spaceY_zero) := rfl
example : (type_of% @RHClosure.own_exists_isTriangle) = (type_of% @Data.exists_isTriangle) := rfl
example : (type_of% @RHClosure.own_volume_iota_eq_prod_liftVolume_BQ6) =
    (type_of% @Data.volume_iota_eq_prod_liftVolume) := rfl

/- Controls. -/
assert_avoids RHClosure.own_CostsSquares_mul : Data.CostsSquares.mul
assert_avoids RHClosure.own_CostsSquares_of_norm_sq_eq_mul_card_zpow : Data.CostsSquares.of_norm_sq_eq_mul_card_zpow
assert_avoids RHClosure.own_relIndex_ne_zero_of_isLevel : relIndex_ne_zero_of_isLevel
assert_avoids RHClosure.own_inner_iotaAtLevel : Data.inner_iotaAtLevel
assert_avoids RHClosure.own_stdLevelIndex_lastResLevel_eq : Data.stdLevelIndex_lastResLevel_eq
assert_avoids RHClosure.own_hasRigidLabels_spaceW : Data.hasRigidLabels_spaceW
assert_avoids RHClosure.own_hasRigidLabels_spaceY_zero : Data.hasRigidLabels_spaceY_zero
assert_avoids RHClosure.own_exists_isTriangle : Data.exists_isTriangle
assert_avoids RHClosure.own_volume_iota_eq_prod_liftVolume_BQ6 : Data.volume_iota_eq_prod_liftVolume
audit_external RHClosure.own_CostsSquares_mul
audit_external RHClosure.own_CostsSquares_of_norm_sq_eq_mul_card_zpow
audit_external RHClosure.own_relIndex_ne_zero_of_isLevel
audit_external RHClosure.own_inner_iotaAtLevel
audit_external RHClosure.own_stdLevelIndex_lastResLevel_eq
audit_external RHClosure.own_hasRigidLabels_spaceW
audit_external RHClosure.own_hasRigidLabels_spaceY_zero
audit_external RHClosure.own_exists_isTriangle
audit_external RHClosure.own_volume_iota_eq_prod_liftVolume_BQ6
#print axioms RHClosure.own_CostsSquares_mul
#print axioms RHClosure.own_CostsSquares_of_norm_sq_eq_mul_card_zpow
#print axioms RHClosure.own_relIndex_ne_zero_of_isLevel
#print axioms RHClosure.own_inner_iotaAtLevel
#print axioms RHClosure.own_stdLevelIndex_lastResLevel_eq
#print axioms RHClosure.own_hasRigidLabels_spaceW
#print axioms RHClosure.own_hasRigidLabels_spaceY_zero
#print axioms RHClosure.own_exists_isTriangle
#print axioms RHClosure.own_volume_iota_eq_prod_liftVolume_BQ6
