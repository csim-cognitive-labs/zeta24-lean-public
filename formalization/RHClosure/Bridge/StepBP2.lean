import Bridge.StepBJ1
import Bridge.StepAK

namespace RHClosure
section S
open Data Filling Module Submodule
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3

variable {P} (D : Data P)

noncomputable def bp2Unfold : D.filling.GRes →* D.G :=
  MonoidHom.mk' (fun x (x1 : (i : Fin 2) × D.ChosenPlace i) => x x1.1 x1.2) (fun _ _ => rfl)

noncomputable def bp2ρ : Representation ℂ D.filling.GRes (SubmoduleElem (D.principalForms (D.spaceY 0))) :=
  (D.principalRep (D.spaceY 0)).comp (bp2Unfold D)

noncomputable def bp2Q : EuclideanSpace ℂ (D.filling.Classes × D.filling.BesselCoord) →ₗ[ℂ]
    SubmoduleElem (D.principalForms (D.spaceY 0)) := D.filling_fits.poincareMap.1

noncomputable def bp2c : ℝ := MeasureTheory.volume.real D.filling.stdPrincipalLevel.toSubgroup.carrier

noncomputable def bp2g : (i : Fin 2) → MonoidAlgebra ℂ ((w : D.filling.chosenPlaces i) → GL D.shape.BesselIndex (ResField w.1)) :=
  fun _ => ∑ c ∈ goodTuples (P.Mω D.s) (Fintype.card D.shape.BesselIndex), tupleIdem D.shape.BesselIndex c

theorem bp2_coeff_piTensorElem {ι : Type} [Fintype ι] {G : ι → Type} [∀ i, Group (G i)] [∀ i, Finite (G i)]
    (x : ∀ i, MonoidAlgebra ℂ (G i)) (t : ∀ i, G i) :
    (piTensorElem x).coeff t = ∏ i, (x i).coeff (t i) := rfl

theorem bp2_coeff_sum {G : Type} [Group G] {α : Type} (S : Finset α) (f : α → MonoidAlgebra ℂ G) (t : G) :
    (∑ a ∈ S, f a).coeff t = ∑ a ∈ S, (f a).coeff t := by
  classical
  induction S using Finset.induction_on with
  | empty => rfl
  | insert a S ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, MonoidAlgebra.coeff_add]
    exact congrArg ((f a).coeff t + ·) ih

theorem bp2_coeff_tupleIdem {ι : Type} [Fintype ι] {k : ι → Type} [∀ w, Field (k w)] [∀ w, Finite (k w)]
    {n : Type} [Fintype n] (c : ∀ w, Polynomial (k w)) (t : ∀ w, GL n (k w)) :
    (tupleIdem n c).coeff t = ∏ w, (labelIdem n (c w)).coeff (t w) := rfl


theorem bp2_coeff (s : D.filling.GRes) :
    (piTensorElem (bp2g D)).coeff s = D.e₀.coeff (bp2Unfold D s) := by
  have hL : (piTensorElem (bp2g D)).coeff s = ∏ i : Fin 2, ∑ c ∈ goodTuples (P.Mω D.s) (Fintype.card D.shape.BesselIndex),
      ∏ w, (labelIdem D.shape.BesselIndex (c w)).coeff (s i w) := by
    rw [bp2_coeff_piTensorElem]
    refine Finset.prod_congr rfl fun i _ => ?_
    unfold bp2g
    rw [bp2_coeff_sum]
    exact Finset.sum_congr rfl fun c _ => bp2_coeff_tupleIdem c (s i)
  have hR : D.e₀.coeff (bp2Unfold D s) = ∑ c ∈ D.goodTupleFamilies,
      ∏ x, (labelIdem D.RowIndex (c x)).coeff (bp2Unfold D s x) := by
    unfold Data.e₀
    rw [bp2_coeff_sum]
    exact Finset.sum_congr rfl fun c _ => bp2_coeff_tupleIdem c _
  rw [hL, hR]
  rw [Finset.prod_univ_sum]
  unfold Data.goodTupleFamilies
  rw [Finset.sum_map]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Fintype.prod_sigma]
  rfl

theorem bp2_asAlgebraHom_eq_sum {H V : Type*} [Group H] [Fintype H] [AddCommGroup V] [Module ℂ V]
    (σ : Representation ℂ H V) (e : MonoidAlgebra ℂ H) :
    σ.asAlgebraHom e = ∑ s, e.coeff s • σ s :=
  Finsupp.sum_fintype _ _ (by simp)

theorem bp2_idempotent :
    (bp2ρ D).asAlgebraHom (piTensorElem (bp2g D)) = (D.principalRep (D.spaceY 0)).asAlgebraHom D.e₀ := by
  let : Fintype D.G := Fintype.ofFinite _
  let : Fintype D.filling.GRes := Fintype.ofFinite _
  rw [bp2_asAlgebraHom_eq_sum, bp2_asAlgebraHom_eq_sum]
  let e : D.filling.GRes ≃ D.G := (Equiv.piCurry fun (i : Fin 2) (w : D.ChosenPlace i) =>
    GL D.RowIndex (ResField (D.chosen ⟨i, w⟩))).symm
  refine Fintype.sum_equiv e _ _ fun s => ?_
  rw [bp2_coeff]
  rfl

theorem bp2_hasLogLower_of_le {F G l' : ℝ} [h : D.HasLogLower G l'] (hGF : G ≤ F) : D.HasLogLower F l' := by
  have h1 : Real.exp l' ≤ G := own_out_lower (D := D)
  first
    | exact ⟨le_trans h1 hGF⟩
    | exact ⟨by simpa using le_trans h1 hGF⟩

theorem bp2_lt_of_hasLogBound {F G l l' : ℝ} [D.HasLogUpper F l] [D.HasLogLower G l']
    (e : l < l' := by clear_aux_decl; clear * - D; (repeat clear ‹_›); grind (splits := 99) [D.scale]) :
    F < G := by
  have h1 : |F| ≤ Real.exp l := own_out_upper (D := D)
  have h2 : Real.exp l' ≤ G := own_out_lower (D := D)
  exact lt_of_le_of_lt (le_abs_self F) (lt_of_le_of_lt h1 (lt_of_lt_of_le (Real.exp_lt_exp.2 e) h2))

/-! ### Le nombre d'indices des lignes -/

theorem bp2_m_even : Even D.m := by
  obtain ⟨e, he, _⟩ := D.m_pow
  exact ⟨2 ^ e, by rw [he, pow_succ]; ring⟩

theorem bp2_card_rowIndex : Fintype.card D.RowIndex = D.r := by
  have hmr : D.m ≤ D.r + 1 := by
    have h : D.m + 1 ≤ D.r := own_nat_le_of_hasLogBound D (l := _) (l' := _) (A := D.m + 1) (B := D.r) 
    omega
  have hk : D.k = D.r + 1 - D.m := rfl
  obtain ⟨j, hj⟩ := bp2_m_even D
  have h10000 : 10000 ≤ D.m := own_nat_le_of_hasLogBound D
  have h2 : 2 ≤ D.m := by
    have h10000' := h10000
    omega
  have hk1 : 1 ≤ D.k := by
    have h100 : 100 * D.m ≤ D.k := own_nat_le_of_hasLogBound D
    omega
  rw [Fintype.card_eq_nat_card]
  simp only [Data.RowIndex, Shape.BesselIndex, SplitIndex, Shape.MiddleIndex, Data.ϱ, Data.n, Data.InitIndex,
    Data.X, Nat.card_sum, Nat.card_fin, Nat.card_unique,
    Nat.zero_mul, Nat.add_zero]
  omega

theorem bp2_hb (i : Fin 2) :
    ((1 - bp2g D i).coeff 1).re ≤ (D.filling.b ^ 8)⁻¹ / 2 := by
  have hN := bp2_hasLogLower_of_le D (le_sub_iff_add_le.2 (own_le_of_hasLogBound D) : D.b ^ 9 ≤ D.N - 1)
  -- le nombre d'indices est le rang r : on travaille avec `D.r`, puis on transporte
  have hr : Fintype.card D.shape.BesselIndex = D.r := bp2_card_rowIndex D
  have h1r' : 1 < D.r := Nat.cast_lt.1 (bp2_lt_of_hasLogBound D)
  have hrq' : D.r < D.g i := Nat.cast_lt.1 (bp2_lt_of_hasLogBound D)
  have hε1' : (1 + (P.Mω D.s : ℝ) + 2 * (D.r : ℝ)) / (D.g i : ℝ) ≤ 1 := own_le_of_hasLogBound D
  have hL' : 2 * (D.r : ℝ) * (2 * ((D.r : ℝ) * Real.log (D.g i : ℝ)) + 1) * (9 * D.logB) ≤
      (numInfPlaces D.E : ℝ) := own_le_of_hasLogBound D
  have hfin' : (numInfPlaces D.E : ℝ) * ((1 + (P.Mω D.s : ℝ) + 2 * (D.r : ℝ)) / (D.g i : ℝ)) +
      Real.exp (-(9 * D.logB)) ≤ (D.b ^ 8)⁻¹ / 2 := own_le_of_hasLogBound D
  have h1r : 1 < Fintype.card D.shape.BesselIndex := by rw [hr]; exact h1r'
  have hrq : Fintype.card D.shape.BesselIndex < D.g i := by rw [hr]; exact hrq'
  have hε1 : (1 + (P.Mω D.s : ℝ) + 2 * (Fintype.card D.shape.BesselIndex : ℝ)) / (D.g i : ℝ) ≤ 1 := by
    rw [hr]; exact hε1'
  have hL : 2 * (Fintype.card D.shape.BesselIndex : ℝ) * (2 * ((Fintype.card D.shape.BesselIndex : ℝ) *
      Real.log (D.g i : ℝ)) + 1) * (9 * D.logB) ≤ (numInfPlaces D.E : ℝ) := by
    rw [hr]; exact hL'
  have h := bad_share_le (n := D.shape.BesselIndex) (ι := D.filling.chosenPlaces i)
    (k := fun w => ResField w.1) (M := P.Mω D.s) (q := D.g i) _ (9 * D.logB)
    (card_resField_eq_levelPrime D.filling i) rfl (card_chosenPlaces D.filling i)
    h1r hrq hε1 le_rfl hL
  have hfin : (numInfPlaces D.E : ℝ) * ((1 + (P.Mω D.s : ℝ) + 2 * (Fintype.card D.shape.BesselIndex : ℝ)) /
      (D.g i : ℝ)) + Real.exp (-(9 * D.logB)) ≤ (D.b ^ 8)⁻¹ / 2 := by
    rw [hr]; exact hfin'
  exact le_trans h hfin

/-! ### L'arithmétique finale : coefficients -/

theorem bp2_numeric {b f N : ℝ} (hb : 1000 ≤ b) (hf0 : 0 ≤ f) (hf : f ≤ b) (hN : b ^ 9 ≤ N - 1) :
    19 / 2 * (b ^ 4)⁻¹ + f * (N - 1)⁻¹ ≤ (b ^ 2)⁻¹ := by
  have hbpos : 0 < b := by linarith
  have h9 : 0 < b ^ 9 := pow_pos hbpos 9
  -- première borne : f (N-1)⁻¹ ≤ b (b^9)⁻¹ = (b^8)⁻¹
  have h1 : (N - 1)⁻¹ ≤ (b ^ 9)⁻¹ := inv_anti₀ h9 hN
  have h2 : f * (N - 1)⁻¹ ≤ b * (b ^ 9)⁻¹ :=
    mul_le_mul hf h1 (inv_nonneg.2 (by linarith)) hbpos.le
  have h3 : b * (b ^ 9)⁻¹ = ((b ^ 2)⁻¹) ^ 4 := by
    field_simp
  -- u = (b^2)⁻¹ ≤ 10⁻⁶
  set u : ℝ := (b ^ 2)⁻¹ with hu
  have hupos : 0 < u := inv_pos.2 (pow_pos hbpos 2)
  have hu1 : u ≤ 1 / 1000000 := by
    rw [hu, inv_le_comm₀ (pow_pos hbpos 2) (by norm_num)]
    nlinarith
  have h4 : (b ^ 4)⁻¹ = u ^ 2 := by
    rw [hu]; field_simp
  rw [h4]
  have h5 : 19 / 2 * u ^ 2 + u ^ 4 ≤ u := by
    have : 19 / 2 * u + u ^ 3 ≤ 1 := by nlinarith [pow_pos hupos 2, pow_pos hupos 3]
    nlinarith [mul_le_mul_of_nonneg_left this hupos.le]
  linarith

/-! ### La comparaison par sous-espace F -/

/-- Image réciproque par un isomorphisme : la dimension ne change pas. -/
theorem bp2_finrank_comap_equiv {V V' W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup V']
    [Module ℂ V'] [AddCommGroup W] [Module ℂ W] (e : V' ≃ₗ[ℂ] V) (f : V →ₗ[ℂ] W)
    (F : Submodule ℂ W) :
    finrank ℂ (Submodule.comap (f ∘ₗ (e : V' →ₗ[ℂ] V)) F) = finrank ℂ (Submodule.comap f F) := by
  have h : Submodule.comap (f ∘ₗ (e : V' →ₗ[ℂ] V)) F = Submodule.comap (e : V' →ₗ[ℂ] V) (Submodule.comap f F) :=
    (Submodule.comap_comp _ _ _).symm
  rw [h, Submodule.comap_equiv_eq_map_symm]
  exact LinearEquiv.finrank_map_eq e.symm _

theorem bp2_comparison (c : ℂˣ)
    (F : Submodule ℂ (LinearMap.range ((D.principalRep (D.spaceY 0)).asAlgebraHom D.e₀)))
    (s : D.G) (φ : ℝ)
    (hs : (finrank ℂ (comap (((D.principalRep (D.spaceY 0)).asAlgebraHom D.e₀).rangeRestrict ∘ₗ
        D.principalRep (D.spaceY 0) s ∘ₗ D.poincare) F) : ℝ) ≤
        ((1 + φ) / 2 + 19 / 2 * (D.filling.b ^ 4)⁻¹) * finrank ℂ D.Column) :
    (finrank ℂ (comap (D.goodProjTranslate s ∘ₗ (LinearMap.comp (M₁ := D.Column) D.poincare
        (c.1 • D.ramifyingOp Finset.univ : Module.End ℂ D.Column))) F) : ℝ) ≤
      ((1 + φ) / 2 + (D.b ^ 2)⁻¹) * finrank ℂ D.Column := by
  -- p : le sous-espace des colonnes dont l'image par s puis la série de Poincaré tombe dans F
  set p : Submodule ℂ D.Column := comap (((D.principalRep (D.spaceY 0)).asAlgebraHom D.e₀).rangeRestrict ∘ₗ
        D.principalRep (D.spaceY 0) s ∘ₗ D.poincare) F with hp
  -- (a) l'image réciproque par la composée est celle de p par l'opérateur de ramification
  have ha : comap (D.goodProjTranslate s ∘ₗ (LinearMap.comp (M₁ := D.Column) D.poincare
        (c.1 • D.ramifyingOp Finset.univ : Module.End ℂ D.Column))) F =
      comap (D.ramifyingOp Finset.univ) p := by
    have hcard : (Nat.card D.G : ℂ) ≠ 0 := by
      exact_mod_cast (Nat.card_pos (α := D.G)).ne'
    ext x
    simp only [Submodule.mem_comap, LinearMap.comp_apply, LinearMap.smul_apply, map_smul, hp,
      Data.goodProjTranslate]
    rw [Submodule.smul_mem_iff _ c.ne_zero, Submodule.smul_mem_iff _ hcard]
  -- (b) dimension de la comparaison : ramification
  have hb : (finrank ℂ (comap (D.ramifyingOp Finset.univ) p) : ℝ) ≤
      finrank ℂ p + (Finset.univ : Finset D.piPlaces).card * ((D.N : ℝ) - 1)⁻¹ * finrank ℂ D.Column :=
    (D.ramifyingOp_finrank_comap_and_short Finset.univ p).1
  have hcardpi : ((Finset.univ : Finset D.piPlaces).card : ℝ) = (D.f : ℝ) := by
    rw [Finset.card_univ, Fintype.card_coe, D.card_piPlaces]
  -- (c) les inégalités de grandeur
  have hbig : (1000 : ℝ) ≤ D.b := D.filling.thousand_le_b
  have hbig' : (1000 : ℝ) ≤ D.filling.b := D.filling.thousand_le_b
  have hf : (D.f : ℝ) ≤ D.b :=
    le_trans D.filling.f_le_b (div_le_self (le_trans (by norm_num) hbig') (by norm_num))
  have hN : D.b ^ 9 ≤ (D.N : ℝ) - 1 := by
    exact le_sub_iff_add_le.2 (own_le_of_hasLogBound D)
  have hnum := bp2_numeric hbig (Nat.cast_nonneg _) hf hN
  have hdim : (0 : ℝ) ≤ finrank ℂ D.Column := Nat.cast_nonneg _
  rw [ha]
  have hη : D.filling.b = D.b := rfl
  calc (finrank ℂ (comap (D.ramifyingOp Finset.univ) p) : ℝ)
      ≤ finrank ℂ p + (D.f : ℝ) * ((D.N : ℝ) - 1)⁻¹ * finrank ℂ D.Column := by
        rw [← hcardpi]; exact hb
    _ ≤ ((1 + φ) / 2 + 19 / 2 * (D.b ^ 4)⁻¹) * finrank ℂ D.Column +
          (D.f : ℝ) * ((D.N : ℝ) - 1)⁻¹ * finrank ℂ D.Column := by
        rw [hη] at hs; linarith
    _ = ((1 + φ) / 2 + (19 / 2 * (D.b ^ 4)⁻¹ + (D.f : ℝ) * ((D.N : ℝ) - 1)⁻¹)) * finrank ℂ D.Column := by
        ring
    _ ≤ ((1 + φ) / 2 + (D.b ^ 2)⁻¹) * finrank ℂ D.Column := by
        apply mul_le_mul_of_nonneg_right _ hdim
        linarith

/-! ### Les entrées du théorème de remplissage -/

theorem bp2_hρ : ∀ (s : D.filling.GRes) (x y : SubmoduleElem (D.principalForms (D.spaceY 0))),
    inner ℂ (bp2ρ D s x) (bp2ρ D s y) = inner ℂ x y := fun _ _ _ => Space.inner_formRep ..

theorem bp2_hQ : ∀ (s : D.filling.GRes) (x y : D.filling.Classes × D.filling.BesselCoord),
    inner ℂ (bp2ρ D s (bp2Q D (EuclideanSpace.single y 1))) (bp2Q D (EuclideanSpace.single x 1)) =
      ((bp2c D : ℝ) : ℂ) * (D.filling.amplitudeSum Set.univ x.1 s y.1).ofLp (x.2, y.2) :=
  fun _ x y => D.filling_fits.petersson_poincare x y (@reduceFamily_liftResidue ..)

theorem bp2_hg : ∀ i : Fin 2, IsCentralProj (bp2g D i) := fun _ => isCentralProj_sum_tupleIdem

theorem bp2_hc : 0 < bp2c D := measureReal_pos_of_isLevel (K := D.chosenLevel)

theorem bp2_hD :
    (finrank ℂ (SubmoduleElem (LinearMap.range ((bp2ρ D).asAlgebraHom (piTensorElem (bp2g D))))) : ℝ) ≤
      (Nat.card D.filling.GRes : ℝ) * D.filling.besselDegree * mass D.E D.shape.r := by
  rw [bp2_idempotent]
  have hcard : Nat.card D.filling.GRes = Nat.card D.G :=
    Nat.card_congr (Equiv.piCurry fun (i : Fin 2) (w : D.ChosenPlace i) =>
      GL D.RowIndex (ResField (D.chosen ⟨i, w⟩))).symm
  have hr : D.shape.r = D.r := bp2_card_rowIndex D
  rw [hcard, hr]
  exact D.finrank_rows_le_mass

/-- Le but du théorème de remplissage ne dépend de l'idempotent que par le morphisme `R`. -/
theorem bp2_transport {V : Type*} {V' : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup V'] [Module ℂ V']
    {G : Type} [Group G] {ρ : Representation ℂ G V} {Q : V' →ₗ[ℂ] V} {R R' : Module.End ℂ V} (hR : R = R') {η : ℝ}
    (h : IsSpread (fun x : G => R.rangeRestrict ∘ₗ ρ x ∘ₗ Q) η) :
    IsSpread (fun x : G => R'.rangeRestrict ∘ₗ ρ x ∘ₗ Q) η := by
  subst hR; exact h



theorem bp2_poincare : D.poincare = bp2Q D ∘ₗ (D.columnCoords : SubmoduleElem D.Column →ₗ[ℂ]
    EuclideanSpace ℂ (D.filling.Classes × D.filling.BesselCoord)) := rfl

theorem bp2ρ_apply (s : D.filling.GRes) : bp2ρ D s = D.principalRep (D.spaceY 0) (bp2Unfold D s) := rfl

/-- Passage de l'espace euclidien aux colonnes pour un sous-espace `F` des lignes. -/
theorem bp2_finrank_columns (s : D.filling.GRes)
    (F : Submodule ℂ (LinearMap.range ((D.principalRep (D.spaceY 0)).asAlgebraHom D.e₀))) :
    finrank ℂ (comap (((D.principalRep (D.spaceY 0)).asAlgebraHom D.e₀).rangeRestrict ∘ₗ
        D.principalRep (D.spaceY 0) (bp2Unfold D s) ∘ₗ D.poincare) F) =
      finrank ℂ (comap (((D.principalRep (D.spaceY 0)).asAlgebraHom D.e₀).rangeRestrict ∘ₗ
        bp2ρ D s ∘ₗ bp2Q D) F) := by
  have h : (((D.principalRep (D.spaceY 0)).asAlgebraHom D.e₀).rangeRestrict ∘ₗ
        D.principalRep (D.spaceY 0) (bp2Unfold D s) ∘ₗ D.poincare) =
      (((D.principalRep (D.spaceY 0)).asAlgebraHom D.e₀).rangeRestrict ∘ₗ bp2ρ D s ∘ₗ bp2Q D) ∘ₗ
        (D.columnCoords : SubmoduleElem D.Column →ₗ[ℂ]
          EuclideanSpace ℂ (D.filling.Classes × D.filling.BesselCoord)) := by
    rw [bp2_poincare, bp2ρ_apply]; rfl
  rw [h]
  exact bp2_finrank_comap_equiv D.columnCoords _ F

/-- **BP2a.** Énoncé de `Data.ramifiedColumns_fill_rows` (domaine de la composition écrit). -/
theorem own_ramifiedColumns_fill_rows (c : ℂˣ) :
    IsSpread (V := D.Column) (fun s => D.goodProjTranslate s ∘ₗ
      (LinearMap.comp (M₁ := D.Column) D.poincare
        (c.1 • D.ramifyingOp Finset.univ : Module.End ℂ D.Column))) (D.b ^ 2)⁻¹ := by
  have hfit := Fits.exists_translate_finrank_comap_le (ρ := bp2ρ D) (bp2_hρ D) (Q := bp2Q D)
    (bp2_hQ D) (bp2_hg D) (bp2_hb D) (bp2_hc D) (bp2_hD D)
  have hsp := bp2_transport (bp2_idempotent D) hfit
  intro F
  obtain ⟨s, hs⟩ := hsp F
  refine ⟨bp2Unfold D s, ?_⟩
  have hdim : finrank ℂ (SubmoduleElem D.Column) =
      finrank ℂ (EuclideanSpace ℂ (D.filling.Classes × D.filling.BesselCoord)) :=
    D.columnCoords.finrank_eq
  have hs' : (finrank ℂ (comap (((D.principalRep (D.spaceY 0)).asAlgebraHom D.e₀).rangeRestrict ∘ₗ
        D.principalRep (D.spaceY 0) (bp2Unfold D s) ∘ₗ D.poincare) F) : ℝ) ≤
      (((1 : ℝ) + (finrank ℂ F : ℝ) / (finrank ℂ (LinearMap.range ((D.principalRep (D.spaceY 0)).asAlgebraHom D.e₀)) : ℝ)) / 2 +
        19 / 2 * (D.filling.b ^ 4)⁻¹) * (finrank ℂ (SubmoduleElem D.Column) : ℝ) := by
    rw [bp2_finrank_columns D s F, hdim]
    exact hs
  exact bp2_comparison D c F (bp2Unfold D s) _ hs'


/-- **BP2b.** Énoncé de `Data.finrank_rows_ne_zero`, au-dessus de notre lemme de remplissage. -/
theorem own_finrank_rows_ne_zero_BP2 : finrank ℂ D.rows ≠ 0 := by
  intro e
  -- les lignes sont de dimension 0
  have hR0 : finrank ℂ (LinearMap.range ((D.principalRep (D.spaceY 0)).asAlgebraHom D.e₀)) = 0 := e
  -- le lemme de remplissage pour c = 1 et F = ⊤
  obtain ⟨s, hs⟩ := own_ramifiedColumns_fill_rows D 1 ⊤
  -- (a) l'image réciproque de ⊤ est tout l'espace des colonnes
  have ha : (finrank ℂ (comap (D.goodProjTranslate s ∘ₗ (LinearMap.comp (M₁ := D.Column) D.poincare
      ((1 : ℂˣ).1 • D.ramifyingOp Finset.univ : Module.End ℂ D.Column))) ⊤) : ℝ) =
      finrank ℂ D.Column := by
    rw [Submodule.comap_top, finrank_top]
  -- (b) la part φ est nulle : division par la dimension nulle des lignes
  have hφ : (finrank ℂ (⊤ : Submodule ℂ (LinearMap.range ((D.principalRep (D.spaceY 0)).asAlgebraHom D.e₀))) : ℝ) /
      (finrank ℂ (LinearMap.range ((D.principalRep (D.spaceY 0)).asAlgebraHom D.e₀)) : ℝ) = 0 := by
    rw [hR0, Nat.cast_zero, div_zero]
  -- (c) les colonnes sont de dimension strictement positive
  have hpos : (0 : ℝ) < finrank ℂ D.Column := by
    have := (finrank_pos_iff (R := ℂ)).2 D.columnCoords.nontrivial
    exact_mod_cast this
  -- (d) η = b⁻² < 1/2
  have hb1 : (1000 : ℝ) ≤ D.b := D.filling.thousand_le_b
  have hb2 : (2 : ℝ) < D.b ^ 2 := by nlinarith
  have hbp : (0 : ℝ) < D.b ^ 2 := by linarith
  have hη : (D.b ^ 2)⁻¹ < 1 / 2 := by
    have : (D.b ^ 2)⁻¹ < (2 : ℝ)⁻¹ := inv_strictAnti₀ (by norm_num) hb2
    simpa using this
  -- (e) conclusion : dim ≤ (1/2 + η) dim < dim
  rw [ha] at hs
  rw [hφ] at hs
  have hlt : ((1 + 0) / 2 + (D.b ^ 2)⁻¹) * (finrank ℂ D.Column : ℝ) < finrank ℂ D.Column := by
    nlinarith [mul_pos (sub_pos.2 hη) hpos]
  linarith

end S
end RHClosure

section Controles
open Data Filling Module Submodule
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
example : (type_of% @RHClosure.own_ramifiedColumns_fill_rows) = (type_of% @Data.ramifiedColumns_fill_rows) := rfl
example : (type_of% @RHClosure.own_finrank_rows_ne_zero_BP2) = (type_of% @Data.finrank_rows_ne_zero) := rfl
example : (type_of% @RHClosure.bp2_card_rowIndex) = (type_of% @Data.card_rowIndex) := rfl
end Controles

assert_avoids RHClosure.own_ramifiedColumns_fill_rows : Data.ramifiedColumns_fill_rows Data.finrank_rows_ne_zero star_inequality
assert_avoids RHClosure.own_ramifiedColumns_fill_rows : Data.hasLogLower_of_le
assert_avoids RHClosure.own_finrank_rows_ne_zero_BP2 : Data.ramifiedColumns_fill_rows Data.finrank_rows_ne_zero star_inequality
assert_avoids RHClosure.own_finrank_rows_ne_zero_BP2 : Data.hasLogLower_of_le
assert_avoids RHClosure.bp2_card_rowIndex : Data.card_rowIndex
assert_avoids RHClosure.bp2_idempotent : asAlgebraHom_eq_sum coeff_piTensorElem_apply_apply

audit_external RHClosure.own_ramifiedColumns_fill_rows
audit_external RHClosure.own_finrank_rows_ne_zero_BP2
audit_external RHClosure.bp2_card_rowIndex

#print axioms RHClosure.own_ramifiedColumns_fill_rows
#print axioms RHClosure.own_finrank_rows_ne_zero_BP2
#print axioms RHClosure.bp2_card_rowIndex
