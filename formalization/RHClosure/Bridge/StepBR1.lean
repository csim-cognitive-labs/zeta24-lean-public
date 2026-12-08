import Bridge.StepBQ1
import Bridge.StepAX
import Bridge.StepBQ2
import Bridge.StepBQ3
import Bridge.StepBQ4
import Bridge.StepBQ5
import Bridge.StepBQ6
import Bridge.StepBQ8

/-!
# E517 (BR1) : rebranchement de l'assemblage BQ1 sur nos versions propres

Aucune mathématique nouvelle : rejeu des preuves de `StepBP1` (`own_enough_forms`), `StepAX` (`own_remainder_eq`),
`StepBP4` (`own_heightLe_volume_ratio_sq`) avec nos lemmes propres (`StepBP2`, `StepBJ1`, `StepBQ6`, `StepBQ2`) à la
place des originaux externes ; l'assemblage de `StepBQ1` est repris sous des noms `br1_…`.
Aucun module existant n'est modifié.
-/

set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3

section BR1fill
open Data Filling Module Submodule
namespace RHClosure
variable {P} (D : Data P)

theorem br1_hb (i : Fin 2) :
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
  have h := own_bad_share_le (n := D.shape.BesselIndex) (ι := D.filling.chosenPlaces i)
    (k := fun w => ResField w.1) (M := P.Mω D.s) (q := D.g i) _ (9 * D.logB)
    (card_resField_eq_levelPrime D.filling i) rfl (card_chosenPlaces D.filling i)
    h1r hrq hε1 le_rfl hL
  have hfin : (numInfPlaces D.E : ℝ) * ((1 + (P.Mω D.s : ℝ) + 2 * (Fintype.card D.shape.BesselIndex : ℝ)) /
      (D.g i : ℝ)) + Real.exp (-(9 * D.logB)) ≤ (D.b ^ 8)⁻¹ / 2 := by
    rw [hr]; exact hfin'
  exact le_trans h hfin

/-! ### L'arithmétique finale : coefficients -/


theorem br1_comparison (c : ℂˣ)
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
    (own_ramifyingOp_finrank_comap_and_short D Finset.univ p).1
  have hcardpi : ((Finset.univ : Finset D.piPlaces).card : ℝ) = (D.f : ℝ) := by
    rw [Finset.card_univ, Fintype.card_coe, own_card_piPlaces D]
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


/-- **BR1-F.** Rejeu de StepBP2 (`own_ramifiedColumns_fill_rows`, `own_finrank_rows_ne_zero_BP2`) avec les lemmes propres de StepBQ4 et StepBQ8. -/
theorem br1_ramifiedColumns_fill_rows (c : ℂˣ) :
    IsSpread (V := D.Column) (fun s => D.goodProjTranslate s ∘ₗ
      (LinearMap.comp (M₁ := D.Column) D.poincare
        (c.1 • D.ramifyingOp Finset.univ : Module.End ℂ D.Column))) (D.b ^ 2)⁻¹ := by
  have hfit := own_Fits_exists_translate_finrank_comap_le (ρ := bp2ρ D) (bp2_hρ D) (Q := bp2Q D)
    (bp2_hQ D) (bp2_hg D) (br1_hb D) (bp2_hc D) (bp2_hD D)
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
  exact br1_comparison D c F (bp2Unfold D s) _ hs'



theorem br1_finrank_rows_ne_zero_fill : finrank ℂ D.rows ≠ 0 := by
  intro e
  -- les lignes sont de dimension 0
  have hR0 : finrank ℂ (LinearMap.range ((D.principalRep (D.spaceY 0)).asAlgebraHom D.e₀)) = 0 := e
  -- le lemme de remplissage pour c = 1 et F = ⊤
  obtain ⟨s, hs⟩ := br1_ramifiedColumns_fill_rows D 1 ⊤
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


end RHClosure
end BR1fill

section BR1pre
open Finset LinearMap Real Submodule Module Data Parameters LevelPlaces.LevelForm Stirling
namespace RHClosure

/-- **BR1-0.** Rejeu de `own_short_forms` (StepBP3, Théorème A) avec `own_seesaw` et les lemmes de StepBQ8. -/
theorem br1_short_forms {P : Parameters} (D : Data P) : ∃ q > (0 : ℚ), ∃ B, B = (q : ℂ) • D.projectedPoincare ∧ (∃ S ⊆
  D.integralRamified, span ℂ S = ⊤ ∧ ∀ φ ∈ S, ∀ s σ, (D.Θ 1 (B s φ)).normSqAt σ ≤ exp (D.mainHeight
  - D.m * D.remainder + D.logB * D.budget)) ∧ ∀ (t : Finset D.G) n (y : Fin n → _), (∀ i, y i ∈
  Set.image2 (B ·) t D.integralRamified) → D.IndexLe y (#t * finrank ℂ D.Column * D.budget) := by
  have hTprime : ∀ l ∈ D.nonsplitPrimes ∪ {D.N}, l.Prime := by
    intro l hl
    rcases Finset.mem_union.1 hl with h | h
    · exact (Finset.mem_filter.1 h).2.1
    · rw [Finset.mem_singleton.1 h]; exact own_N_prime D
  have hgz : ∀ l ∉ D.nonsplitPrimes ∪ {D.N},
      ⌊D.allowedLoss l - ite (l ∈ D.nonsplitPrimes) (D.gain l) 0⌋ = 0 := by
    intro l hl
    have h1 : l ∉ D.nonsplitPrimes := fun h => hl (Finset.mem_union_left _ h)
    have h2 : l ≠ D.N := fun h => hl (Finset.mem_union_right _ (Finset.mem_singleton.2 h))
    have : D.allowedLoss l - ite (l ∈ D.nonsplitPrimes) (D.gain l) 0 = 0 := by
      rw [Data.allowedLoss, ite_eq_right_iff.2 (fun h => absurd h h1), ite_eq_right_iff.2 (fun h => absurd h h2), ite_eq_right_iff.2 (fun h => absurd h h1)]; ring
    rw [this]; exact Int.floor_zero
  obtain ⟨q, q0, e, v⟩ := own_exists_rat_log_eq_and_padic_norm_eq (D.nonsplitPrimes ∪ {D.N})
    (fun l => ⌊D.allowedLoss l - ite (l ∈ D.nonsplitPrimes) (D.gain l) 0⌋) hTprime hgz
  choose Ψ G S using (own_seesaw D).choose_spec
  have hq0 : (0 : ℝ) < q := by exact_mod_cast q0
  have hlog0 : ∀ l : ℕ, 0 ≤ Real.log (l : ℝ) := fun l => Real.log_natCast_nonneg l
  -- the exponent of q is paid by the allowed losses
  have hsumq : 2 * Real.log q + 2 * ∑ p ∈ D.nonsplitPrimes, D.gain p * Real.log p ≤ 2 * D.budget := by
    have h1 : ∑ l ∈ D.nonsplitPrimes ∪ {D.N},
        ((⌊D.allowedLoss l - ite (l ∈ D.nonsplitPrimes) (D.gain l) 0⌋ : ℤ) : ℝ) * Real.log l
        ≤ ∑ l ∈ D.nonsplitPrimes ∪ {D.N},
        (D.allowedLoss l - ite (l ∈ D.nonsplitPrimes) (D.gain l) 0) * Real.log l :=
      Finset.sum_le_sum fun l _ => mul_le_mul_of_nonneg_right (Int.floor_le _) (hlog0 l)
    have h2 : ∑ l ∈ D.nonsplitPrimes ∪ {D.N},
        (D.allowedLoss l - ite (l ∈ D.nonsplitPrimes) (D.gain l) 0) * Real.log l
        = ∑ l ∈ D.nonsplitPrimes ∪ {D.N}, D.allowedLoss l * Real.log l
          - ∑ p ∈ D.nonsplitPrimes, D.gain p * Real.log p := by
      have h3 : ∑ l ∈ D.nonsplitPrimes ∪ {D.N}, ite (l ∈ D.nonsplitPrimes) (D.gain l) 0 * Real.log l
          = ∑ p ∈ D.nonsplitPrimes, D.gain p * Real.log p := by
        have h4 : ∀ l, ite (l ∈ D.nonsplitPrimes) (D.gain l) 0 * Real.log l
            = ite (l ∈ D.nonsplitPrimes) (D.gain l * Real.log l) 0 := by
          intro l; split_ifs <;> simp
        simp only [h4]
        rw [← Finset.sum_filter]
        congr 1
        ext l; simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_singleton]
        constructor
        · exact fun h => h.2
        · exact fun h => ⟨Or.inl h, h⟩
      simp only [sub_mul, Finset.sum_sub_distrib, h3]
    have h5 := own_sum_allowedLoss_mul_log_le D (D.nonsplitPrimes ∪ {D.N})
    rw [e]
    linarith
  have hscale : D.x ^ 99 + 5 * D.budget ≤ D.logB * D.budget := by
    exact own_le_of_hasLogBound D
  have hh0 := own_heightPerRow_le D
  refine ⟨q, q0, _, rfl, ⟨{φ | IsShort (Real.exp D.budget) φ.1.1}, ?_, own_span_short_ramifiedColumns D, ?_⟩, ?_⟩
  · intro φ k l _ _
    exact ⟨φ.1.2, k.1 l⟩
  · intro φ k s σ
    have hφ' : ((q : ℂ) • D.projectedPoincare) s φ = D.projectedPoincare s ((q : ℂ) • φ) :=
      (map_smul (D.projectedPoincare s) (q : ℂ) φ).symm
    -- shortness of the scaled column
    have hshort : ∀ g, weylNormSq (σ ∘ (((q : ℂ) • φ).1.1).1 g)
        ≤ Real.exp (2 * Real.log q + D.budget) := by
      intro g
      have h1 : weylNormSq (σ ∘ φ.1.1.1 g) ≤ Real.exp D.budget := k.2 σ g
      have h2 : weylNormSq (σ ∘ (((q : ℂ) • φ).1.1).1 g)
          = (q : ℝ) ^ 2 * weylNormSq (σ ∘ φ.1.1.1 g) := by
        have : (((q : ℂ) • φ).1.1).1 g = (q : ℂ) • φ.1.1.1 g := rfl
        rw [this, own_weylNormSq_comp_smul]
        simp
      rw [h2, two_mul, Real.exp_add, Real.exp_add, Real.exp_log hq0, ← sq]
      exact mul_le_mul_of_nonneg_left h1 (sq_nonneg _)
    have hBm := fun g => D.weylNormSq_Bmu_le (G 1) (σ := σ) (φ := (q : ℂ) • φ)
      (B := 2 * Real.log q + D.budget) hshort g
    have hι : ∀ g, weylNormSq (σ ∘ (D.ι .one (D.poincare (D.scaledInclusion ((q : ℂ) • φ)))).1 g)
        ≤ Real.exp (2 * Real.log q + D.budget + D.heightPerRow
          + 2 * ∑ p ∈ D.nonsplitPrimes, D.gain p * Real.log p + D.budget) := by
      intro g
      have := S 1 ((q : ℂ) • φ)
      rw [show D.scaledInclusion ((q : ℂ) • φ) = ((own_seesaw D).choose.1 • D.ramifiedColumns.subtype) ((q : ℂ) • φ) from rfl]
      rw [this]
      exact hBm g
    have key := own_normSqAt_goodProjTranslate_le (σ := σ) (s := s) hι
    rw [hφ']
    refine key.trans (Real.exp_le_exp.2 ?_)
    linarith
  · intro t n y hy
    refine ⟨fun l => #t * finrank ℂ D.Column * (D.allowedLoss l * Real.log l), ?_, ?_⟩
    · intro U
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (own_sum_allowedLoss_mul_log_le D U) (by positivity)
    · intro l _ ι ϑ c
      obtain ⟨l', hl', S0, hIdx, hdiv⟩ := own_exists_indexDvd_Bmu_divisible (p := l)
        (β := ⌈ite (l ∈ D.nonsplitPrimes) (D.gain l) 0 - D.allowedLoss l⌉) (Int.ceil_lt_add_one _)
      have hint : ∀ (s : D.G) (φ : D.ramifiedColumns), (φ : D.Column) ∈ S0 →
          D.Θ ϑ (((q : ℂ) • D.projectedPoincare s) φ) ∈ integralForms ι := by
        intro s φ hS
        have hb := hdiv ϑ (Ψ ϑ) (G ϑ) c _ hS φ.2
        have hA : (q : ℂ) • D.iotaAtLevel ϑ (D.poincare (D.scaledInclusion φ)) ∈ integralForms ι := by
          intro g
          erw [weylGauge_smul, congr($(S ϑ φ).1 g)]
          have hbg := hb.2 g
          erw [weylGauge_smul] at hbg
          have hfl : ⌊D.allowedLoss l - ite (l ∈ D.nonsplitPrimes) (D.gain l) 0⌋
              = -⌈ite (l ∈ D.nonsplitPrimes) (D.gain l) 0 - D.allowedLoss l⌉ := by
            rw [← Int.floor_neg, neg_sub]
          have h1 : ‖ιₚ (((q : ℚ)) : ℂ)‖ = ‖(l : ℂ_[l])‖ ^ (-⌈ite (l ∈ D.nonsplitPrimes) (D.gain l) 0
              - D.allowedLoss l⌉) := by
            rw [map_ratCast, v l, hfl]
          have h2 : ‖ιₚ ((l : ℂ) ^ (-⌈ite (l ∈ D.nonsplitPrimes) (D.gain l) 0 - D.allowedLoss l⌉))‖
              = ‖(l : ℂ_[l])‖ ^ (-⌈ite (l ∈ D.nonsplitPrimes) (D.gain l) 0
              - D.allowedLoss l⌉) := by
            rw [map_zpow₀, map_natCast, norm_zpow]
          rw [h1]
          rw [h2, mul_one] at hbg
          exact hbg
        have hB := own_goodProjTranslate_mem_integralForms ι hA s
        have heq : D.Θ ϑ (((q : ℂ) • D.projectedPoincare s) φ) = (q : ℂ) •
            D.iotaAtLevel ϑ (D.goodProjTranslate s (D.poincare (D.scaledInclusion φ))).1 := by
          rw [LinearMap.smul_apply, map_smul (D.Θ ϑ)]
          rfl
        rw [heq]
        exact hB
      have hs : ∀ s : D.G, IndexDvd (D.integralColumns.comap
          (D.ramifiedColumns.subtype.restrictScalars embValRing))
          (((integralForms ι).comap ((D.Θ ϑ).restrictScalars embValRing)).comap
            (((q : ℂ) • D.projectedPoincare s).restrictScalars embValRing)) ((l : embValRing) ^ l') :=
        fun s => hIdx.comap (D.ramifiedColumns.subtype.restrictScalars embValRing) le_rfl
          (fun φ _ h => hint s φ h)
      have hsup := own_IndexDvd_sup (N' := (integralForms ι).comap ((D.Θ ϑ).restrictScalars embValRing))
        (f := fun s => ((q : ℂ) • D.projectedPoincare s).restrictScalars embValRing) hs t
      have hyspan : ∀ k, y k ∈ span embValRing
          (Set.image2 (fun s => ⇑(((q : ℂ) • D.projectedPoincare s).restrictScalars embValRing)) (t : Set D.G)
            ↑(D.integralColumns.comap (D.ramifiedColumns.subtype.restrictScalars embValRing)) ∪
           ↑((integralForms ι).comap ((D.Θ ϑ).restrictScalars embValRing))) := by
        intro k
        refine subset_span (Or.inl ?_)
        obtain ⟨s, hs', φ, hφ, hyk⟩ := hy k
        exact ⟨s, hs', φ, hφ l, hyk⟩
      obtain ⟨u, hdet, hu⟩ := hsup n y hyspan
      refine ⟨u, ?_, hu⟩
      have hd := (Valuation.valuationSubring.integers _).le_of_dvd hdet
      have hlp : l.Prime := Fact.out
      have hl0 : (0 : ℝ) < l := Nat.cast_pos.2 hlp.pos
      have hnl : ‖(l : ℂ_[l])‖ = (l : ℝ)⁻¹ := own_norm_natCast_self l
      have hd' : ((l : ℝ)⁻¹) ^ (l' * #t) ≤ ‖ιₚ (u.det : ℂ)‖ := by
        have h1 : ‖ιₚ ((((l : embValRing) ^ l') ^ #t : embValRing) : ℂ)‖₊ ≤ ‖ιₚ (u.det : ℂ)‖₊ := hd
        have h2 : ‖ιₚ ((((l : embValRing) ^ l') ^ #t : embValRing) : ℂ)‖ = ((l : ℝ)⁻¹) ^ (l' * #t) := by
          have : ((((l : embValRing) ^ l') ^ #t : embValRing) : ℂ) = ((l : ℂ) ^ l') ^ #t := by
            push_cast; rfl
          rw [this, map_pow, map_pow, map_natCast, norm_pow, norm_pow, hnl, ← pow_mul]
        rw [← h2]
        exact_mod_cast h1
      have hpow : ((l : ℝ)⁻¹) ^ (l' * #t) = Real.exp (-((l' * #t : ℕ) * Real.log l)) := by
        rw [Real.exp_neg, Real.exp_nat_mul, Real.exp_log hl0, inv_pow]
      refine le_trans ?_ hd'
      rw [hpow]
      refine Real.exp_le_exp.2 ?_
      have hlog : 0 ≤ Real.log (l : ℝ) := hlog0 l
      have h3 : (l' : ℝ) * (#t : ℝ) * Real.log l ≤ (#t : ℝ) * (finrank ℂ D.Column : ℝ) * (D.allowedLoss l * Real.log l) := by
        have : (l' : ℝ) * (#t : ℝ) * Real.log l = (#t : ℝ) * ((l' : ℝ) * Real.log l) := by ring
        rw [this]
        have h4 : (l' : ℝ) * Real.log l ≤ (finrank ℂ D.Column : ℝ) * (D.allowedLoss l * Real.log l) := by
          have := mul_le_mul_of_nonneg_right hl' hlog
          nlinarith [this]
        exact (by simpa [mul_assoc] using mul_le_mul_of_nonneg_left h4 (Nat.cast_nonneg (#t)))
      push_cast
      show -(((l' : ℝ) * (#t : ℝ)) * Real.log l) ≥ -((#t : ℝ) * (finrank ℂ D.Column : ℝ) * (D.allowedLoss l * Real.log l)) 
      linarith

/-- **BR1-1.** Rejeu de `own_enough_forms` (StepBP1) avec `br1_ramifiedColumns_fill_rows`, `br1_finrank_rows_ne_zero_fill`. -/
theorem br1_enough_forms {P} (D : Data P) : 0 < finrank ℂ D.Column ∧ 0 < D.rowDim ∧
  ∃ t, #t * finrank ℂ D.Column ≤ 5 * D.rowDim * log (1 + D.b ^ 2) ∧ (1 - 4 / D.b ^ 2) * D.rowDim ≤
  finrank ℂ ↥(⨆ s ∈ t, (D.projectedPoincare s).range) := by
  have hnt : Nontrivial D.Column := D.columnCoords.nontrivial
  have hcol : 0 < finrank ℂ D.Column := (Module.finrank_pos_iff (R := ℂ)).2 hnt
  have hrow : 0 < D.rowDim := Nat.pos_of_ne_zero (br1_finrank_rows_ne_zero_fill D)
  refine ⟨hcol, hrow, ?_⟩
  have hb2 : (2 : ℝ) < D.b ^ 2 := D.lt_of_hasLogBound
  have hb : (0 : ℝ) < D.b ^ 2 := by linarith
  obtain ⟨t, h1, h2⟩ := own_exists_few_translates (W := D.rows) (inv_pos.2 hb)
    (br1_ramifiedColumns_fill_rows D (own_seesaw D).choose)
  -- range of each translate lies in range of the projected Poincare map
  have hrange : ∀ s : D.G, ((D.goodProjTranslate s ∘ₗ D.poincare ∘ₗ
      (((own_seesaw D).choose : ℂˣ).1 • D.ramifyingOp .univ)).range) ≤ (D.projectedPoincare s).range := by
    intro s y hy
    obtain ⟨x, rfl⟩ := hy
    exact ⟨⟨D.ramifyingOp .univ x, LinearMap.mem_range_self _ x⟩, rfl⟩
  have hmono : finrank ℂ ↥(⨆ s ∈ t, (D.goodProjTranslate s ∘ₗ D.poincare ∘ₗ
      (((own_seesaw D).choose : ℂˣ).1 • D.ramifyingOp .univ)).range) ≤
      finrank ℂ ↥(⨆ s ∈ t, (D.projectedPoincare s).range) := by
    set T2 : Submodule ℂ D.rows := ⨆ s ∈ t, (D.projectedPoincare s).range with hT2
    have hle : (⨆ s ∈ t, (D.goodProjTranslate s ∘ₗ D.poincare ∘ₗ
      (((own_seesaw D).choose : ℂˣ).1 • D.ramifyingOp .univ)).range : Submodule ℂ D.rows) ≤ T2 :=
      iSup₂_mono fun s _ => hrange s
    have hfin : Module.Finite ℂ ↥T2 := inferInstance
    exact @Submodule.finrank_mono ℂ D.rows _ _ _ _ _ _ hfin hle
  refine ⟨t, ?_, ?_⟩
  · rw [inv_inv] at h1; exact h1
  · have e : (4 : ℝ) / D.b ^ 2 = 4 * (D.b ^ 2)⁻¹ := div_eq_mul_inv _ _
    rw [e]
    exact h2.trans (by exact_mod_cast hmono)


/-- **BR1-2.** Rejeu de `own_remainder_eq` (StepAX) avec `own_le_of_hasLogBound`. -/
theorem br1_remainder_eq {P : Parameters} (D : Data P) :
    D.remainder = D.a * (#D.thick *
      (primeError P.d P.N₀ D.x - primeError P.d P.N₀ D.x₁) + #D.tops * primeError P.d 1 D.x₁) := by
  have A (ν : ℕ) b : #{τ ∈ D.tops | D.placeOfInt (-ν) * τ ∈ D.thick} * (lambdaClass P.d 1 ν * b) =
      #D.thick * (lambdaClass P.d P.N₀ ν * b) := by
    rw [card_filter, tops, sum_filter, ← (Equiv.divRight (D.placeOfInt (-ν))).sum_comp]
    simp +contextual [← sum_filter, lambdaClass, filter_inter, Unique.eq_default,
      placeClass_of_thick, @eq_comm _ˣ (-1), apply_ite card, div_eq_one, Set.indicator]
  have asks : ∑ τ ∈ D.tops, D.primeSum D.a τ = D.a * (#D.thick * (primeError P.d P.N₀ D.x -
    primeError P.d P.N₀ D.x₁) + #D.tops * primeError P.d 1 D.x₁ + (#D.thick *
    ((D.logX - D.logX₁) / P.N₀.totient) + #D.tops * (D.logX₁ - 1 - chowlaSelbergConst P.d))) := by
    first
    | (simp [A, @sum_ite D.Φ, filter_not, cast_card_sdiff, sub_mul, own_re_logDerivMean_one P.d,
        ← mul_sum, primeSum, nominalWeight, D.tops.sum_comm,
        own_primeError_eq_sum P.d 1 D.a D.logX₁.exp_pos (own_le_of_hasLogBound D),
        own_primeError_eq_sum P.d 1 D.a D.logX.exp_pos (own_le_of_hasLogBound D),
        own_primeError_eq_sum P.d P.N₀ D.a D.logX₁.exp_pos (own_le_of_hasLogBound D),
        own_primeError_eq_sum P.d P.N₀ D.a D.logX.exp_pos (own_le_of_hasLogBound D),
        div_ite, sub_ite, apply_ite posPart, ← sum_div]
       field [(own_hasLogBound_pos D).ne'])
    | (have e1 := own_primeError_eq_sum P.d 1 D.a D.logX₁.exp_pos (own_le_of_hasLogBound D)
       have e2 := own_primeError_eq_sum P.d 1 D.a D.logX.exp_pos (own_le_of_hasLogBound D)
       have e3 := own_primeError_eq_sum P.d P.N₀ D.a D.logX₁.exp_pos (own_le_of_hasLogBound D)
       have e4 := own_primeError_eq_sum P.d P.N₀ D.a D.logX.exp_pos (own_le_of_hasLogBound D)
       have e5 := own_re_logDerivMean_one P.d
       simp [A, @sum_ite D.Φ, filter_not, cast_card_sdiff, sub_mul, e5, ← mul_sum, primeSum,
         nominalWeight, D.tops.sum_comm, e1, e2, e3, e4, div_ite, sub_ite, apply_ite posPart,
         ← sum_div]
       field [(own_hasLogBound_pos D).ne'])
  have main : #D.tops * D.mainAsk = D.a * (#D.thick * ((D.logX - D.logX₁) / P.N₀.totient) +
      #D.tops * (D.logX₁ - 1 - chowlaSelbergConst P.d)) := by
    simp [mainAsk, nominalWeight, apply_ite, log_div, (own_hasLogBound_pos D).ne', sum_ite, filter_not,
      cast_card_sdiff, card_infinitePlace_E, show #D.tops = _ by apply card_placeClass_eq]
    field [(own_hasLogBound_pos D).ne']
  simp [*, remainder]
  ring


/-- **BR1-3.** Rejeu de `own_heightLe_volume_ratio_sq` (StepBP4) avec nos lemmes BQ6 et BQ2. -/
theorem br1_heightLe_volume_ratio_sq {P} {D : Data P} {θ} (o : D.IsFitFamily θ) :
    HeightLe (2 * D.rowDim * (2 * (D.logB * D.budget) - D.mainHeight))
      fun ι ↦ D.𝔷 (1 : D.MFoldTwist) ^ 2 / D.𝔷 (θ ι) ^ 2 := by
  obtain ⟨c, const, vol⟩ := own_volume_iota_eq_prod_liftVolume_BQ6 D
  have hm : (0 : ℝ) < D.m := by exact_mod_cast Nat.pos_of_neZero D.m
  have hk : (0 : ℝ) < D.k := by exact_mod_cast D.k_pos
  set C : ℝ := D.rowDim * (D.k * (D.logB * D.B₀ - D.dirCost)) with hC
  have hsum : ∑ _j ∈ Icc 1 D.m, C = D.rowDim * (D.logB * D.budget - D.mainHeight) := by
    rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, hC]
    simp only [Data.mainHeight, Data.B₀]
    field_simp
  have hl : ∀ j ∈ Icc 1 D.m, HeightLe C
      (fun ι : PrimePadicIso ↦ D.liftVolume 1 j / D.liftVolume (θ ι) j) :=
    fun j h => own_heightLe_liftVolume_ratio o ⟨j, mem_Icc.1 h⟩
  have hprod := own_HeightLe_prod (s := Icc 1 D.m) (c := fun _ => C)
    (y := fun j ι => D.liftVolume 1 j / D.liftVolume (θ ι) j) hl
  have lifts : HeightLe (D.rowDim * (D.logB * D.budget - D.mainHeight))
      (∏ j ∈ Icc 1 D.m, fun ι ↦ D.liftVolume 1 j / D.liftVolume (θ ι) j) :=
    own_HeightLe_mono hprod hsum.le fun _ => le_rfl
  have hcap : (D.m * D.m : ℕ) * (2 * D.t * D.x ^ 999 : ℝ) ≤ 2 * (D.logB * D.budget) := by
    exact own_le_of_hasLogBound D
  have consts : HeightLe (2 * (D.logB * D.budget)) fun ι ↦ (‖c (θ ι) / c 1‖ ^ 2 :)⁻¹ :=
    own_HeightLe_mono (const θ o) hcap fun _ => le_rfl
  have key : ∀ ι : PrimePadicIso, D.𝔷 (1 : D.MFoldTwist) ^ 2 / D.𝔷 (θ ι) ^ 2 =
      (((∏ j ∈ Icc 1 D.m, fun ι ↦ D.liftVolume 1 j / D.liftVolume (θ ι) j) ^ 2) *
        ((fun ι ↦ ((‖c (θ ι) / c 1‖ ^ 2 :)⁻¹ : ℂ)) ^ D.rowDim)) ι := by
    intro ι
    obtain ⟨n1, e1⟩ := vol 1
    obtain ⟨n2, e2⟩ := vol (θ ι)
    simp only [Pi.mul_apply, Pi.pow_apply, Finset.prod_apply]
    rw [e1] at n1
    rw [e2] at n2
    rw [e1, e2]
    have hP2 : ∏ j ∈ Icc 1 D.m, D.liftVolume (θ ι) j ≠ 0 := right_ne_zero_of_mul n2
    have hP1 : ∏ j ∈ Icc 1 D.m, D.liftVolume 1 j ≠ 0 := right_ne_zero_of_mul n1
    have hc2 : ((‖c (θ ι)‖ : ℝ) : ℂ) ≠ 0 := left_ne_zero_of_mul n2 |> fun h h0 => h (by rw [h0, zero_pow (by have := (br1_finrank_rows_ne_zero_fill D); omega)])
    have hc1 : ((‖c 1‖ : ℝ) : ℂ) ≠ 0 := left_ne_zero_of_mul n1 |> fun h h0 => h (by rw [h0, zero_pow (by have := (br1_finrank_rows_ne_zero_fill D); omega)])
    rw [Finset.prod_div_distrib]
    simp only [norm_div, Complex.ofReal_div, Complex.ofReal_pow]
    field_simp
    rw [div_pow, ← pow_mul, ← pow_mul, ← pow_mul]
    field_simp
    ring
  refine own_HeightLe_mono (own_HeightLe_mul (own_HeightLe_pow lifts 2) (own_HeightLe_pow consts D.rowDim))
    (le_of_eq ?_) fun ι => le_of_eq (by rw [key ι])
  push_cast; ring

end RHClosure
end BR1pre

section BR1rows
open scoped Matrix ComplexOrder MatrixOrder
namespace RHClosure
section LongForms

open Finset LinearMap Real Submodule Module LevelPlaces.LevelForm
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3

variable {P} {D : Data P} {n} {y : Fin n → _} {δ V} (i : LinearIndependent ℂ y) (hn :
  (1 - 4 / D.b ^ 2) * D.rowDim ≤ n) (I : D.IndexLe y δ) (hV : ∀ σ, covolumeSq (D.Θ 1 ∘ y) σ ≤ exp V)

include i hn I hV

/-- Énoncé de `Data.heightLe_volume_rows` (`New/Endgame/LongForms.lean`). -/
theorem br1_heightLe_volume_rows {θ} (o : D.IsFitFamily θ) :
    HeightLe (V + 2 * δ + D.rowDim * D.b) fun ι ↦ D.𝔷 (θ ι) / D.𝔷 (1 : D.MFoldTwist) := by
  obtain ⟨⟨e, he, I⟩, γ, hγ, s⟩ := I, own_crude_rows D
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
    have h1 := own_norm_inner_le_one x y (⟨j⟩ : PadicPlace ι.1) (A := 1) ?hA hx hy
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
        have := own_card_Y_le D (le_refl D.m)
        omega
      rw [own_classAut_eq_bot_of_le_chosenLevel D hK hcard g]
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
end BR1rows

/-! ## Rejeu de StepBQ7 (lemmes d'entrée) : copiés ici car `StepBQ7` importe `StepBK2` (clash avec `StepBK1`). `own_IsIntMatrix_det_mem` -> `bq1_IsIntMatrix_det_mem`. -/
section BR1bq7
namespace RHClosure
section partA
open scoped nonZeroDivisors Real
open Module NumberField InfinitePlace Ideal Nat

/-- Minkowski bound ≤ 2^d |disc|. -/
theorem br1_minkowski_le (F : Type*) [Field F] [NumberField F] :
    (4 / π) ^ nrComplexPlaces F *
      ((finrank ℚ F)! / (finrank ℚ F) ^ (finrank ℚ F) * √|(discr F : ℝ)|) ≤
    ((2 ^ finrank ℚ F * (discr F).natAbs : ℕ) : ℝ) := by
  have hd : (0 : ℝ) < (discr F).natAbs := by
    exact_mod_cast Int.natAbs_pos.2 (NumberField.discr_ne_zero F)
  have habs : |(discr F : ℝ)| = ((discr F).natAbs : ℝ) := by
    rw [Nat.cast_natAbs, Int.cast_abs]
  have hn : (0 : ℝ) < (finrank ℚ F : ℝ) ^ (finrank ℚ F) := by
    have : 0 < finrank ℚ F := Module.finrank_pos
    positivity
  have h1 : (4 / π) ≤ 2 := by
    rw [div_le_iff₀ Real.pi_pos]; linarith [Real.pi_gt_three]
  have h4pos : 0 ≤ 4 / π := by positivity
  have hr2 : nrComplexPlaces F ≤ finrank ℚ F := by
    have := InfinitePlace.card_add_two_mul_card_eq_rank F
    omega
  have hA : (4 / π) ^ nrComplexPlaces F ≤ 2 ^ finrank ℚ F :=
    calc (4 / π) ^ nrComplexPlaces F ≤ 2 ^ nrComplexPlaces F := pow_le_pow_left₀ h4pos h1 _
      _ ≤ 2 ^ finrank ℚ F := pow_le_pow_right₀ (by norm_num) hr2
  have hB : ((finrank ℚ F)! : ℝ) / (finrank ℚ F) ^ (finrank ℚ F) ≤ 1 := by
    rw [div_le_one hn]; exact_mod_cast Nat.factorial_le_pow _
  have hC : √|(discr F : ℝ)| ≤ ((discr F).natAbs : ℝ) := by
    rw [habs]
    exact Real.sqrt_le_self_iff.2 (Or.inr (by exact_mod_cast Nat.one_le_iff_ne_zero.2 (Int.natAbs_ne_zero.2 (NumberField.discr_ne_zero F))))
  have hBpos : 0 ≤ ((finrank ℚ F)! : ℝ) / (finrank ℚ F) ^ (finrank ℚ F) := by positivity
  push_cast
  calc (4 / π) ^ nrComplexPlaces F *
        (((finrank ℚ F)! : ℝ) / (finrank ℚ F) ^ (finrank ℚ F) * √|(discr F : ℝ)|)
      ≤ 2 ^ finrank ℚ F * (1 * ((discr F).natAbs : ℝ)) := by
        refine mul_le_mul hA (mul_le_mul hB hC (Real.sqrt_nonneg _) zero_le_one) ?_ (by positivity)
        positivity
    _ = _ := by ring

/-- own: pairs (n, x mod n) cover the class group -/
theorem br1_classNumber_le (F : Type*) [Field F] [NumberField F] :
    classNumber F ≤ (2 ^ finrank ℚ F * (discr F).natAbs) ^ (finrank ℚ F + 1) := by
  set B : ℕ := 2 ^ finrank ℚ F * (discr F).natAbs with hB
  -- indexing type
  have hne : ∀ n : Finset.Ioc 0 B, span {((n : ℕ) : 𝓞 F)} ≠ ⊥ := fun n => by
    have : ((n : ℕ) : 𝓞 F) ≠ 0 := by exact_mod_cast (Finset.mem_Ioc.1 n.2).1.ne'
    simpa using this
  have : ∀ n : Finset.Ioc 0 B, Finite (𝓞 F ⧸ span {((n : ℕ) : 𝓞 F)}) :=
    fun n => Ideal.finiteQuotientOfFreeOfNeBot _ (hne n)
  -- the covering map
  let f : (Σ n : Finset.Ioc 0 B, 𝓞 F ⧸ span {((n : ℕ) : 𝓞 F)}) → ClassGroup (𝓞 F) :=
    fun x => ClassGroup.mk0 ⟨span {((x.1 : ℕ) : 𝓞 F), x.2.out}, mem_nonZeroDivisors_of_ne_zero (by
      intro h0
      have hm : ((x.1 : ℕ) : 𝓞 F) ∈ (span {((x.1 : ℕ) : 𝓞 F), x.2.out} : Ideal (𝓞 F)) :=
        subset_span (by simp)
      rw [h0, Ideal.zero_eq_bot, Ideal.mem_bot] at hm
      exact hne x.1 (by rw [hm]; simp))⟩
  have hsurj : Function.Surjective f := by
    intro C
    obtain ⟨I, rfl, hI⟩ := exists_ideal_in_class_of_norm_le C
    have hIB : absNorm (I : Ideal (𝓞 F)) ≤ B := by
      have h := hI.trans (br1_minkowski_le F)
      exact_mod_cast h
    have hpos : 0 < absNorm (I : Ideal (𝓞 F)) := absNorm_pos_of_nonZeroDivisors I
    set m := absNorm (I : Ideal (𝓞 F)) with hm
    have hle : span {(m : 𝓞 F)} ≤ (I : Ideal (𝓞 F)) := by
      rw [span_singleton_le_iff_mem]; exact absNorm_mem _
    have hm0 : span {(m : 𝓞 F)} ≠ 0 := by
      have : (m : 𝓞 F) ≠ 0 := by exact_mod_cast hpos.ne'
      simpa using this
    obtain ⟨a, ha⟩ := IsDedekindDomain.exists_sup_span_eq hle hm0
    have hmem : m ∈ Finset.Ioc 0 B := Finset.mem_Ioc.2 ⟨hpos, hIB⟩
    refine ⟨⟨⟨m, hmem⟩, Ideal.Quotient.mk _ a⟩, ?_⟩
    simp only [f]
    congr 1
    apply Subtype.ext
    simp only
    -- span {m, out (mk a)} = I
    rw [← ha, span_insert]
    set y := (Ideal.Quotient.mk (span {((m : ℕ) : 𝓞 F)}) a).out with hy
    have hout : y - a ∈ span {((m : ℕ) : 𝓞 F)} := by
      rw [← Ideal.Quotient.eq]
      exact Quotient.out_eq _
    have h1 : y ∈ span {((m : ℕ) : 𝓞 F)} ⊔ span {a} := by
      have := Ideal.add_mem _ (Ideal.mem_sup_left hout) (Ideal.mem_sup_right (mem_span_singleton_self a))
      simpa using this
    have h2 : a ∈ span {((m : ℕ) : 𝓞 F)} ⊔ span {y} := by
      have := Ideal.sub_mem _ (Ideal.mem_sup_right (mem_span_singleton_self y)) (Ideal.mem_sup_left hout)
      simpa using this
    apply le_antisymm
    · exact sup_le le_sup_left ((span_singleton_le_iff_mem _).2 h1)
    · exact sup_le le_sup_left ((span_singleton_le_iff_mem _).2 h2)
  -- count
  have : Finite (Σ n : Finset.Ioc 0 B, 𝓞 F ⧸ span {((n : ℕ) : 𝓞 F)}) := inferInstance
  have hcard := Nat.card_le_card_of_surjective f hsurj
  rw [Nat.card_sigma] at hcard
  have hterm : ∀ n : Finset.Ioc 0 B, Nat.card (𝓞 F ⧸ span {((n : ℕ) : 𝓞 F)}) ≤ B ^ finrank ℚ F := by
    intro n
    have h1 : Nat.card (𝓞 F ⧸ span {((n : ℕ) : 𝓞 F)}) = (n : ℕ) ^ finrank ℤ (𝓞 F) := by
      rw [← Submodule.cardQuot_apply, ← Ideal.absNorm_apply]
      exact absNorm_span_natCast _
    rw [h1, RingOfIntegers.rank]
    exact Nat.pow_le_pow_left (Finset.mem_Ioc.1 n.2).2 _
  have hsum : ∑ n : Finset.Ioc 0 B, Nat.card (𝓞 F ⧸ span {((n : ℕ) : 𝓞 F)}) ≤
      B * B ^ finrank ℚ F := by
    calc _ ≤ ∑ _n : Finset.Ioc 0 B, B ^ finrank ℚ F := Finset.sum_le_sum fun n _ => hterm n
      _ = Fintype.card (Finset.Ioc 0 B) * B ^ finrank ℚ F := by simp
      _ ≤ B * B ^ finrank ℚ F := by
        refine Nat.mul_le_mul_right _ ?_
        simp
  have : classNumber F = Nat.card (ClassGroup (𝓞 F)) := by
    rw [classNumber, Nat.card_eq_fintype_card]
  rw [this]
  calc _ ≤ _ := hcard
    _ ≤ B * B ^ finrank ℚ F := hsum
    _ = B ^ (finrank ℚ F + 1) := (pow_succ' B _).symm


end partA

/-! ## (b) -/

section partB
open Polynomial Fintype Module Submodule Finset LinearMap

theorem br1_twist_one_spec {P : Parameters} {D : Data P} :
    ((Data.Twist.toTameChar 1 : D.TameChar).toAutChar = 1 ∧
      Data.MFoldTwist.toTwist 1 = (1 : D.Twist)) ∧
    (Data.Twist.toTameChar 1 : D.TameChar).Q = ∅ :=
  ⟨⟨rfl, rfl⟩, rfl⟩

theorem br1_algebraMap_mem_cycloField {P : Parameters} (D : Data P) (x : D.E) :
    algebraMap D.E Ω x ∈ cycloField D.cycloConductor :=
  (P.toCycloField x).2

universe uU
theorem br1_range_tupleIdem_le {U : Type uU} [NormedAddCommGroup U] [InnerProductSpace ℂ U]
    {P : Parameters} (D : Data P)
    {f : MonoidAlgebra ℂ ((i : (i : Fin 2) × D.ChosenPlace i) → GL D.RowIndex (ResField (D.chosen ⟨i.fst, i.snd⟩))) →ₐ[ℂ]
      Module.End ℂ U}
    {c : (x : (i : Fin 2) × D.ChosenPlace i) → Polynomial (ResField (D.chosen ⟨x.fst, x.snd⟩))}
    (h : c ∈ D.goodTupleFamilies) :
    LinearMap.range (f (tupleIdem D.RowIndex c)) ≤ LinearMap.range (f D.e₀) := by
  classical
  have ho := tupleIdem_orthogonal (k := fun x : (i : Fin 2) × D.ChosenPlace i => ResField (D.chosen ⟨x.fst, x.snd⟩))
    (n := D.RowIndex)
  -- e₀ · e_c = e_c, by orthogonality of the idempotents
  have h1 : D.e₀ * tupleIdem D.RowIndex c = tupleIdem D.RowIndex c := by
    unfold Data.e₀
    rw [Finset.sum_mul, Finset.sum_eq_single c]
    · rw [ho.mul_eq]; simp only [↓reduceIte]
    · intro b _ hb
      rw [ho.mul_eq]; simp only [hb, ↓reduceIte]
    · intro hc; exact absurd h hc
  -- apply f : f e_c = f e₀ ∘ f e_c
  have h2 : f (tupleIdem D.RowIndex c) = f D.e₀ ∘ₗ f (tupleIdem D.RowIndex c) := by
    conv_lhs => rw [← h1]
    rw [map_mul]; rfl
  rw [h2]
  exact LinearMap.range_comp_le_range _ _
example : (type_of% @br1_range_tupleIdem_le.{uU}) = (type_of% @Data.range_tupleIdem_le.{uU}) := rfl

theorem br1_range_goodLift_le {P : Parameters} (D : Data P) {ϑ : D.TameChar} {j : ↑D.LiftIndex}
    {N : Submodule ℂ (D.auxPair ϑ ↑j).FormV}
    (h : ∀ (p : FinPlace D.E × ℕ → ℂ),
      ∀ y ∈ D.goodForms (D.spaceW ↑j) ⊓ D.eigenPart (D.spaceW ↑j) p,
        ∀ c ∈ D.goodTupleFamilies,
          (D.auxLift ϑ ↑j) y ∈ LinearMap.range ((D.auxPair ϑ ↑j).groupAlgAction (tupleIdem D.RowIndex c)) →
            (D.auxLift ϑ ↑j) y ∈ N) :
    (D.goodLift ϑ ↑j).range ≤ N := by
  classical
  set W := D.spaceW (j : ℕ) with hW
  -- the pull-back of N under  θ_j^* ∘ e₀  is a subspace of the forms of principal level
  let S : Submodule ℂ (D.principalForms W) :=
    N.comap (D.auxLift ϑ j ∘ₗ (D.principalRep W).asAlgebraHom D.e₀)
  -- (i) each simultaneous eigenspace lies in S
  have hS : ∀ p, D.eigenPart W p ≤ S := by
    intro p y hy
    -- e₀ is the sum of the good tuple idempotents
    have hsum : (D.principalRep W).asAlgebraHom D.e₀ y =
        ∑ c ∈ D.goodTupleFamilies, (D.principalRep W).asAlgebraHom (tupleIdem D.RowIndex c) y := by
      simp only [Data.e₀, map_sum, LinearMap.sum_apply]
    show D.auxLift ϑ j ((D.principalRep W).asAlgebraHom D.e₀ y) ∈ N
    rw [hsum, map_sum]
    refine Submodule.sum_mem _ fun c hc => ?_
    -- the component e_c y is a good form with the same eigensystem
    have hgood : (D.principalRep W).asAlgebraHom (tupleIdem D.RowIndex c) y ∈ D.goodForms W :=
      br1_range_tupleIdem_le D (f := (D.principalRep W).asAlgebraHom) hc ⟨y, rfl⟩
    have heig : (D.principalRep W).asAlgebraHom (tupleIdem D.RowIndex c) y ∈ D.eigenPart W p :=
      D.principalRep_mem_eigenPart _ hy _
    -- θ_j^* is equivariant for the group algebra
    have hlift : D.auxLift ϑ j ((D.principalRep W).asAlgebraHom (tupleIdem D.RowIndex c) y) =
        (D.auxPair ϑ j).groupAlgAction (tupleIdem D.RowIndex c) (D.auxLift ϑ j y) :=
      D.groupAlgAction_auxLift y
    exact h p _ ⟨hgood, heig⟩ c hc (by rw [hlift]; exact ⟨_, rfl⟩)
  -- (ii) hence S = ⊤, by decomposition into eigenspaces
  have hTop : ⊤ ≤ S := by
    rw [← D.iSup_eigenPart W]
    exact iSup_le hS
  -- (iii) conclude on the range of θ_j^* restricted to the good forms
  rintro _ ⟨z, rfl⟩
  obtain ⟨w, hw⟩ := z.2
  have hw' : w ∈ S := hTop trivial
  have : D.goodLift ϑ j z = (D.auxLift ϑ j ∘ₗ (D.principalRep W).asAlgebraHom D.e₀) w := by
    simp only [Data.goodLift, LinearMap.comp_apply, Submodule.subtype_apply, ← hw]
    rfl
  rw [this]
  exact hw'
example : (type_of% @br1_range_goodLift_le) = (type_of% @Data.range_goodLift_le) := rfl

end partB

section partC
open Finset Fint Fintype Matrix NumberField Polynomial Submodule LevelPlaces.LevelForm

theorem br1_inv_pow_eq_one {k : Type*} [Field k] (u : kˣ) (M : ℕ) (h : (u : k) ^ M = 1) :
    ((u⁻¹ : kˣ) : k) ^ M = 1 := by
  have hu : u ^ M = 1 := Units.ext (by rw [Units.val_pow_eq_pow_val, h, Units.val_one])
  rw [← Units.val_pow_eq_pow_val, inv_pow, hu, inv_one, Units.val_one]

theorem br1_scaleRoots_not_isRoot_one {k : Type*} [Field k] (p : k[X]) (u : kˣ)
    (h : ¬ p.IsRoot ((u⁻¹ : kˣ) : k)) : ¬ (p.scaleRoots (u : k)).IsRoot 1 := by
  intro h1
  have h2 := Polynomial.scaleRoots_eval₂_mul (p := p) (RingHom.id k) ((u⁻¹ : kˣ) : k) (u : k)
  simp only [RingHom.id_apply] at h2
  rw [Units.mul_inv] at h2
  have h3 : Polynomial.eval₂ (RingHom.id k) 1 (p.scaleRoots (u : k)) = 0 := by
    simpa [Polynomial.eval₂_id] using h1
  rw [h3] at h2
  simp only [RingHom.id_apply, Polynomial.eval₂_id] at h2
  have h4 : (u : k) ^ p.natDegree ≠ 0 := pow_ne_zero _ u.ne_zero
  have := (mul_eq_zero.1 h2.symm).resolve_left h4
  exact h (by simpa [Units.val_inv_eq_inv_val] using this)


theorem br1_isApt_auxPair {P : Parameters} (D' : Data P) (ϑ' : D'.Twist) (j : D'.LiftIndex)
    {c : (x : (i : Fin 2) × D'.ChosenPlace i) → Polynomial (ResField (D'.chosen ⟨x.fst, x.snd⟩))}
    (h : c ∈ D'.goodTupleFamilies) :
  IsApt (D'.auxPair ϑ'.toTameChar j) c ϑ' := by
  have hcard : Fintype.card D'.RowIndex = D'.r := D'.card_rowIndex
  have hrk : (D'.auxPair ϑ'.toTameChar j).rankDiff = D'.t := by
    show Fintype.card (D'.RowIndex ⊕ Fin D'.t) - Fintype.card D'.RowIndex = D'.t
    rw [Fintype.card_sum, Fintype.card_fin]; omega
  have h' i := (mem_filter.1 (mem_piFinset.1 (Finset.mem_map_equiv.1 h) i)).2
  refine ⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨j, j.2, rfl⟩
  · rw [hrk, hcard]; exact ⟨D'.r_odd, D'.t_odd⟩
  · rw [hrk, hcard]; exact ⟨le_rfl, le_rfl⟩
  · intro i
    exact ((h' i.1).1 i.2).1
  · intro k
    obtain ⟨w, hw⟩ := (h' k).2
    refine ⟨⟨k, w⟩, w.2.2, Or.inl ⟨hcard, hw⟩⟩
  · intro i
    unfold twistedLabel
    refine br1_scaleRoots_not_isRoot_one _ _ ?_
    have hch := isChosen_chosenPlace (ϑ := ϑ'.toTameChar) (L := D'.levelPlaces ϑ'.toTameChar) rfl i
    -- ψ of the auxiliary pair at the chosen place: (ω^j ϑ)_w, killed by ω-exponent
    have hψ : ((D'.auxPair ϑ'.toTameChar ↑j).ψ ((D'.auxPair ϑ'.toTameChar ↑j).chosenPlace i)) ^ P.Mω D'.s = 1 :=
      D'.omega_zpow_mul_pow_eq_one (j : ℤ) hch.2.1
    have hψ' : (((D'.auxPair ϑ'.toTameChar ↑j).ψ ((D'.auxPair ϑ'.toTameChar ↑j).chosenPlace i))⁻¹) ^ P.Mω D'.s = 1 := by
      rw [inv_pow, hψ, inv_one]
    have hu := charName_pow_eq_one (T := faithfulChar (ResField ((D'.auxPair ϑ'.toTameChar ↑j).chosenPlace i))) hψ'
    refine ((h' i.1).1 i.2).2 _ ?_
    exact br1_inv_pow_eq_one _ _ hu

section rankone
variable {P} {D : Data P} (ϑ : D.Twist) {p : D.Pair} {j} (H : p.IsRankOne j)
theorem br1_isApt_rank_one {P : Parameters} {D : Data P} (ϑ : D.Twist) {p : D.Pair} {j : ℕ}
    (H : p.IsRankOne j) :
    IsApt (p.lValueData H.1 ϑ).auxPair (fun _ ↦ X - 1) ϑ := by
  obtain ⟨hlift, hz, hj, hc⟩ := H
  have h2c : Fintype.card (Data.RankOneIndex p.z) = 2 * p.z := hlift.1
  have hrk : (p.lValueData hlift ϑ.toTameChar).auxPair.rankDiff = 2 * p.z - 1 := by
    simp [AuxPair.rankDiff, h2c]
  have hzm : D.m < p.z := (Set.mem_Ioc.1 hz).1
  have hzr : p.z ≤ D.r := (Set.mem_Ioc.1 hz).2
  have ht : D.t = 5 * D.r := rfl
  refine ⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨j, hj.1, ?_⟩
    show p.ψ * ϑ.ψ = D.ω ^ (j : ℤ) * ϑ.ψ
    rw [hj.2]
  · rw [hrk, Fintype.card_unit]
    refine ⟨odd_one, ?_⟩
    have : 2 * p.z - 1 = 2 * (p.z - 1) + 1 := by omega
    rw [this]; exact odd_two_mul_add_one _
  · rw [hrk, Fintype.card_unit]
    refine ⟨by omega, ?_⟩
    omega
  · intro i
    rw [Fintype.card_unit]
    refine ⟨monic_X_sub_C 1, ?_, ?_, ?_⟩
    · exact (separable_X_sub_C (x := (1 : _))).squarefree
    · exact natDegree_X_sub_C 1
    · simp
  · intro k
    exact ⟨⟨k, D.chosenEquiv k 1⟩, (D.chosenEquiv k 1).2.2, Or.inr ⟨rfl, rfl⟩⟩
  · intro i
    unfold twistedLabel
    refine br1_scaleRoots_not_isRoot_one _ _ ?_
    have hch := isChosen_chosenPlace (ϑ := ϑ.toTameChar) (L := D.levelPlaces ϑ.toTameChar) rfl i
    set w := (p.lValueData hlift ϑ.toTameChar).auxPair.chosenPlace i with hw
    -- the tame part of the auxiliary pair at the chosen place w is ω_w^j (ϑ is trivial there), nontrivial
    have hj1 : (1 : ℤ) ≤ (j : ℤ) := by exact_mod_cast (Set.mem_Icc.1 hj.1).1
    have hjm : (j : ℤ).natAbs ≤ 8 * D.m := by
      have := (Set.mem_Icc.1 hj.1).2; omega
    have hne : (D.ω ^ (j : ℤ)) w ≠ 1 := (D.omega_zpow_ne_one (j : ℤ) ⟨by omega, hjm⟩ w).2 hch.1
    have hψ : (p.lValueData hlift ϑ.toTameChar).auxPair.ψ w ≠ 1 := by
      show (p.ψ * ϑ.ψ) w ≠ 1
      rw [Pi.mul_apply, hj.2, hch.2.1, mul_one]
      exact hne
    intro hroot
    have h1 : (((charName (faithfulChar (ResField w))) ((p.lValueData hlift ϑ.toTameChar).auxPair.ψ w)⁻¹)⁻¹ : _) = 1 :=
      Units.ext (by simpa [sub_eq_zero] using hroot)
    have h2 := (map_eq_one_iff _ (charName (faithfulChar (ResField w))).injective).1 (inv_eq_one.1 h1)
    exact hψ (inv_eq_one.1 h2)

end rankone
end partC

section partE
open Polynomial Fintype Module Submodule Finset LinearMap Matrix

theorem br1_goodForms_inf_eigenPart_eq_bot {P : Parameters} (D : Data P) {s s' : D.RowIndex → ℤˣ}
    {V : Space D.E D.RowIndex s} {V' : Space D.E D.RowIndex s'}
    [∀ (v : D.Φ), (toHCParam s (D.paramW v)).HasGap ↑D.h]
    [∀ (v : D.Φ), (toHCParam s' (D.paramW v)).HasGap ↑D.h]
    (o : D.HasRigidLabels V) (o' : D.HasRigidLabels V')
    {q : FinPlace D.E × ℕ → ℂ} (e : D.goodForms V' ⊓ D.eigenPart V' q = ⊥) :
    D.goodForms V ⊓ D.eigenPart V q = ⊥ := by
  classical
  -- a Hecke element πH equal to 1 on the q-parts and 0 on all other (finitely many) parts
  obtain ⟨πH, hπH⟩ := D.exists_hecke_proj_eigenPart q (D.finite_eigenPart V' ⊤).toFinset
  -- (1) πH maps every eigenspace of V' into the q-part
  have hmap : ∀ d, ∀ y ∈ D.eigenPart V' d, πH.1 V' y ∈ D.eigenPart V' q := by
    intro d y hy
    by_cases hd : d ∈ insert q (D.finite_eigenPart V' ⊤).toFinset
    · have := hπH d hd y hy
      rw [this]
      split_ifs with hdq
      · rw [← hdq]; exact hy
      · exact Submodule.zero_mem _
    · have hbot : D.eigenPart V' d = ⊥ := by
        by_contra hne
        apply hd
        refine Finset.mem_insert_of_mem ((Set.Finite.mem_toFinset _).2 ?_)
        show ⊤ ⊓ D.eigenPart V' d ≠ ⊥
        rw [top_inf_eq]; exact hne
      have : y = 0 := by simpa [hbot] using hy
      rw [this, map_zero]; exact Submodule.zero_mem _
  -- (2) hence πH maps all forms of V' into the q-part
  have hall : ∀ y, πH.1 V' y ∈ D.eigenPart V' q := by
    intro y
    have htop : y ∈ ⨆ p, D.eigenPart V' p := by rw [D.iSup_eigenPart V']; trivial
    have hle : (⨆ p, D.eigenPart V' p) ≤ (D.eigenPart V' q).comap (πH.1 V') :=
      iSup_le fun d y hy => hmap d y hy
    exact hle htop
  -- (3) πH kills the good forms of V'
  have hkill : ∀ z : D.goodForms V', D.heckeOnGood V' πH z = 0 := by
    intro z
    have hz : (D.heckeOnGood V' πH z : D.principalForms V') ∈ D.goodForms V' ⊓ D.eigenPart V' q :=
      ⟨(D.heckeOnGood V' πH z).2, hall z.1⟩
    rw [e] at hz
    exact Subtype.ext (by simpa using hz)
  -- (4) 1 - πH acts as the identity on the good forms of V', so has determinant 1
  have hdet' : (D.heckeOnGood V' (1 - πH)).det = 1 := by
    have : D.heckeOnGood V' (1 - πH) = LinearMap.id := by
      refine LinearMap.ext fun z => ?_
      have hz0 : πH.1 V' z.1 = 0 := congrArg Subtype.val (hkill z)
      have hsub : ((1 - πH).1 V') z.1 = z.1 - πH.1 V' z.1 := rfl
      refine Subtype.ext (Subtype.ext ?_)
      show (((1 - πH).1 V') z.1 : D.principalForms V').1 = z.1.1
      rw [hsub, hz0, sub_zero]
    rw [this]; exact LinearMap.det_id
  -- (5) determinants agree on V and V'
  have hdet : (D.heckeOnGood V (1 - πH)).det ≠ 0 := by
    rw [own_det_heckeOnGood_eq D o o', hdet']; exact one_ne_zero
  -- (6) so 1 - πH is injective on the good forms of V
  have hinj := (LinearMap.equivOfDetNeZero _ hdet).injective
  refine bot_unique fun y hy => ?_
  have hy1 : πH.1 V y = y := by
    have := hπH q (Finset.mem_insert_self _ _) y hy.2
    simpa using this
  have h0 : D.heckeOnGood V (1 - πH) ⟨y, hy.1⟩ = 0 := by
    refine Subtype.ext (Subtype.ext ?_)
    have hsub : ((1 - πH).1 V) y = y - πH.1 V y := rfl
    show (((1 - πH).1 V) y : D.principalForms V).1 = 0
    rw [hsub, hy1, sub_self]; rfl
  have := hinj (h0.trans (map_zero (LinearMap.equivOfDetNeZero _ hdet)).symm)
  have h' := congrArg (fun x : D.goodForms V => x.1.1) this
  simpa using h'
  


end partE

section partF
open Finset Fint Fintype Matrix NumberField Polynomial Submodule LevelPlaces.LevelForm
open ComplexConjugate MeasureTheory Complex MulAction Subgroup

variable {P : Parameters} (D : Data P) (ϑ : D.TameChar) {j : D.LiftIndex}

theorem br1_lifts_auxLift {p : FinPlace D.E × ℕ → ℂ} {y : SubmoduleElem (D.principalForms (D.spaceW j))}
    (hy : y ∈ D.eigenPart (D.spaceW j) p) :
    (D.auxPair ϑ j).Lifts (D.auxLift ϑ j y) (fun x1 x2 => p (x1, x2)) := by
  intro w hw hS
  have h1 := AuxPair.adjoint_theta_eq_formLift _ (D.fitsParams_auxPair ϑ j) (D.inner_auxLift ϑ y)
  -- (a) the ranks: rank V = rank W + (rank V − rank W)
  have hrank : Fintype.card (D.RowIndex ⊕ Fin D.t) =
      Fintype.card D.RowIndex + (D.auxPair ϑ j).rankDiff := by
    simp [AuxPair.rankDiff]
  -- (b) both characters of the pair are unramified at w
  have hua : CharUnramifiedAt (HeckeChar.finPart (AutChar.baseChange (D.auxPair ϑ j).a)) w :=
    AutChar.HasWeight.charUnramifiedAt rfl rfl
  have hw1 : w ∉ (D.auxPair ϑ j).places := fun h => hS (Or.inl h)
  have hw2 : star w ∉ (D.auxPair ϑ j).places := fun h => hS (Or.inr h)
  have hub : CharUnramifiedAt (HeckeChar.finPart (AutChar.baseChange (D.auxPair ϑ j).b)) w :=
    AutChar.HasWeight.charUnramifiedAt (ν := (D.auxPair ϑ j).b) (ψ := (D.auxPair ϑ j).ψ) ((D.auxPair ϑ j).tame_eq_one w hw1)
      ((D.auxPair ϑ j).tame_eq_one (star w) hw2)
  -- (c) w is a split place off the level: needed to use sphericality of y
  have hsplit : D.IsSplitOffLevel w := by
    refine ⟨hw, fun h => hS ?_⟩
    have hsub : Set.range D.chosen ⊆ (D.auxPair ϑ j).places := by
      rintro _ ⟨i, rfl⟩
      exact ⟨Sum.inl i, rfl⟩
    exact Set.union_subset_union hsub (Set.preimage_mono hsub) h
  -- (d) sphericality of the form y on W_j at w, with the Hecke polynomial of its eigensystem p
  have hsph := D.isSphericalWith_of_mem_eigenPart (D.spaceW j) hy hsplit
  rw [h1]
  refine (isSphericalWith_toAlgForm_iff _ _).2
    (isSphericalWith_formLift hrank hua hub hw ?_
      ((D.fitsParams_auxPair ϑ j).isEdge.isArrow _ _ (D.auxPair ϑ j).auxDatum.2).1 hsph)
  -- (e) the datum is supported at the single place w, off the conjugation closure of the level
  simp_all [AuxPair.auxDatum, Space.projOn_name_vacElem, places_levelModulus]

end partF
end RHClosure
end BR1bq7

/-! ## Rejeu de StepBP8 (`own_exists_isFitFamily` et sa chaîne budgétaire) avec les copies `br1_…` de StepBQ7. `denominatorLe_rowBudget` reste externe. -/
section BR1bp8
open Submodule Data Polynomial Multiset Finset Real NumberField
namespace RHClosure
open Submodule Data Polynomial Multiset Finset Real NumberField


theorem br1_sum_padicVal_log_le (T : Finset ℕ) (hT : ∀ l ∈ T, Nat.Prime l) (a : ℕ) :
    ∑ l ∈ T, (padicValNat l a : ℝ) * Real.log l ≤ log⁺ (a : ℝ) := by
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · simp only [padicValNat_zero_right, Nat.cast_zero, zero_mul, Finset.sum_const_zero]
    exact Real.posLog_nonneg
  have h1 : ∀ l ∈ T, (padicValNat l a : ℝ) * Real.log l = (a.factorization l : ℝ) * Real.log l := by
    intro l hl
    rw [Nat.factorization_def a (hT l hl)]
  have h2 : ∑ l ∈ T, (padicValNat l a : ℝ) * Real.log l ≤
      ∑ l ∈ T ∪ a.primeFactors, (a.factorization l : ℝ) * Real.log l := by
    rw [Finset.sum_congr rfl h1]
    refine Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left ?_
    intro l _ _
    exact mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg l)
  have h3 : ∑ l ∈ T ∪ a.primeFactors, (a.factorization l : ℝ) * Real.log l
      = ∑ l ∈ a.primeFactors, (a.factorization l : ℝ) * Real.log l := by
    symm
    refine Finset.sum_subset Finset.subset_union_right ?_
    intro l _ hl
    have : a.factorization l = 0 := Finsupp.notMem_support_iff.1 (by simpa using hl)
    simp [this]
  have h4 : Real.log a = ∑ l ∈ a.primeFactors, (a.factorization l : ℝ) * Real.log l := by
    rw [Real.log_nat_eq_sum_factorization a]
    rfl
  calc _ ≤ _ := h2
    _ = Real.log a := by rw [h3, h4]
    _ = _ := (Real.log_of_nat_eq_posLog).symm


theorem br1_sum_half_pow_log_le (T : Finset ℕ) :
    ∑ l ∈ T, ((1 / 2 : ℝ) ^ l) * Real.log l ≤ 2 := by
  have h1 : ∀ l ∈ T, ((1 / 2 : ℝ) ^ l) * Real.log l ≤ (l : ℝ) * (1 / 2 : ℝ) ^ l := by
    intro l _
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (Real.log_le_self (Nat.cast_nonneg l)) (by positivity)
  have hs : HasSum (fun n : ℕ => (n : ℝ) * (1 / 2 : ℝ) ^ n) ((1 / 2) / (1 - 1 / 2) ^ 2) :=
    hasSum_coe_mul_geometric_of_norm_lt_one (by norm_num [abs_of_pos])
  have h2 : ∑ l ∈ T, (l : ℝ) * (1 / 2 : ℝ) ^ l ≤ (1 / 2) / (1 - 1 / 2) ^ 2 :=
    sum_le_hasSum T (fun n _ => by positivity) hs
  calc _ ≤ ∑ l ∈ T, (l : ℝ) * (1 / 2 : ℝ) ^ l := Finset.sum_le_sum h1
    _ ≤ _ := h2
    _ = 2 := by norm_num

theorem br1_sum_crudeUnit_log_le {P : Parameters} (D : Data P) (T : Finset ℕ)
    (hT : ∀ l ∈ T, Nat.Prime l) :
    ∑ l ∈ T, ((crudeUnit l D : NNReal) : ℝ) * Real.log l ≤ log⁺ (D.chosenGroupOrder : ℝ) + 2 := by
  have e : ∀ l, ((crudeUnit l D : NNReal) : ℝ) * Real.log l =
      (padicValNat l D.chosenGroupOrder : ℝ) * Real.log l + ((1 / 2 : ℝ) ^ l) * Real.log l := by
    intro l
    simp only [crudeUnit, NNReal.coe_add, NNReal.coe_natCast, NNReal.coe_pow, NNReal.coe_div,
      NNReal.coe_one, NNReal.coe_ofNat]
    ring
  simp only [e, Finset.sum_add_distrib]
  exact add_le_add (br1_sum_padicVal_log_le T hT _) (br1_sum_half_pow_log_le T)


/-- the integer `X` of the odd-Sha bound, as used in `rowBudget`. -/
noncomputable abbrev br1_shaX {P : Parameters} (D : Data P) : ℕ :=
  (exists_length_shaOdd_le _ D.t _ (br1_algebraMap_mem_cycloField D)).choose

theorem br1_rowBudget_eq {P : Parameters} (D : Data P) (l : ℕ) :
    ((rowBudget D l : NNReal) : ℝ) =
      (D.h₂ : ℝ) ^ 27 * (((crudeUnit l D : NNReal) : ℝ) + (padicValNat l (br1_shaX D) : ℝ)) +
      4 * (D.f : ℝ) * (10 ^ 6 * ((D.m : ℝ) / D.k * ((D.b₁ : ℝ) * (padicValNat l D.gProd : ℝ) +
        (padicValNat l ((2 * D.b₁).factorial *
          (∏ k ∈ Finset.Ioc (D.b₁ - 30 * D.h₂ ^ 3) (D.b₁ + 30 * D.h₂ ^ 3), k) ^ D.h₂ ^ 3) : ℝ)))) := by
  unfold rowBudget _root_.loss lambdaLoss
  push_cast
  ring

theorem br1_sum_rowBudget_log_eq {P : Parameters} (D : Data P) (T : Finset ℕ) :
    ∑ l ∈ T, ((rowBudget D l : NNReal) : ℝ) * Real.log l =
      (D.h₂ : ℝ) ^ 27 * (∑ l ∈ T, ((crudeUnit l D : NNReal) : ℝ) * Real.log l +
        ∑ l ∈ T, (padicValNat l (br1_shaX D) : ℝ) * Real.log l) +
      4 * (D.f : ℝ) * (10 ^ 6 * ((D.m : ℝ) / D.k * ((D.b₁ : ℝ) *
        ∑ l ∈ T, (padicValNat l D.gProd : ℝ) * Real.log l +
        ∑ l ∈ T, (padicValNat l ((2 * D.b₁).factorial *
          (∏ k ∈ Finset.Ioc (D.b₁ - 30 * D.h₂ ^ 3) (D.b₁ + 30 * D.h₂ ^ 3), k) ^ D.h₂ ^ 3) : ℝ) *
            Real.log l))) := by
  simp only [br1_rowBudget_eq, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  ring


section numberfield
open NumberField

theorem br1_finrank_eq_two_mul_card (K : Type*) [Field K] [NumberField K] [IsTotallyComplex K] :
    Module.finrank ℚ K = 2 * Fintype.card (InfinitePlace K) := by
  rw [← InfinitePlace.sum_mult_eq]
  simp only [IsTotallyComplex.mult_eq, Finset.sum_const, Finset.card_univ, smul_eq_mul]
  ring

theorem br1_abs_discr_eq (K : Type*) [Field K] [NumberField K] [IsTotallyComplex K] :
    (|discr K| : ℝ) = (rootDiscr K ^ Fintype.card (InfinitePlace K)) ^ 2 := by
  rw [← pow_mul, mul_comm, ← br1_finrank_eq_two_mul_card, rootDiscr_def]
  have h := (Real.rpow_inv_natCast_pow (x := ((|discr K| : ℤ) : ℝ)) (Int.cast_nonneg (abs_nonneg _))
    (Module.finrank_pos (R := ℚ) (M := K)).ne').symm
  rw [Int.cast_abs] at h ⊢
  exact h

end numberfield

section budget
open NumberField

/-- the product of `k` over `(b - a, b + a]` is at most `(b + a)^(2a)`. -/
theorem br1_prod_Ioc_le (b a : ℕ) :
    (∏ k ∈ Finset.Ioc (b - a) (b + a), k) ≤ (b + a) ^ (a + a) := by
  have h1 : (∏ k ∈ Finset.Ioc (b - a) (b + a), k) ≤ ∏ _k ∈ Finset.Ioc (b - a) (b + a), (b + a) :=
    Finset.prod_le_prod (fun k hk => (Finset.mem_Ioc.1 hk).2)
  rw [Finset.prod_const, Nat.card_Ioc] at h1
  refine h1.trans ?_
  rcases Nat.eq_zero_or_pos (b + a) with h0 | h0
  · have : b = 0 ∧ a = 0 := by omega
    obtain ⟨rfl, rfl⟩ := this
    simp
  · exact Nat.pow_le_pow_right h0 (by omega)

theorem br1_posLog_shaX_le {P : Parameters} (D : Data P) :
    log⁺ (br1_shaX D : ℝ) ≤ Real.log (2 ^ (4 * (D.cycloConductor + D.t + 3) ^ 27) *
      (2 ^ (2 * Fintype.card (InfinitePlace D.E)) *
        (rootDiscr D.E ^ Fintype.card (InfinitePlace D.E)) ^ 2) ^
        (2 * Fintype.card (InfinitePlace D.E) + 1)) := by
  obtain ⟨hne, hle, -⟩ := (exists_length_shaOdd_le _ D.t _ (br1_algebraMap_mem_cycloField D)).choose_spec
  have hcn : classNumber D.E ≤ (2 ^ Module.finrank ℚ D.E * (discr D.E).natAbs) ^
      (Module.finrank ℚ D.E + 1) := br1_classNumber_le D.E
  have h1 : (br1_shaX D : ℝ) ≤ 2 ^ (4 * (D.cycloConductor + D.t + 3) ^ 27) *
      (2 ^ (2 * Fintype.card (InfinitePlace D.E)) *
        (rootDiscr D.E ^ Fintype.card (InfinitePlace D.E)) ^ 2) ^
        (2 * Fintype.card (InfinitePlace D.E) + 1) := by
    have h2 : (br1_shaX D : ℝ) ≤ ((2 ^ (4 * (D.cycloConductor + D.t + 3) ^ 27) *
        (2 ^ Module.finrank ℚ D.E * (discr D.E).natAbs) ^ (Module.finrank ℚ D.E + 1) : ℕ) : ℝ) :=
      Nat.cast_le.2 (hle.trans (Nat.mul_le_mul_left _ hcn))
    refine h2.trans (le_of_eq ?_)
    have hd : (((discr D.E).natAbs : ℕ) : ℝ) =
        (rootDiscr D.E ^ Fintype.card (InfinitePlace D.E)) ^ 2 := by
      rw [← br1_abs_discr_eq, Nat.cast_natAbs, Int.cast_abs]
    rw [br1_finrank_eq_two_mul_card]
    push_cast
    rw [hd]
  have hpos : (0 : ℝ) < ((br1_shaX D : ℕ) : ℝ) := Nat.cast_pos.2 (Nat.pos_of_ne_zero hne)
  rw [Real.log_of_nat_eq_posLog]
  exact Real.log_le_log hpos h1


theorem br1_posLog_W_le {P : Parameters} (D : Data P) :
    log⁺ (((2 * D.b₁).factorial * (∏ k ∈ Finset.Ioc (D.b₁ - 30 * D.h₂ ^ 3) (D.b₁ + 30 * D.h₂ ^ 3), k) ^
        D.h₂ ^ 3 : ℕ) : ℝ) ≤
      Real.log (((2 * D.b₁).factorial : ℝ) *
        (((D.b₁ : ℝ) + 30 * (D.h₂ : ℝ) ^ 3) ^ (30 * D.h₂ ^ 3 + 30 * D.h₂ ^ 3)) ^ D.h₂ ^ 3) := by
  have h1 : ((2 * D.b₁).factorial * (∏ k ∈ Finset.Ioc (D.b₁ - 30 * D.h₂ ^ 3) (D.b₁ + 30 * D.h₂ ^ 3), k) ^
        D.h₂ ^ 3 : ℕ) ≤ (2 * D.b₁).factorial *
      ((D.b₁ + 30 * D.h₂ ^ 3) ^ (30 * D.h₂ ^ 3 + 30 * D.h₂ ^ 3)) ^ D.h₂ ^ 3 :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (br1_prod_Ioc_le _ _) _)
  have hpos : 0 < (2 * D.b₁).factorial * (∏ k ∈ Finset.Ioc (D.b₁ - 30 * D.h₂ ^ 3) (D.b₁ + 30 * D.h₂ ^ 3), k) ^
        D.h₂ ^ 3 := by
    refine Nat.mul_pos (Nat.factorial_pos _) (pow_pos (Finset.prod_pos fun k hk => ?_) _)
    have := (Finset.mem_Ioc.1 hk).1
    omega
  rw [Real.log_of_nat_eq_posLog]
  have h2 := Real.log_le_log (Nat.cast_pos.2 hpos) (Nat.cast_le (α := ℝ).2 h1)
  refine h2.trans (le_of_eq ?_)
  push_cast
  rfl


/-- the three comparisons with the scale of the data (`HasLogBound`), each by instance search. -/
theorem br1_cmp_group {P : Parameters} (D : Data P) :
    9 * (Real.log D.chosenGroupOrder + 1 / 2 / (1 / 2) ^ 2) ≤ D.x ^ 999 := own_le_of_hasLogBound D

theorem br1_cmp_loss {P : Parameters} (D : Data P) :
    4 * ((D.f : ℝ) * (10 ^ 6 * ((D.m : ℝ) / D.k * ((D.b₁ : ℝ) *
      Real.log D.gProd + Real.log (((2 * D.b₁).factorial : ℝ) *
      (((D.b₁ : ℝ) + 30 * (D.h₂ : ℝ) ^ 3) ^ (30 * D.h₂ ^ 3 + 30 * D.h₂ ^ 3)) ^ D.h₂ ^ 3))))) ≤
      D.B₀ / 2 := own_le_of_hasLogBound D

theorem br1_cmp_unit {P : Parameters} (D : Data P) :
    (D.h₂ : ℝ) ^ 27 * (Real.log D.chosenGroupOrder + 1 / 2 / (1 / 2) ^ 2 +
      Real.log (2 ^ (4 * (D.cycloConductor + D.t + 3) ^ 27) *
      (2 ^ (2 * Fintype.card (InfinitePlace D.E)) *
        (rootDiscr D.E ^ Fintype.card (InfinitePlace D.E)) ^ 2) ^
        (2 * Fintype.card (InfinitePlace D.E) + 1))) ≤ D.B₀ / 2 := own_le_of_hasLogBound D

theorem br1_budget_sums {P : Parameters} (D : Data P) (T : Finset ℕ) (hT : ∀ l ∈ T, Nat.Prime l) :
    ∑ l ∈ T, (rowBudget D l : ℝ) * Real.log l ≤ D.B₀ ∧
      ∑ l ∈ T, 9 * (crudeUnit l D : ℝ) * Real.log l ≤ D.x ^ 999 := by
  -- the local sums, one per prime-power content
  have sc := br1_sum_crudeUnit_log_le D T hT
  have sX := br1_sum_padicVal_log_le T hT (br1_shaX D)
  have sg := br1_sum_padicVal_log_le T hT D.gProd
  have sW := br1_sum_padicVal_log_le T hT ((2 * D.b₁).factorial *
    (∏ k ∈ Finset.Ioc (D.b₁ - 30 * D.h₂ ^ 3) (D.b₁ + 30 * D.h₂ ^ 3), k) ^ D.h₂ ^ 3)
  have lX := br1_posLog_shaX_le D
  have lW := br1_posLog_W_le D
  have lg : log⁺ (D.gProd : ℝ) = Real.log D.gProd := Real.log_of_nat_eq_posLog
  have lc : log⁺ (D.chosenGroupOrder : ℝ) = Real.log D.chosenGroupOrder :=
    Real.log_of_nat_eq_posLog
  have e2 : ∑ l ∈ T, 9 * (crudeUnit l D : ℝ) * Real.log l =
      9 * ∑ l ∈ T, (crudeUnit l D : ℝ) * Real.log l := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun l _ => by ring
  have hA : ∑ l ∈ T, (crudeUnit l D : ℝ) * Real.log l ≤
      Real.log D.chosenGroupOrder + 1 / 2 / (1 / 2) ^ 2 := by
    rw [← lc]; norm_num at sc ⊢; linarith
  rw [br1_sum_rowBudget_log_eq, e2]
  have hh : (0 : ℝ) ≤ (D.h₂ : ℝ) ^ 27 := by positivity
  have hf : (0 : ℝ) ≤ (D.f : ℝ) := by positivity
  have hmk : (0 : ℝ) ≤ (D.m : ℝ) / D.k := by positivity
  have hb : (0 : ℝ) ≤ (D.b₁ : ℝ) := by positivity
  refine ⟨?_, ?_⟩
  · have hI : (D.h₂ : ℝ) ^ 27 * (∑ l ∈ T, (crudeUnit l D : ℝ) * Real.log l +
        ∑ l ∈ T, (padicValNat l (br1_shaX D) : ℝ) * Real.log l) ≤
        (D.h₂ : ℝ) ^ 27 * (Real.log D.chosenGroupOrder + 1 / 2 / (1 / 2) ^ 2 +
          Real.log (2 ^ (4 * (D.cycloConductor + D.t + 3) ^ 27) *
      (2 ^ (2 * Fintype.card (InfinitePlace D.E)) *
        (rootDiscr D.E ^ Fintype.card (InfinitePlace D.E)) ^ 2) ^
        (2 * Fintype.card (InfinitePlace D.E) + 1))) :=
      mul_le_mul_of_nonneg_left (add_le_add hA (sX.trans lX)) hh
    have hII : 4 * (D.f : ℝ) * (10 ^ 6 * ((D.m : ℝ) / D.k * ((D.b₁ : ℝ) *
        ∑ l ∈ T, (padicValNat l D.gProd : ℝ) * Real.log l +
        ∑ l ∈ T, (padicValNat l ((2 * D.b₁).factorial *
          (∏ k ∈ Finset.Ioc (D.b₁ - 30 * D.h₂ ^ 3) (D.b₁ + 30 * D.h₂ ^ 3), k) ^ D.h₂ ^ 3) : ℝ) *
            Real.log l))) ≤ 4 * ((D.f : ℝ) * (10 ^ 6 * ((D.m : ℝ) / D.k * ((D.b₁ : ℝ) *
        Real.log D.gProd + Real.log (((2 * D.b₁).factorial : ℝ) *
        (((D.b₁ : ℝ) + 30 * (D.h₂ : ℝ) ^ 3) ^ (30 * D.h₂ ^ 3 + 30 * D.h₂ ^ 3)) ^ D.h₂ ^ 3))))) := by
      have inner : (D.b₁ : ℝ) * ∑ l ∈ T, (padicValNat l D.gProd : ℝ) * Real.log l +
          ∑ l ∈ T, (padicValNat l ((2 * D.b₁).factorial *
            (∏ k ∈ Finset.Ioc (D.b₁ - 30 * D.h₂ ^ 3) (D.b₁ + 30 * D.h₂ ^ 3), k) ^ D.h₂ ^ 3) : ℝ) *
              Real.log l ≤ (D.b₁ : ℝ) * Real.log D.gProd + Real.log (((2 * D.b₁).factorial : ℝ) *
        (((D.b₁ : ℝ) + 30 * (D.h₂ : ℝ) ^ 3) ^ (30 * D.h₂ ^ 3 + 30 * D.h₂ ^ 3)) ^ D.h₂ ^ 3) :=
        add_le_add (mul_le_mul_of_nonneg_left (sg.trans lg.le) hb) (sW.trans lW)
      rw [mul_assoc 4]
      gcongr
    calc _ ≤ D.B₀ / 2 + D.B₀ / 2 :=
          add_le_add (hI.trans (br1_cmp_unit D)) (hII.trans (br1_cmp_loss D))
      _ = D.B₀ := add_halves _
  · exact (mul_le_mul_of_nonneg_left hA (by norm_num)).trans (br1_cmp_group D)


end budget

/-- re-proof of `cmSign_star`. -/
theorem br1_cmSign_star {P : Parameters} {D : Data P} (σ : D.E →+* ℂ) :
    @cmSign D.E _ _ (star σ) = -cmSign σ := by
  have hmk : InfinitePlace.mk (star σ) = InfinitePlace.mk σ := InfinitePlace.mk_conjugate_eq σ
  have hor : Φ (InfinitePlace.mk σ) = σ ∨ star (Φ (InfinitePlace.mk σ)) = σ :=
    InfinitePlace.mk_eq_iff.1 (mk_Φ _)
  have hne : ∀ φ : D.E →+* ℂ, star φ ≠ φ := fun φ h =>
    IsTotallyComplex.complexEmbedding_not_isReal φ (ComplexEmbedding.isReal_iff.2 h)
  unfold cmSign
  rw [hmk]
  rcases hor with h | h
  · have e1 : σ = Φ (InfinitePlace.mk σ) := h.symm
    have e2 : ¬ star σ = Φ (InfinitePlace.mk σ) := fun h2 => hne σ (h2.trans h)
    rw [if_pos e1, if_neg e2]
  · have e1 : ¬ σ = Φ (InfinitePlace.mk σ) := fun h2 => hne (Φ (InfinitePlace.mk σ)) (h.trans h2)
    have e2 : star σ = Φ (InfinitePlace.mk σ) := (congrArg star h.symm).trans (star_star _)
    rw [if_neg e1, if_pos e2]
    rfl

theorem br1_coprime_q_of_isAuxiliary {P : Parameters} {D : Data P} {ℓ : ℕ} [ThePrime ℓ] {I : Finset (FinPlace D.E)}
    (c : IsAuxiliary (badPlaces D ℓ) I) :
    ℓ.Coprime (∏ w ∈ I, w.q) ∧ (D.gProd * D.N).Coprime (∏ w ∈ I, w.q) := by
  -- each place of I has prime norm, not dividing ℓ·(g·N)
  have hnd : ∀ w ∈ I, ¬ (w.q ∣ ℓ * (D.gProd * D.N)) := by
    intro w hw hdvd
    refine (c w hw).1 ?_
    simpa [badPlaces] using w.1.mem_of_dvd hdvd.natCast w.1.absNorm_mem
  have h1 : ∀ w ∈ I, Nat.Coprime (ℓ * (D.gProd * D.N)) w.q := fun w hw =>
    ((Nat.Prime.coprime_iff_not_dvd (c w hw).2.1).2 (hnd w hw)).symm
  have h2 : Nat.Coprime (ℓ * (D.gProd * D.N)) (∏ w ∈ I, w.q) := Nat.Coprime.prod_right h1
  exact Nat.coprime_mul_iff_left.1 h2

theorem br1_row_rank_one {P : Parameters} (D : Data P) {ℓ : ℕ} [ThePrime ℓ] (ι : PadicIso ℓ)
    (p : {p : D.Pair × D.LiftIndex // p.1.IsRankOne p.2}) : ∃ T : GalRep ℓ D.E Unit, HasRow (p.1.1.lValueData p.2.1 (Twist.toTameChar 1)).auxPair 1 T := by
  refine exists_row_for_all_twists ι (br1_isApt_rank_one 1 p.2) 1 (fun _ ↦ {0}) 1 ?_ ?_ ?_
  · have hfin := (@isFiniteTypeAt_char ℓ _ _ D.E _ _ · 1 Unit _ _ continuous_one (by simp))
    simp_rw [← C_1]
    have hr : (Matrix.GeneralLinearGroup.scalar Unit).comp (1 : Gal(Ω/D.E) →* (PadicAlgCl ℓ)ˣ) = 1 := by
      ext g; simp
    have hkill : ∀ A : ClosurePlace, IsFiniteTypeAt (1 : GalRep ℓ D.E Unit) A ∧ (HasJumpsAt (1 : GalRep ℓ D.E Unit) A fun _ => {0}) ∧
        ∀ s, PolyKillsAt (1 : GalRep ℓ D.E Unit) A s (Polynomial.X - 1) := by
      intro A
      have h := hfin A
      simp only [hr] at h
      obtain ⟨h1, h2, h3⟩ := h
      refine ⟨h1, h2, fun t => ?_⟩
      have := h3 t
      simpa only [MonoidHom.one_apply, Units.val_one, map_one] using this
    have hconj : IsConjSelfDual (Fintype.card Unit) (1 : GalRep ℓ D.E Unit) := by
      refine ⟨continuous_one, ?_, ?_⟩
      · intro x _ hx
        have h1 := hx 1
        simp only [MonoidHom.one_apply, Units.val_one, mul_one] at h1
        ext a b
        simp only [Matrix.trace, Matrix.diag, Finset.univ_unique, Finset.sum_singleton] at h1
        simpa [Subsingleton.elim a (), Subsingleton.elim b ()] using h1
      · intro g
        simp only [Fintype.card_unit, tsub_self, pow_zero, one_mul, MonoidHom.one_apply,
          Units.val_one]
    refine { toIsConjSelfDual := hconj, local_conditions := ?_, labelled := ?_ }
    · intro v _ A _
      obtain ⟨h1, h2, h3⟩ := hkill A
      exact ⟨h1, h2, fun _ => isGoodAt_iff.2 ⟨h1, fun s _ => h3 s⟩⟩
    · intro i A s a _
      have h := (hkill A).2.2 s
      rw [Polynomial.aroots_def, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C,
        Polynomial.roots_X_sub_C]
      simp only [map_one, Multiset.map_singleton, Multiset.prod_singleton, Polynomial.C_1]
      exact h
  · intro g
    simp only [Pi.one_apply, map_one, MonoidHom.one_apply, Units.val_one]
    rw [Matrix.trace_one, Fintype.card_unit, Nat.cast_one]
    exact tendsto_const_nhds
  · -- arithmetic facts on the pair p = (ν, z), rank one for j
    obtain ⟨⟨p0, j⟩, hp⟩ := p
    obtain ⟨hlift, hz, ⟨hj, hψ⟩, hcw⟩ := hp
    have hzm : D.m < p0.z := (Set.mem_Ioc.1 hz).1
    have hzr : p0.z ≤ D.r := (Set.mem_Ioc.1 hz).2
    have hjm : (j : ℕ) ≤ D.m := (hj : (j : ℕ) ∈ D.LiftIndex).2
    have ht : D.t = 5 * D.r := rfl
    have hbig : ∀ v, 2 * D.h₂ ^ 2 + D.t + 1 ≤ D.w j v := fun v =>
      RHClosure.own_nat_le_of_hasLogBound D
    have hr1 : 1 ≤ D.r := RHClosure.own_nat_le_of_hasLogBound D
    have hrd : (Pair.lValueData hlift (Twist.toTameChar 1)).auxPair.rankDiff = 2 * p0.z - 1 := by
      simp [AuxPair.rankDiff, hlift.1]
    have hwt : ∀ v, (Pair.lValueData hlift (Twist.toTameChar 1)).auxPair.weight v =
        -(p0.z : ℤ) - ((p0.c v - p0.z : ℕ) : ℤ) := by
      intro v
      have h2 : Fintype.card (RankOneIndex p0.z) = 2 * p0.z := hlift.1
      simp only [LValueData.auxPair, Pair.lValueData, h2]
      rw [Nat.mul_div_cancel_left _ two_pos, Nat.cast_add]
      ring
    -- the shifted jump at σ, in integers: u_σ = -ε c_σ + z - 1 (ε = ±1 the CM sign)
    have hfacts : ∀ σ : D.E →+* ℂ, p0.z ≤ p0.c (NumberField.InfinitePlace.mk σ) ∧
        p0.c (NumberField.InfinitePlace.mk σ) ≤ D.w j (NumberField.InfinitePlace.mk σ) ∧
        D.w j (NumberField.InfinitePlace.mk σ) + D.r ≤ p0.c (NumberField.InfinitePlace.mk σ) + D.t ∧
        2 * D.h₂ ^ 2 + D.t + 1 ≤ D.w j (NumberField.InfinitePlace.mk σ) := by
      intro σ
      obtain ⟨h1, h2⟩ : p0.c (NumberField.InfinitePlace.mk σ) ≤ D.w j (NumberField.InfinitePlace.mk σ) ∧
          D.w j (NumberField.InfinitePlace.mk σ) + D.r ≤ p0.c (NumberField.InfinitePlace.mk σ) + D.t :=
        hcw (NumberField.InfinitePlace.mk σ)
      have h3 := hbig (NumberField.InfinitePlace.mk σ)
      refine ⟨?_, h1, h2, h3⟩
      generalize D.h₂ ^ 2 = H2 at h3
      omega
    have hε : ∀ σ : D.E →+* ℂ, ((cmSign σ : ℤˣ) : ℤ) = 1 ∨ ((cmSign σ : ℤˣ) : ℤ) = -1 := fun σ => by
      rcases Int.units_eq_one_or (cmSign σ) with h | h <;> simp [h]
    have hsub : ∀ σ : D.E →+* ℂ, p0.c (NumberField.InfinitePlace.mk σ) - p0.z + p0.z =
        p0.c (NumberField.InfinitePlace.mk σ) := fun σ => Nat.sub_add_cancel (hfacts σ).1
    have h2c : Fintype.card (RankOneIndex p0.z) = 2 * p0.z := hlift.1
    refine ⟨?_, ?_, ⟨(j : ℕ), hjm, ?_⟩, ?_, ?_⟩
    · exact ⟨by simp, by simpa using hr1⟩
    · rw [hrd]; omega
    · intro σ u hmem
      simp only [Multiset.map_singleton, Multiset.mem_singleton] at hmem
      subst hmem
      right
      obtain ⟨h1, h2, h3, h4⟩ := hfacts σ
      rw [h2c, Nat.mul_div_cancel_left _ two_pos, hsub σ, hrd, Fintype.card_unit]
      rw [abs_le]
      rcases hε σ with h | h <;> rw [h] <;> push_cast [Nat.cast_sub (show 1 ≤ 2 * p0.z by omega)] <;>
        constructor <;> omega
    · intro σ
      simp only [← Multiset.cons_zero, Multiset.map_cons, Multiset.map_zero, Multiset.countP_cons,
        Multiset.countP_zero]
      obtain ⟨h1, h2, h3, h4⟩ := hfacts σ
      rw [h2c, Nat.mul_div_cancel_left _ two_pos, hsub σ, hrd, Fintype.card_unit]
      have hk : 100 * D.m ≤ D.k := RHClosure.own_nat_le_of_hasLogBound D
      split_ifs with h
      · rcases hε σ with h' | h' <;> rw [h'] at h <;> push_cast [Nat.cast_sub (show 1 ≤ 2 * p0.z by omega)] at h <;>
          generalize D.h₂ ^ 2 = H2 at h h4 <;> omega
      · omega
    · intro σ
      simp only [← Multiset.cons_zero, Multiset.map_cons, Multiset.map_zero, Multiset.countP_cons,
        Multiset.countP_zero]
      obtain ⟨h1, h2, h3, h4⟩ := hfacts σ
      have hstar : NumberField.InfinitePlace.mk (star σ) = NumberField.InfinitePlace.mk σ :=
        NumberField.InfinitePlace.mk_conjugate_eq σ
      rw [hstar, br1_cmSign_star, h2c, Nat.mul_div_cancel_left _ two_pos, hsub σ, hrd, Fintype.card_unit]
      have hz2 : 1 ≤ 2 * p0.z := by omega
      have hzm' : D.m < (p0, j).1.z := hzm
      have hzr' : (p0, j).1.z ≤ D.r := hzr
      rcases hε σ with h | h <;> simp only [Units.val_neg, h] <;>
        push_cast [Nat.cast_sub hz2] <;> split_ifs <;> omega


theorem br1_exists_isFitFamily {P : Parameters} (D : Data P) : ∃ θ, D.IsFitFamily θ := by
  -- Step 1 : for each rank-one pair, a row of the trivial lift (same row for all twists)
  choose R' F' using fun {ℓ} {_ : ThePrime ℓ} {ι : PadicIso ℓ}
    (p : {p : D.Pair × D.LiftIndex // p.1.IsRankOne p.2}) => br1_row_rank_one D ι p
  -- Step 2 : for each good eigensystem, a row of the auxiliary pair
  choose R F using fun {ℓ} {_ : ThePrime ℓ} {ι : PadicIso ℓ} (a : _ × (D.finite_eigenPart _
    (D.goodForms _)).toFinset) ↦ exists_hasRow_auxPair ι ((Set.Finite.mem_toFinset _).1 a.2.2) a.1
  -- Step 3 : one m-fold twist per embedding, with short Selmer groups
  choose τ H using fun κ : PrimePadicIso ↦ @exists_mFoldTwist_selmerLengthLe _ D κ.1 ⟨⟩ ⟨κ.2⟩ _ _
    (·.getRight?.map 0 |> @RowBlockIndex _ 1) _
    (Sum.rec _ _) (Sum.rec (⟨_, F · |>.1⟩) (⟨_, F' · |>.1⟩)) ⌊D.r * rowBudget D κ.1⌋₊.succ
  have hD1 : ∀ (κ : PrimePadicIso) (j : D.LiftIndex), DenominatorLe κ.2
      (D.auxPair ((τ κ).powTwist j).toTameChar j) D.e₀ (D.goodLift ((τ κ).powTwist j).toTameChar j).range
      (rowBudget D κ.1 * Real.log κ.1) := by
    intro κ j
    have := ThePrime.mk (p := κ.1)
    refine denominatorLe_rowBudget _ _ (H κ j).1 ?_
    refine br1_range_goodLift_le D ?_
    intro q y hy c hc hmem
    rcases eq_or_ne (y : _) 0 with h0 | h0
    · simp [h0]
    · have hqm : D.goodForms (D.spaceW D.m) ⊓ D.eigenPart (D.spaceW D.m) q ≠ ⊥ := by
        intro hbot
        apply h0
        have := (br1_goodForms_inf_eigenPart_eq_bot D (D.hasRigidLabels_spaceW j)
          (D.hasRigidLabels_spaceW ⟨_, RHClosure.own_nat_le_of_hasLogBound D, .refl⟩) hbot).le hy
        simpa using this
      refine Submodule.subset_span ⟨⟨⟨y, hy.1⟩, rfl⟩, ⟨c, hmem, br1_isApt_auxPair D _ j hc,
        br1_range_tupleIdem_le D hc⟩, _, br1_lifts_auxLift D _ hy.2, _, _,
        F ⟨j, q, (Set.Finite.mem_toFinset _).2 hqm⟩, ?_, (H κ j).2.1 (.inl _)⟩
      change D.liftChar _ j = D.liftChar TameChar.one j * ((τ κ).powTwist j).toAutChar
      have h1 : TameChar.toAutChar (TameChar.one : D.TameChar) = 1 := (br1_twist_one_spec (D := D)).1.1
      unfold Data.liftChar
      rw [h1, mul_one]
  have hD2 : ∀ (κ : PrimePadicIso) (j : D.LiftIndex) (p : D.Pair) (hp : p.IsRankOne j),
      DenominatorLe κ.2 (p.lValueData hp.1 ((τ κ).powTwist j).toTameChar).auxPair
        (tupleIdem Unit fun _ => Polynomial.X - 1)
        (ℂ ∙ (p.lValueData hp.1 ((τ κ).powTwist j).toTameChar).trivialLift)
        (rowBudget D κ.1 * Real.log κ.1) := by
    intro κ j p hp
    have := ThePrime.mk (p := κ.1)
    refine denominatorLe_rowBudget _ _ (H κ j).1 ?_
    refine Submodule.span_mono (fun y hy => ?_)
    rw [Set.mem_singleton_iff] at hy
    subst hy
    refine ⟨Submodule.mem_span_singleton_self _, ⟨_, trivialLift_mem_range_tupleProj_rank_one _ hp,
      br1_isApt_rank_one _ hp, le_rfl⟩, _, LValueData.auxPair_lifts_trivialLift _, _, _,
      F' ⟨(p, j), hp⟩, ?_, (H κ j).2.1 (.inr _)⟩
    have h1 : (1 : D.Twist).toAutChar = 1 := (br1_twist_one_spec (D := D)).1.1
    change p.ν * ((τ κ).powTwist j).toAutChar = (p.ν * (1 : D.Twist).toAutChar) * ((τ κ).powTwist j).toAutChar
    rw [h1, mul_one]
  -- Step 4 : the budgets summed over the primes (own derivation, `br1_budget_sums`)
  have s : ∀ T : Finset ℕ, (∀ l ∈ T, Nat.Prime l) →
      ∑ l ∈ T, (rowBudget D l : ℝ) * Real.log l ≤ D.B₀ := fun T hT => (br1_budget_sums D T hT).1
  have s' : ∀ T : Finset ℕ, (∀ l ∈ T, Nat.Prime l) →
      ∑ l ∈ T, 9 * (crudeUnit l D : ℝ) * Real.log l ≤ D.x ^ 999 :=
    fun T hT => (br1_budget_sums D T hT).2
  -- Step 5 : the three fields of `IsFitFamily`
  refine ⟨τ, ?_, ?_, ?_⟩
  · -- Q_ι prime to ℓ : from the auxiliary property of the first power
    intro κ
    have := ThePrime.mk (p := κ.1)
    have hq := (H κ ⟨1, .refl, RHClosure.own_nat_le_of_hasLogBound D⟩).1
    exact (br1_coprime_q_of_isAuxiliary hq.1).1
  · -- denominators of the lifts and of the rank-one lines, summing to at most B₀
    intro j
    exact ⟨fun l => (rowBudget D l : ℝ) * Real.log l, s, fun κ => ⟨hD1 κ j, hD2 κ j⟩⟩
  · -- height of the inverse ratios of ramified pairs
    intro j p t hp
    exact own_HeightLe_of_le s' fun κ => have := ThePrime.mk (p := κ.1); (H κ j).2.2 p t hp

end RHClosure
end BR1bp8

section BR1main
open Finset LinearMap Real Submodule Module Data Parameters LevelPlaces.LevelForm
  DirichletCharacter Filter ZMod RHV3Lean
namespace RHClosure

/-- **BQ1-1.** Énoncé de `Data.exists_family_covolumeSq_le`, avec nos théorèmes A, B et Hadamard. -/
theorem br1_exists_family_covolumeSq_le {P} (D : Data P) :
    ∃ n, ∃ y : Fin n → D.rows, LinearIndependent ℂ y ∧
      (1 - 4 / D.b ^ 2) * D.rowDim ≤ n ∧
      (∃ δ ≤ 5 * D.rowDim * Real.log (1 + D.b ^ 2) * D.budget, D.IndexLe y δ) ∧ ∀ σ,
      covolumeSq (D.Θ 1 ∘ y) σ ≤
        Real.exp (n * (D.mainHeight - D.m * D.remainder + D.logB * D.budget)) := by
  obtain ⟨q, q0, B, hB, ⟨S, hS, sp, size⟩, index⟩ := br1_short_forms D
  obtain ⟨-, -, t, ht, big⟩ := br1_enough_forms D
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
theorem br1_integral_forms_long {P} {D : Data P} {n : ℕ} {y : Fin n → D.rows} {δ V : ℝ}
    (i : LinearIndependent ℂ y) (hn : (1 - 4 / D.b ^ 2) * D.rowDim ≤ n) (I : D.IndexLe y δ)
    (hV : ∀ σ, covolumeSq (D.Θ 1 ∘ y) σ ≤ exp V) :
    D.rowDim * (D.mainHeight - 3 * (D.logB * D.budget)) ≤ V + 2 * δ := by
  obtain ⟨θ, o⟩ := br1_exists_isFitFamily D
  obtain ⟨c, _, Z⟩ := own_volume_iota_eq_prod_liftVolume_BQ6 D
  have h1 := br1_heightLe_volume_rows i hn I hV o
  have h2 := br1_heightLe_volume_ratio_sq o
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
theorem br1_finrank_rows_ne_zero {P} (D : Data P) : finrank ℂ D.rows ≠ 0 :=
  br1_finrank_rows_ne_zero_fill D

/-- **BQ1-4.** Énoncé de `star_inequality`. -/
theorem br1_star_inequality {P} {D : Data P} : D.m * D.remainder ≤ D.logB ^ 2 * D.budget := by
  obtain ⟨n, y, i, big, ⟨δ, index, I⟩, short⟩ := br1_exists_family_covolumeSq_le D
  have d0 : (0 : ℝ) < D.rowDim := mod_cast (br1_finrank_rows_ne_zero D).pos
  have hL : 0 < D.logB * D.budget := own_hasLogBound_pos D
  have hbpos : 0 < D.b := own_hasLogBound_pos D
  have hxpos : 0 < D.x := own_hasLogBound_pos D
  have hm0 : (0 : ℝ) ≤ (D.m : ℝ) := Nat.cast_nonneg _
  have hnd : (n : ℝ) ≤ D.rowDim := by
    exact_mod_cast Fintype.card_fin n ▸ i.fintype_card_le_finrank
  have long : (D.rowDim : ℝ) * (D.mainHeight - 3 * (D.logB * D.budget)) ≤
      n * (D.mainHeight - D.m * D.remainder + D.logB * D.budget) + 2 * δ :=
    br1_integral_forms_long i big I short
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

/-- Chaîne à deux échelles (énoncé d'AY1) avec `br1_star_inequality`. -/
theorem br1_two_scale_chain_core (P : Parameters) {ε : ℝ} (h : 0 < ε / 6 ∧ ε < 1 / 100) :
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
  refine ⟨D', rfl, ⟨a', b'⟩, w', br1_remainder_eq D', br1_star_inequality, ?_, ?_⟩
  · rw [hb, hlx]; exact e
  · rw [hb]; exact H'

/-- **BQ1-5a.** Énoncé de `ceiling_by_own_star`-AY2 (BN3). -/
theorem br1_ceiling (P : Parameters) {ε : ℝ} (h : 0 < ε / 6 ∧ ε < 1 / 100) :
    ∀ᶠ x in atTop, primeError P.d P.N₀ x ≤ x ^ (8 * ε + 2⁻¹ - 1) := by
  have hε : 0 < ε := by linarith [h.1]
  filter_upwards [br1_two_scale_chain_core P h,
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
theorem br1_local_ceiling_at_every_meeting (q : ℕ) [NeZero q] {ε : ℝ}
    (hε : 0 < ε / 6 ∧ ε < 1 / 100) (d : Nat.Primes) (hd : InClass q d) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ,
      primeError (classParameters q d hd).d (classParameters q d hd).N₀ (meetingScale n)
        ≤ C * meetingScale n ^ (8 * ε + 2⁻¹ - 1) := by
  obtain ⟨C, hC, h⟩ := ceiling_everywhere_with_constant (classParameters q d hd).d
    (classParameters q d hd).N₀ (br1_ceiling (classParameters q d hd) hε)
  exact ⟨C, hC, fun n => h _ (one_le_meetingScale n)⟩

/-- **BQ1-5b.** Énoncé d'AF5 (BN5). -/
theorem br1_local_ceiling_at_offCarrier_junction (q : ℕ) [NeZero q] {ε : ℝ}
    (hε : 0 < ε / 6 ∧ ε < 1 / 100) (d : Nat.Primes) (hd : InClass q d) :
    ∃ C : ℝ, 0 < C ∧ ∀ K : RHV6Fresh.OffCarrier,
      primeError (classParameters q d hd).d (classParameters q d hd).N₀
          ((fnPrimeAtRank (K.n + 1) : ℕ) : ℝ)
        ≤ C * ((fnPrimeAtRank (K.n + 1) : ℕ) : ℝ) ^ (8 * ε + 2⁻¹ - 1) := by
  obtain ⟨C, hC, h⟩ := br1_local_ceiling_at_every_meeting q hε d hd
  first
    | exact ⟨C, hC, fun K => h K.n⟩
    | exact ⟨C, hC, fun K => by simpa [meetingScale] using h K.n⟩

end RHClosure
end BR1main

/-! ## Contrôles : énoncés identiques -/
section BR1statements
open Data
example : (type_of% @RHClosure.br1_star_inequality) = (type_of% @star_inequality) := rfl
example : (type_of% @RHClosure.br1_ceiling) = (type_of% @RHClosure.ceiling_by_own_star_layer2) := rfl
example : (type_of% @RHClosure.br1_local_ceiling_at_offCarrier_junction) =
    (type_of% @RHClosure.local_ceiling_at_offCarrier_junction_layer2) := rfl
example : (type_of% @RHClosure.br1_exists_family_covolumeSq_le) = (type_of% @Data.exists_family_covolumeSq_le) := rfl
example : (type_of% @RHClosure.br1_integral_forms_long) = (type_of% @Data.integral_forms_long) := rfl
example : (type_of% @RHClosure.br1_exists_isFitFamily) = (type_of% @exists_isFitFamily) := rfl
end BR1statements

/-! ## Contrôles : constantes évitées -/
assert_avoids RHClosure.br1_star_inequality : star_inequality Data.exists_family_covolumeSq_le Data.integral_forms_long Data.abs_mainHeight_add_remainder_le eventually_primeError_le_rpow New.grh riemannHypothesis
assert_avoids RHClosure.br1_local_ceiling_at_offCarrier_junction : star_inequality Data.exists_family_covolumeSq_le Data.integral_forms_long Data.abs_mainHeight_add_remainder_le eventually_primeError_le_rpow New.grh riemannHypothesis Data.short_forms Data.enough_forms exists_isFitFamily Data.heightLe_volume_rows Data.heightLe_volume_ratio_sq HeightLe.nonneg one_determinant hadamard_det_inequality Data.sum_allowedLoss_mul_log_le exists_few_translates Data.volume_iota_eq_prod_liftVolume Data.heightLe_liftVolume_ratio Data.crude_rows Data.span_short_ramifiedColumns

#print axioms RHClosure.br1_star_inequality
#print axioms RHClosure.br1_ceiling
#print axioms RHClosure.br1_local_ceiling_at_offCarrier_junction

audit_external RHClosure.br1_star_inequality
audit_external RHClosure.br1_ceiling
audit_external RHClosure.br1_local_ceiling_at_offCarrier_junction

/-! ## Mesure (essais en fichier scratch, supprimé) : `assert_avoids` un par un sur `br1_local_ceiling_at_offCarrier_junction`

| constante externe                      | évitée ? | remarque |
|----------------------------------------|----------|----------|
| Data.volume_iota_eq_prod_liftVolume    | oui | |
| Data.heightLe_liftVolume_ratio         | oui | |
| Data.crude_rows                        | oui | |
| Data.span_short_ramifiedColumns        | oui | |
| Data.finrank_rows_ne_zero              | non | entre encore par un lemme externe appelé (non tracé : `trace_external` tué, EXIT=137, deux essais) |
| Data.ramifiedColumns_fill_rows         | non | idem |
| Data.le_of_hasLogBound                 | non | idem |
| Data.CostsSquares.mul                  | non | idem |
| HeightLe.mul, HeightLe.mono, HeightLe.pow | non | idem |
| Data.seesaw                            | non | idem |
| bad_share_le                           | non | idem |
| classNumber_le                         | non | idem |
`Fits.exists_translate_finrank_comap_le` : nom non résolu tel quel (le nom complet est `Filling.Fits.…`), non testé.
Origine précise de chaque « non » : NON MESURÉE. `denominatorLe_rowBudget` (externe) n'est pas rejoué ; `own_denominatorLe_of_clearing` (StepBQ7) est le seul morceau fourni. -/
