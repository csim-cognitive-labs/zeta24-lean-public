import Bridge.StepBJ4

/-!
# E514 (BM3) : `Data.ramifiedColumns_fill_rows` par notre dérivation, puis `finrank_rows_ne_zero`

Pré-enregistrement : `RHV6Fresh/PREENREGISTREMENT_E514_LA_LIMITE_LOCALE_REASSEMBLAGE_ET_REPRISES_20261205.md`.
Reprise de l'énoncé retiré en E510 (`logs/E510BJ4_retires.txt`) : le domaine de la composition est fixé
explicitement (`LinearMap.comp (M₁ := D.Column)`, `IsSpread (V := D.Column)`) ; les `open` reproduisent
le contexte de l'original (espace de noms `Data` ouvert, `Filling Module Submodule`).
-/

namespace RHClosure

section BM3

open Data Filling Module Submodule

-- options de compilation du paquet externe (lakefile.toml de grh-compact)
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3

/-- **BM3a.** Énoncé de `Data.ramifiedColumns_fill_rows` (domaine de la composition écrit). -/
theorem own_ramifiedColumns_fill_rows {P} (D : Data P) (c : ℂˣ) :
    IsSpread (V := D.Column) (fun s => D.goodProjTranslate s ∘ₗ
      (LinearMap.comp (M₁ := D.Column) D.poincare
        (c.1 • D.ramifyingOp Finset.univ : Module.End ℂ D.Column))) (D.b ^ 2)⁻¹ := by
  -- Étape 1 : taille. b⁹ ≤ N - 1, d'où la borne logarithmique inférieure de N - 1 (instance locale).
  have hN : D.b ^ 9 ≤ D.N - 1 := le_sub_iff_add_le.2 D.le_of_hasLogBound
  have := D.hasLogLower_of_le hN
  -- Étape 2 : l'entrée directe `Fits.exists_translate_finrank_comap_le`, ses cinq hypothèses
  -- (ρ unitaire par `inner_formRep` ; Q avec `petersson_poincare` ; idempotents centraux par
  -- `isCentralProj_sum_tupleIdem` ; partage mauvais par `bad_share_le` ; positivité de la mesure).
  -- Les types des hypothèses dépendent de ρ et Q fixés par unification : on ne peut les écrire
  -- qu'en passant les termes à l'application, comme dans l'original (même méthode).
  have h := Fits.exists_translate_finrank_comap_le (ρ :=
    .comp (D.principalRep _) (.mk' _ (by tauto))) (fun _ _ _ ↦ Space.inner_formRep ..) (fun _ ↦
    (D.filling_fits.petersson_poincare · · (@reduceFamily_liftResidue ..))) (fun _ ↦
    isCentralProj_sum_tupleIdem) (fun i ↦ (bad_share_le (M := P.Mω D.s) (q := D.g i) _ (9 * D.logB)
    (card_resField_eq_levelPrime _ i) rfl (card_chosenPlaces _ i) D.nat_lt_of_hasLogBound
    D.nat_lt_of_hasLogBound D.le_of_hasLogBound le_rfl D.le_of_hasLogBound).trans
    (Data.filling.eq_1 D ▸ D.le_of_hasLogBound)) (measureReal_pos_of_isLevel (K := D.chosenLevel))
  -- Étape 3 : l'idempotent. L'algèbre de groupe de ρ s'identifie à celle de la représentation
  -- principale en e₀ (but secondaire `?_`, traité à l'étape 6), puis cardinaux des lignes.
  erw [(?_ : Representation.asAlgebraHom _ _ = (principalRep ..).asAlgebraHom D.e₀), Shape.r,
    card_rowIndex, ← Nat.card_congr (.piCurry _)] at h
  -- Étape 4 : dimensions des colonnes via `columnCoords`.
  simp_rw [IsSpread, ← D.columnCoords.finrank_eq, ← (D.columnCoords.ofSubmodule' _).finrank_eq] at h
  -- Étape 5 : pour chaque F, la translatée fournie par h (borne de rang `finrank_rows_le_mass`),
  -- puis la comparaison par `ramifyingOp_finrank_comap_and_short`.
  refine fun F ↦ (h D.finrank_rows_le_mass F).imp' Sigma.uncurry fun _ h ↦
    .trans (mod_cast finrank_mono fun _ ↦ by simpa using!
    id) (((D.ramifyingOp_finrank_comap_and_short .univ _).1.trans (add_le_add h le_rfl)).trans ?_)
  -- Bilan des coefficients (même méthode que l'original).
  simp [← add_mul, add_assoc, card_piPlaces, Data.filling]; gcongr; use D.le_of_hasLogBound
  -- Étape 6 : l'identité d'idempotent.
  open Fint in simp_rw [asAlgebraHom_eq_sum, reindex_equiv (Equiv.piCurry _)]
  simp [Data.e₀, Data.goodTupleFamilies, tupleIdem, Finset.prod_univ_sum, Fintype.prod_sigma]; rfl

/-- **BM3b.** Énoncé de `Data.finrank_rows_ne_zero`, avec notre lemme de remplissage. -/
theorem own_finrank_rows_ne_zero' {P} (D : Data P) : finrank ℂ D.rows ≠ 0 := by
  intro e
  obtain ⟨s, hs⟩ := own_ramifiedColumns_fill_rows D 1 ⊤
  have e' : finrank ℂ ↥(LinearMap.range ((D.principalRep (D.spaceY 0)).asAlgebraHom D.e₀)) = 0 := e
  have hT : finrank ℂ (⊤ : Submodule ℂ D.Column) = finrank ℂ D.Column := finrank_top ℂ D.Column
  simp only [Submodule.comap_top, finrank_top] at hs
  try erw [hT] at hs
  simp only [e', Nat.cast_zero, zero_div, add_zero] at hs
  have hc := (finrank_pos_iff (R := ℂ)).2 D.columnCoords.nontrivial
  have hcR : (0 : ℝ) < (finrank ℂ D.Column : ℝ) := by exact_mod_cast hc
  have hb2 : (2 : ℝ) < D.b ^ 2 := D.lt_of_hasLogBound
  have hbp : (0 : ℝ) < D.b ^ 2 := by linarith
  have hηpos : (0 : ℝ) < (D.b ^ 2)⁻¹ := inv_pos.2 hbp
  have hηB : (D.b ^ 2)⁻¹ * D.b ^ 2 = 1 := inv_mul_cancel₀ (ne_of_gt hbp)
  have hη : (D.b ^ 2)⁻¹ < 1 / 2 := by nlinarith [mul_pos hηpos (sub_pos.2 hb2)]
  nlinarith [mul_pos (sub_pos.2 hη) hcR]

end BM3

end RHClosure

assert_avoids RHClosure.own_ramifiedColumns_fill_rows : Data.ramifiedColumns_fill_rows Data.finrank_rows_ne_zero star_inequality
assert_avoids RHClosure.own_finrank_rows_ne_zero' : Data.ramifiedColumns_fill_rows Data.finrank_rows_ne_zero star_inequality

audit_external RHClosure.own_ramifiedColumns_fill_rows
audit_external RHClosure.own_finrank_rows_ne_zero'

#print axioms RHClosure.own_ramifiedColumns_fill_rows
#print axioms RHClosure.own_finrank_rows_ne_zero'
