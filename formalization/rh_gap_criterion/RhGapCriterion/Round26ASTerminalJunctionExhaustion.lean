/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

/-
Copyright (c) 2026 csim-cognitive-labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: csim-cognitive-labs, OpenAI
-/
import RhGapCriterion.Round26ARRelationalRigidityRecovery
import RhGapCriterion.Round26AMPrimeScaleCharacterFaithfulness
import RhGapCriterion.Round26B4HeightDeterminedPlacementConstraint

/-!
# Tour 10AS — épuisement des jonctions terminales sur l'organisme AO/AP

Ce module exécute l'audit terminal après correction de l'interprétation du Tour 10AR.

Une jonction n'est retenue que lorsque les faits sont ramenés explicitement au MÊME membre,
au MÊME indice premier, à la MÊME colonne et, lorsque cela a un sens, au MÊME objet canonique
AO/AP. Une simple conjonction de conséquences de `hoff` n'est jamais présentée comme une
contradiction.

La grammaire active est exclusivement celle de `RigidCoupledZeroPrimeGrammar`,
`FullRigidCoupledZeroPrimeGrammar` et `CoupledRigidGrammar`. Les anciennes définitions
`ZeroConstellationGrammarBlock`, `zeroMemberState`, `zeroMemberTransition` et `zeroFamilyOf`
ne sont jamais utilisées comme grammaire.

L'audit exerce :

1. la paire réfléchie comme deux vraies lignes ordonnées ;
2. un défaut individuel à un indice `n ≥ 2` ;
3. toute la rigidité locale première sur cette même colonne ;
4. la dichotomie exacte du poids grammatical sur ce même défaut ;
5. `M^Z=M`, `Z_FULL -> M` et `M -> Z_FULL` dans le même organisme ;
6. le pont collectif exact de la même colonne simultanément au défaut individuel ;
7. l'invariance par échange de lignes des projections collectives existantes ;
8. le rejet de l'unicité naïve « mêmes labels premiers -> même entrée » ;
9. la frontière des caractères d'échelle.

Aucune égalité gap-de-hauteur/gap-premier, aucun placement zéro->colonne, aucune
non-compensation et aucune invariance de rapport ne sont supposés.
-/

open Complex Finset BigOperators ComplexConjugate

noncomputable section

namespace RhGap

private theorem reflectConjZero_mem_positiveRepresentatives
    {T : ℝ} {ρ : {ρ : ℂ // IsNontrivialZetaZero ρ}}
    (hρ : ρ ∈ positiveRepresentatives T) :
    reflectConjZero ρ ∈ positiveRepresentatives T := by
  unfold positiveRepresentatives at hρ ⊢
  rw [Finset.mem_filter] at hρ ⊢
  refine ⟨reflectConjZero_mem_heightConstellation.mpr hρ.1, ?_⟩
  have him : 0 < (ρ : ℂ).im := hρ.2
  rw [reflectConjZero_coe]
  simpa using him

private theorem mem_orderedPositiveRepresentatives_of_mem_positive
    {T : ℝ} {ρ : {ρ : ℂ // IsNontrivialZetaZero ρ}}
    (hρ : ρ ∈ positiveRepresentatives T) :
    ρ ∈ orderedPositiveRepresentatives T := by
  unfold orderedPositiveRepresentatives
  rw [Finset.mem_sort]
  exact hρ

/--
Témoin complètement aligné : les deux lignes réfléchies sont de vraies lignes de la vue
ordonnée et le défaut est choisi à un indice premier `n ≥ 2`.
-/
structure AlignedOfflinePrimeJunction
    (T : ℝ) (ρ : {ρ : ℂ // IsNontrivialZetaZero ρ}) where
  member : ρ ∈ positiveRepresentatives T
  offline : (ρ : ℂ).re ≠ 1 / 2
  primeIndex : ℕ
  primeIndex_ge_two : 2 ≤ primeIndex
  rowIndex : Fin (orderedPositiveRepresentatives T).length
  reflectedRowIndex : Fin (orderedPositiveRepresentatives T).length
  row_member : (orderedPositiveRepresentatives T).get rowIndex = ρ
  reflected_row_member :
    (orderedPositiveRepresentatives T).get reflectedRowIndex = reflectConjZero ρ
  rows_distinct : rowIndex ≠ reflectedRowIndex
  defect : RowContributionDefect ρ (reflectConjZero ρ) primeIndex 0

/-- Tout membre hors ligne fournit réellement un témoin aligné. -/
theorem alignedOfflinePrimeJunction_exists
    {T : ℝ} {ρ : {ρ : ℂ // IsNontrivialZetaZero ρ}}
    (hρ : ρ ∈ positiveRepresentatives T)
    (hoff : (ρ : ℂ).re ≠ 1 / 2) :
    Nonempty (AlignedOfflinePrimeJunction T ρ) := by
  have hρlist : ρ ∈ orderedPositiveRepresentatives T :=
    mem_orderedPositiveRepresentatives_of_mem_positive hρ
  have hσpos : reflectConjZero ρ ∈ positiveRepresentatives T :=
    reflectConjZero_mem_positiveRepresentatives hρ
  have hσlist : reflectConjZero ρ ∈ orderedPositiveRepresentatives T :=
    mem_orderedPositiveRepresentatives_of_mem_positive hσpos
  obtain ⟨ri, hri, hriEq⟩ := List.mem_iff_getElem.mp hρlist
  obtain ⟨si, hsi, hsiEq⟩ := List.mem_iff_getElem.mp hσlist
  let r : Fin (orderedPositiveRepresentatives T).length := ⟨ri, hri⟩
  let s : Fin (orderedPositiveRepresentatives T).length := ⟨si, hsi⟩
  have hrget : (orderedPositiveRepresentatives T).get r = ρ := by
    change (orderedPositiveRepresentatives T)[ri] = ρ
    exact hriEq
  have hsget : (orderedPositiveRepresentatives T).get s = reflectConjZero ρ := by
    change (orderedPositiveRepresentatives T)[si] = reflectConjZero ρ
    exact hsiEq
  have hrs : r ≠ s := by
    intro hrs
    have hget :=
      congrArg (fun t : Fin (orderedPositiveRepresentatives T).length =>
        (orderedPositiveRepresentatives T).get t) hrs
    have hval : ρ = reflectConjZero ρ :=
      hrget.symm.trans (hget.trans hsget)
    exact (reflectConjZero_ne_self_iff.mpr hoff) hval.symm
  obtain ⟨n, hn, hdef⟩ := offline_orbit_internal_defect_ge_two hoff
  exact ⟨{
    member := hρ
    offline := hoff
    primeIndex := n
    primeIndex_ge_two := hn
    rowIndex := r
    reflectedRowIndex := s
    row_member := hrget
    reflected_row_member := hsget
    rows_distinct := hrs
    defect := hdef
  }⟩

namespace AlignedOfflinePrimeJunction

/-- Bloc minimal AO/AP : une colonne, exactement celle où le défaut est certifié. -/
def activeGrammar
    {T : ℝ} {ρ : {ρ : ℂ // IsNontrivialZetaZero ρ}}
    (J : AlignedOfflinePrimeJunction T ρ) :
    CoupledRigidGrammar T J.primeIndex 1 :=
  canonicalCoupledRigidGrammar T J.primeIndex 1 J.primeIndex_ge_two

/-- Colonne `0` du bloc actif minimal. -/
def activeColumn
    {T : ℝ} {ρ : {ρ : ℂ // IsNontrivialZetaZero ρ}}
    (_J : AlignedOfflinePrimeJunction T ρ) : Fin 1 :=
  ⟨0, by omega⟩

/-- Toute extension AP du bloc, gardant le même indice de départ défaillant. -/
def windowGrammar
    {T : ℝ} {ρ : {ρ : ℂ // IsNontrivialZetaZero ρ}}
    (J : AlignedOfflinePrimeJunction T ρ) (K : ℕ) :
    CoupledRigidGrammar T J.primeIndex (K + 1) :=
  canonicalCoupledRigidGrammar T J.primeIndex (K + 1) J.primeIndex_ge_two

/-- Case crosswalk de la ligne de `ρ` sur la colonne défaillante. -/
def leftCell
    {T : ℝ} {ρ : {ρ : ℂ // IsNontrivialZetaZero ρ}}
    (J : AlignedOfflinePrimeJunction T ρ) :
    ConstellationPrimePatternCrosswalkCell T 1 where
  rowIndex := J.rowIndex.1
  rowIndex_lt := J.rowIndex.2
  column := 0
  column_lt := by omega

/-- Case crosswalk de la ligne réfléchie sur la même colonne. -/
def rightCell
    {T : ℝ} {ρ : {ρ : ℂ // IsNontrivialZetaZero ρ}}
    (J : AlignedOfflinePrimeJunction T ρ) :
    ConstellationPrimePatternCrosswalkCell T 1 where
  rowIndex := J.reflectedRowIndex.1
  rowIndex_lt := J.reflectedRowIndex.2
  column := 0
  column_lt := by omega

theorem leftCell_member
    {T : ℝ} {ρ : {ρ : ℂ // IsNontrivialZetaZero ρ}}
    (J : AlignedOfflinePrimeJunction T ρ) :
    crosswalkMember J.leftCell = ρ := by
  simpa [leftCell, crosswalkMember] using J.row_member

theorem rightCell_member
    {T : ℝ} {ρ : {ρ : ℂ // IsNontrivialZetaZero ρ}}
    (J : AlignedOfflinePrimeJunction T ρ) :
    crosswalkMember J.rightCell = reflectConjZero ρ := by
  simpa [rightCell, crosswalkMember] using J.reflected_row_member

theorem cell_rows_distinct
    {T : ℝ} {ρ : {ρ : ℂ // IsNontrivialZetaZero ρ}}
    (J : AlignedOfflinePrimeJunction T ρ) :
    J.leftCell.rowIndex ≠ J.rightCell.rowIndex := by
  intro h
  apply J.rows_distinct
  apply Fin.ext
  simpa [leftCell, rightCell] using h

/-! ## 2. Même ligne × même colonne : défaut réellement dans AO/AP -/

/-- Les deux entrées de la table AO/AP diffèrent sur la colonne active exacte. -/
theorem active_table_entries_differ
    {T : ℝ} {ρ : {ρ : ℂ // IsNontrivialZetaZero ρ}}
    (J : AlignedOfflinePrimeJunction T ρ) :
    J.activeGrammar.full.core.tableEntry J.rowIndex J.activeColumn
      ≠ J.activeGrammar.full.core.tableEntry J.reflectedRowIndex J.activeColumn := by
  have hleft :=
    J.activeGrammar.full.core.tableEntry_exact J.rowIndex J.activeColumn
  have hright :=
    J.activeGrammar.full.core.tableEntry_exact J.reflectedRowIndex J.activeColumn
  have hl : J.activeGrammar.full.core.zeroRows.get J.rowIndex = ρ := J.row_member
  have hr : J.activeGrammar.full.core.zeroRows.get J.reflectedRowIndex
      = reflectConjZero ρ := J.reflected_row_member
  rw [hleft, hright, hl, hr]
  simpa [activeColumn, RowContributionDefect] using J.defect

/-- Deux lignes distinctes, mêmes labels premiers et même famille, mais entrées différentes. -/
theorem same_column_same_prime_labels_different_entries
    {T : ℝ} {ρ : {ρ : ℂ // IsNontrivialZetaZero ρ}}
    (J : AlignedOfflinePrimeJunction T ρ) :
    J.leftCell ≠ J.rightCell ∧
      crosswalkPrimeGap J.primeIndex J.leftCell =
        crosswalkPrimeGap J.primeIndex J.rightCell ∧
      crosswalkTransition J.primeIndex J.leftCell =
        crosswalkTransition J.primeIndex J.rightCell ∧
      crosswalkPatternBlock J.primeIndex J.leftCell =
        crosswalkPatternBlock J.primeIndex J.rightCell ∧
      crosswalkGrammarWeight J.primeIndex J.leftCell =
        crosswalkGrammarWeight J.primeIndex J.rightCell ∧
      ((∃! c, c ∈ ({0, 2, 4} : Finset ℕ) ∧
          crosswalkPrimeGap J.primeIndex J.leftCell % 6 = c) ↔
        (∃! c, c ∈ ({0, 2, 4} : Finset ℕ) ∧
          crosswalkPrimeGap J.primeIndex J.rightCell % 6 = c)) ∧
      crosswalkRefinementEntry J.primeIndex J.leftCell
        ≠ crosswalkRefinementEntry J.primeIndex J.rightCell := by
  exact reflected_pair_cells_same_labels_different_entries
    (a := J.leftCell) (b := J.rightCell)
    (hrow := J.cell_rows_distinct)
    (hcol := rfl)
    (ha := J.leftCell_member)
    (hb := J.rightCell_member)
    (hdef := by simpa [leftCell] using J.defect)

/-! ## 3. Rigidité première exercée au même indice -/

theorem active_prime_grammar_rigid
    {T : ℝ} {ρ : {ρ : ℂ // IsNontrivialZetaZero ρ}}
    (J : AlignedOfflinePrimeJunction T ρ) :
    GrammarRigid J.activeGrammar.full.core.prime.block :=
  J.activeGrammar.full.core.prime.has_rigidity

theorem active_prime_gap_ne_zero
    {T : ℝ} {ρ : {ρ : ℂ // IsNontrivialZetaZero ρ}}
    (J : AlignedOfflinePrimeJunction T ρ) :
    J.activeGrammar.full.core.primeGap J.activeColumn ≠ 0 :=
  J.activeGrammar.full.core.primeGap_ne_zero J.activeColumn

theorem active_prime_class_projection
    {T : ℝ} {ρ : {ρ : ℂ // IsNontrivialZetaZero ρ}}
    (J : AlignedOfflinePrimeJunction T ρ) :
    (J.activeGrammar.full.core.primeGap J.activeColumn % 6 = 0 ↔
        blockState J.activeGrammar.full.core.prime.block (J.activeColumn.1 + 1)
          = blockState J.activeGrammar.full.core.prime.block J.activeColumn.1) ∧
    (J.activeGrammar.full.core.primeGap J.activeColumn % 6 = 2 ↔
        (blockState J.activeGrammar.full.core.prime.block J.activeColumn.1 = 5 ∧
          blockState J.activeGrammar.full.core.prime.block (J.activeColumn.1 + 1) = 1)) ∧
    (J.activeGrammar.full.core.primeGap J.activeColumn % 6 = 4 ↔
        (blockState J.activeGrammar.full.core.prime.block J.activeColumn.1 = 1 ∧
          blockState J.activeGrammar.full.core.prime.block (J.activeColumn.1 + 1) = 5)) :=
  J.activeGrammar.full.core.prime_class_projection J.activeColumn

theorem active_pattern_family_links
    {T : ℝ} {ρ : {ρ : ℂ // IsNontrivialZetaZero ρ}}
    (J : AlignedOfflinePrimeJunction T ρ) :
    J.activeGrammar.full.core.primePattern.gap J.activeColumn
        = J.activeGrammar.full.core.primeGap J.activeColumn ∧
    J.activeGrammar.full.core.primePattern.relation J.activeColumn
        = J.activeGrammar.full.core.primeTransition J.activeColumn ∧
    J.activeGrammar.full.core.primeFamily J.activeColumn
        = J.activeGrammar.full.core.primeGap J.activeColumn % 6 := by
  exact ⟨
    J.activeGrammar.full.core.pattern_gap_eq J.activeColumn,
    J.activeGrammar.full.core.pattern_transition_eq J.activeColumn,
    J.activeGrammar.full.core.family_eq_gap_class J.activeColumn
  ⟩

theorem active_transition_is_one_of_four
    {T : ℝ} {ρ : {ρ : ℂ // IsNontrivialZetaZero ρ}}
    (J : AlignedOfflinePrimeJunction T ρ) :
    J.activeGrammar.full.core.primeTransition J.activeColumn = Transform6.tau11 ∨
    J.activeGrammar.full.core.primeTransition J.activeColumn = Transform6.tau15 ∨
    J.activeGrammar.full.core.primeTransition J.activeColumn = Transform6.tau51 ∨
    J.activeGrammar.full.core.primeTransition J.activeColumn = Transform6.tau55 :=
  J.activeGrammar.full.only_four_transitions J.activeColumn

/-- Même défaut, même `n`, même colonne : famille `0` masque le défaut pondéré ; famille
`2/4` le conserve exactement dans `grammarVoiceStep`. -/
theorem active_defect_weight_dichotomy
    {T : ℝ} {ρ : {ρ : ℂ // IsNontrivialZetaZero ρ}}
    (J : AlignedOfflinePrimeJunction T ρ) :
    (gnat J.primeIndex % 6 = 0 ∧ grammarWeight J.primeIndex 0 = 0) ∨
      ((gnat J.primeIndex % 6 = 2 ∨ gnat J.primeIndex % 6 = 4) ∧
        grammarWeight J.primeIndex 0 ≠ 0 ∧
        grammarVoiceStep ρ J.primeIndex 0
          ≠ grammarVoiceStep (reflectConjZero ρ) J.primeIndex 0) := by
  have hfamily :
      gnat J.primeIndex % 6 = 0 ∨ gnat J.primeIndex % 6 = 2 ∨
        gnat J.primeIndex % 6 = 4 :=
    gap_mod6_exhaustive (by have h := J.primeIndex_ge_two; omega : 1 ≤ J.primeIndex)
  have hweight :
      grammarWeight J.primeIndex 0
        = (if gnat J.primeIndex % 6 = 4 then (1 : ℤ) else 0)
          - (if gnat J.primeIndex % 6 = 2 then (1 : ℤ) else 0) := by
    simpa using grammarWeight_eq_family_signed J.primeIndex 0
      (by simpa using J.primeIndex_ge_two)
  rcases hfamily with h0 | h2 | h4
  · left
    refine ⟨h0, ?_⟩
    rw [hweight, h0]
    norm_num
  · right
    have hw : grammarWeight J.primeIndex 0 ≠ 0 := by
      rw [hweight, h2]
      norm_num
    refine ⟨Or.inl h2, hw, ?_⟩
    exact (rowContributionDefect_grammarVoiceStep_iff_of_weight_ne_zero
      ρ (reflectConjZero ρ) J.primeIndex 0 hw).2 J.defect
  · right
    have hw : grammarWeight J.primeIndex 0 ≠ 0 := by
      rw [hweight, h4]
      norm_num
    refine ⟨Or.inr h4, hw, ?_⟩
    exact (rowContributionDefect_grammarVoiceStep_iff_of_weight_ne_zero
      ρ (reflectConjZero ρ) J.primeIndex 0 hw).2 J.defect

/-! ## 4. `M^Z=M` et les deux directions zéro↔premiers sur le même objet -/

theorem active_MZ_eq_M
    {T : ℝ} {ρ : {ρ : ℂ // IsNontrivialZetaZero ρ}}
    (J : AlignedOfflinePrimeJunction T ρ) :
    completeGrammarBlockOf zerosPrimeCount zerosPrimePosition zerosPrimeGap J.primeIndex 1
      = J.activeGrammar.full.core.prime.block :=
  J.activeGrammar.MZ_eq_M

theorem active_zero_source_encoding_eq_M
    {T : ℝ} {ρ : {ρ : ℂ // IsNontrivialZetaZero ρ}}
    (J : AlignedOfflinePrimeJunction T ρ) :
    encodeZeroGrammar canonicalZetaZeroSource J.primeIndex 1
      = J.activeGrammar.full.core.prime.block :=
  J.activeGrammar.zero_source_encoding_eq_M

theorem active_primes_determine_exact_zero_source
    {T : ℝ} {ρ : {ρ : ℂ // IsNontrivialZetaZero ρ}}
    (J : AlignedOfflinePrimeJunction T ρ)
    (F : ℂ → ℂ) (hF : IsPrimeDeterminedZetaContinuation F) :
    primeDeterminedZeroSource F = canonicalZetaZeroSource :=
  J.activeGrammar.primes_determine_zero_source F hF

/-- Le gap de hauteur nul et le gap premier non nul sont simultanément présents dans le même
AO/AP ; aucune égalité entre ces deux champs n'est introduite. -/
theorem active_zero_height_gap_and_prime_gap_coexist
    {T : ℝ} {ρ : {ρ : ℂ // IsNontrivialZetaZero ρ}}
    (J : AlignedOfflinePrimeJunction T ρ) :
    (∃ g ∈ J.activeGrammar.full.core.zeroGaps, g = 0) ∧
      J.activeGrammar.full.core.primeGap J.activeColumn ≠ 0 := by
  refine ⟨?_, J.active_prime_gap_ne_zero⟩
  exact J.activeGrammar.full.offline_forces_zero_gap
    ⟨ρ, J.member, J.offline⟩

/-- L'indice du gap de hauteur et la colonne première sont simultanément disponibles, mais
aucun théorème ne les identifie. -/
theorem zero_gap_position_and_prime_defect_column_coexist
    {T : ℝ} {ρ : {ρ : ℂ // IsNontrivialZetaZero ρ}}
    (J : AlignedOfflinePrimeJunction T ρ) :
    (∃ i : ℕ, orderedInternalGapWithNext T i = some 0) ∧
      RowContributionDefect ρ (reflectConjZero ρ) J.primeIndex 0 := by
  exact ⟨
    exists_position_with_zero_internal_gap_of_off_critical_line T
      ⟨ρ, J.member, J.offline⟩,
    J.defect
  ⟩

/-! ## 5. Pont collectif exact et défaut individuel simultanés -/

theorem active_total_column_bridge
    {T : ℝ} {ρ : {ρ : ℂ // IsNontrivialZetaZero ρ}}
    (J : AlignedOfflinePrimeJunction T ρ) :
    (∑' τ : {ρ : ℂ // IsNontrivialZetaZero ρ},
        zeroPrimeStepContribution τ J.primeIndex 0)
      =
    (smoothedVonMangoldtSum ((p (J.primeIndex + 1) : ℕ) : ℝ)
        - smoothedZeroBackground ((p (J.primeIndex + 1) : ℕ) : ℝ))
      -
    (smoothedVonMangoldtSum ((p J.primeIndex : ℕ) : ℝ)
        - smoothedZeroBackground ((p J.primeIndex : ℕ) : ℝ)) := by
  simpa [activeColumn] using
    J.activeGrammar.full.core.totalColumnBridge J.activeColumn

theorem individual_defect_and_collective_prime_bridge_coexist
    {T : ℝ} {ρ : {ρ : ℂ // IsNontrivialZetaZero ρ}}
    (J : AlignedOfflinePrimeJunction T ρ) :
    RowContributionDefect ρ (reflectConjZero ρ) J.primeIndex 0 ∧
    ((∑' τ : {ρ : ℂ // IsNontrivialZetaZero ρ},
        zeroPrimeStepContribution τ J.primeIndex 0)
      =
    (smoothedVonMangoldtSum ((p (J.primeIndex + 1) : ℕ) : ℝ)
        - smoothedZeroBackground ((p (J.primeIndex + 1) : ℕ) : ℝ))
      -
    (smoothedVonMangoldtSum ((p J.primeIndex : ℕ) : ℝ)
        - smoothedZeroBackground ((p J.primeIndex : ℕ) : ℝ))) :=
  ⟨J.defect, J.active_total_column_bridge⟩

/-- La projection finie existante reste exactement invariante par échange des deux lignes. -/
theorem active_finite_collective_projection_row_swap_invariant
    {T : ℝ} {ρ : {ρ : ℂ // IsNontrivialZetaZero ρ}}
    (J : AlignedOfflinePrimeJunction T ρ) :
    (∑ τ ∈ heightConstellation T,
        zeroPrimeStepContribution (Equiv.swap ρ (reflectConjZero ρ) τ)
          J.primeIndex 0)
      =
    ∑ τ ∈ heightConstellation T,
      zeroPrimeStepContribution τ J.primeIndex 0 := by
  have hρheight : ρ ∈ heightConstellation T :=
    positiveRepresentatives_mem_heightConstellation J.member
  have hσheight : reflectConjZero ρ ∈ heightConstellation T :=
    reflectConjZero_mem_heightConstellation.mpr hρheight
  exact collective_column_projection_row_swap_invariant
    T J.primeIndex 0 hρheight hσheight

/-! ## 6. Faux raccourcis éliminés -/

/-- Les labels premiers ne peuvent pas être promus en unicité d'entrée individuelle. -/
theorem naive_prime_label_entry_uniqueness_is_impossible_under_offline
    {T : ℝ} {ρ : {ρ : ℂ // IsNontrivialZetaZero ρ}}
    (J : AlignedOfflinePrimeJunction T ρ) :
    ¬ PrimeSideLabelledEntryUniqueness := by
  intro huniq
  have hdef :
      RowContributionDefect (crosswalkMember J.leftCell) (crosswalkMember J.rightCell)
        J.primeIndex J.leftCell.column := by
    rw [J.leftCell_member, J.rightCell_member]
    simpa [leftCell] using J.defect
  exact primeSideLabelledEntryUniqueness_refutes_row_rigidity
    huniq J.leftCell J.rightCell rfl hdef

/-- Tout placement injectif de la vraie constellation doit distinguer la paire réfléchie et ne
peut donc pas être déterminé par la hauteur seule. -/
theorem injective_placement_cannot_be_height_only
    {T : ℝ} {ρ : {ρ : ℂ // IsNontrivialZetaZero ρ}}
    (J : AlignedOfflinePrimeJunction T ρ)
    {α : Type*} (Φ : {ρ : ℂ // IsNontrivialZetaZero ρ} → α)
    (hinj : Set.InjOn Φ
      (heightConstellation T : Set {ρ : ℂ // IsNontrivialZetaZero ρ})) :
    ¬ HeightDetermined Φ := by
  exact not_heightDetermined_of_injOn_of_off_critical_line T Φ hinj
    ⟨ρ, positiveRepresentatives_mem_heightConstellation J.member, J.offline⟩

/-- Une égalité du rapport réfléchi à deux premiers distincts est fausse sous le témoin hors
ligne, car elle forcerait déjà la ligne critique. -/
theorem reflected_pair_ratio_recurrence_fails_at_distinct_primes
    {T : ℝ} {ρ : {ρ : ℂ // IsNontrivialZetaZero ρ}}
    (J : AlignedOfflinePrimeJunction T ρ)
    {m n : ℕ} (hmn : m ≠ n) :
    reflectedPairRatio ρ (p m : ℝ) ≠ reflectedPairRatio ρ (p n : ℝ) := by
  intro hratio
  exact J.offline
    (reflectedPairRatio_eq_at_distinct_primes_forces_critical_line hmn hratio)

/-- La fidélité arithmétique à deux échelles premières sépare les deux membres hors ligne ;
elle ne les identifie pas. -/
theorem two_prime_scale_character_faithfulness_separates_reflected_pair
    {T : ℝ} {ρ : {ρ : ℂ // IsNontrivialZetaZero ρ}}
    (J : AlignedOfflinePrimeJunction T ρ)
    {m n : ℕ} (hmn : m ≠ n) :
    ¬ (
      voiceScaleCharacter
          ((reflectConjZero ρ : {ρ : ℂ // IsNontrivialZetaZero ρ}) : ℂ)
          (Real.log (p m))
        = voiceScaleCharacter (ρ : ℂ) (Real.log (p m))
      ∧
      voiceScaleCharacter
          ((reflectConjZero ρ : {ρ : ℂ // IsNontrivialZetaZero ρ}) : ℂ)
          (Real.log (p n))
        = voiceScaleCharacter (ρ : ℂ) (Real.log (p n))
    ) := by
  intro h
  have hpne : p m ≠ p n := by
    intro hp
    exact hmn (p_strictMono.injective hp)
  have heq :
      ((reflectConjZero ρ : {ρ : ℂ // IsNontrivialZetaZero ρ}) : ℂ) = (ρ : ℂ) :=
    voiceScaleCharacter_two_prime_scales_injective
      (p_prime m) (p_prime n) hpne h.1 h.2
  exact (reflectConjZero_ne_self_iff.mpr J.offline) (Subtype.ext heq)

/-! ## 7. Toute la fenêtre AP reste rigide autour de la colonne défaillante -/

theorem window_all_transitions_are_canonical
    {T : ℝ} {ρ : {ρ : ℂ // IsNontrivialZetaZero ρ}}
    (J : AlignedOfflinePrimeJunction T ρ) (K : ℕ) :
    ∀ i : Fin (K + 1),
      (J.windowGrammar K).full.core.primeTransition i = Transform6.tau11 ∨
      (J.windowGrammar K).full.core.primeTransition i = Transform6.tau15 ∨
      (J.windowGrammar K).full.core.primeTransition i = Transform6.tau51 ∨
      (J.windowGrammar K).full.core.primeTransition i = Transform6.tau55 := by
  intro i
  exact (J.windowGrammar K).full.only_four_transitions i

/-- Méta-pattern fini exercé à chaque colonne de toute extension. -/
theorem window_finite_metapattern
    {T : ℝ} {ρ : {ρ : ℂ // IsNontrivialZetaZero ρ}}
    (J : AlignedOfflinePrimeJunction T ρ) (K : ℕ) (i : Fin (K + 1)) :
    ((p (J.primeIndex + i.1) % 6 = 1 ∨ p (J.primeIndex + i.1) % 6 = 5) ∧
      (p (J.primeIndex + i.1 + 1) % 6 = 1 ∨
        p (J.primeIndex + i.1 + 1) % 6 = 5)) ∧
    (gnat (J.primeIndex + i.1) % 6 = 0 ∨
      gnat (J.primeIndex + i.1) % 6 = 2 ∨
      gnat (J.primeIndex + i.1) % 6 = 4) ∧
    ((gnat (J.primeIndex + i.1) % 6 = 0 ↔
        p (J.primeIndex + i.1 + 1) % 6 = p (J.primeIndex + i.1) % 6) ∧
      (gnat (J.primeIndex + i.1) % 6 = 2 ↔
        (p (J.primeIndex + i.1) % 6 = 5 ∧
          p (J.primeIndex + i.1 + 1) % 6 = 1)) ∧
      (gnat (J.primeIndex + i.1) % 6 = 4 ↔
        (p (J.primeIndex + i.1) % 6 = 1 ∧
          p (J.primeIndex + i.1 + 1) % 6 = 5))) :=
  (J.windowGrammar K).full.has_finite_metapattern i

/-- Occurrences réelles et ordre strict sur toute extension. -/
theorem window_occurrences_are_real_and_ordered
    {T : ℝ} {ρ : {ρ : ℂ // IsNontrivialZetaZero ρ}}
    (J : AlignedOfflinePrimeJunction T ρ) (K : ℕ) :
    (∀ i : Fin (K + 1),
      Nat.Prime ((J.windowGrammar K).full.core.primePattern.position i)) ∧
    (∀ i j : Fin (K + 1), i.1 < j.1 →
      (J.windowGrammar K).full.core.primePattern.position i
        < (J.windowGrammar K).full.core.primePattern.position j) := by
  exact ⟨
    (J.windowGrammar K).full.block_occurrences_prime,
    (J.windowGrammar K).full.block_order_strict
  ⟩

/-- Bord et déséquilibre de familles exacts sur toute extension. -/
theorem window_boundary_rigidity
    {T : ℝ} {ρ : {ρ : ℂ // IsNontrivialZetaZero ρ}}
    (J : AlignedOfflinePrimeJunction T ρ) (K : ℕ) :
    blockExitState J.primeIndex (K + 1)
        = blockEntryState (J.primeIndex + (K + 1)) ∧
    ((changeCount 4 J.primeIndex (K + 1) : ℤ)
        - (changeCount 2 J.primeIndex (K + 1) : ℤ)
      = stateWeight (blockExitState J.primeIndex (K + 1))
        - stateWeight (blockEntryState J.primeIndex)) ∧
    |(changeCount 4 J.primeIndex (K + 1) : ℤ)
        - (changeCount 2 J.primeIndex (K + 1) : ℤ)| ≤ 1 := by
  exact ⟨
    (J.windowGrammar K).full.adjacent_boundary,
    (J.windowGrammar K).full.family_boundary_law,
    (J.windowGrammar K).full.family_imbalance_le_one
  ⟩

/-- Rang et champ `θ` exacts à chaque colonne. -/
theorem window_rank_theta_rigidity
    {T : ℝ} {ρ : {ρ : ℂ // IsNontrivialZetaZero ρ}}
    (J : AlignedOfflinePrimeJunction T ρ) (K : ℕ) :
    (∀ i : Fin (K + 1),
      (J.windowGrammar K).full.core.prime.block.globalDensity i
        = J.primeIndex + i.1 + 1) ∧
    (∀ i : Fin (K + 1),
      (J.windowGrammar K).full.core.prime.block.globalDensityTheta i
        = θm (J.primeIndex + i.1)) := by
  exact ⟨
    (J.windowGrammar K).full.rank_density_exact,
    (J.windowGrammar K).full.theta_density_exact
  ⟩

/-- Successions ordonnées `M^Z=M` exactes sur toute extension. -/
theorem window_ordered_successions_transport
    {T : ℝ} {ρ : {ρ : ℂ // IsNontrivialZetaZero ρ}}
    (J : AlignedOfflinePrimeJunction T ρ) (K : ℕ) :
    transitionSuccession zerosPrimePosition J.primeIndex (K + 1)
        = transitionSuccession p J.primeIndex (K + 1) ∧
    familySuccession zerosPrimeGap J.primeIndex (K + 1)
        = familySuccession gnat J.primeIndex (K + 1) ∧
    (∀ w : ℕ,
      patternSuccession zerosPrimePosition zerosPrimeGap J.primeIndex (K + 1) w
        = patternSuccession p gnat J.primeIndex (K + 1) w) := by
  exact ⟨
    (J.windowGrammar K).full.reconstructed_transition_succession,
    (J.windowGrammar K).full.reconstructed_family_succession,
    (J.windowGrammar K).full.reconstructed_pattern_succession
  ⟩

/-- Occurrences de patterns/familles/transitions transportées sans perte. -/
theorem window_occurrence_transport
    {T : ℝ} {ρ : {ρ : ℂ // IsNontrivialZetaZero ρ}}
    (J : AlignedOfflinePrimeJunction T ρ) (K : ℕ) :
    (∀ (w : ℕ) (S : PatternShape w),
      patternOccurrenceSet zerosPrimePosition zerosPrimeGap w S
        = patternOccurrenceSet p gnat w S) ∧
    (∀ (w : ℕ) (f : Fin w → ℕ),
      familyOccurrenceSet zerosPrimeGap w f = familyOccurrenceSet gnat w f) ∧
    (∀ (w : ℕ) (L : List Transform6),
      transitionOccurrenceSet zerosPrimePosition w L = transitionOccurrenceSet p w L) := by
  exact ⟨
    (J.windowGrammar K).full.pattern_occurrence_transport,
    (J.windowGrammar K).full.family_occurrence_transport,
    (J.windowGrammar K).full.transition_occurrence_transport
  ⟩

/-- Transport universel de toute construction déterministe count/position/gap. -/
theorem window_universal_MZ_transport
    {T : ℝ} {ρ : {ρ : ℂ // IsNontrivialZetaZero ρ}}
    (J : AlignedOfflinePrimeJunction T ρ) (K : ℕ)
    {α : Type}
    (F : (ℕ → ℕ) → (ℕ → ℕ) → (ℕ → ℕ) → α) :
    F zerosPrimeCount zerosPrimePosition zerosPrimeGap = F piCount p gnat :=
  (J.windowGrammar K).any_count_position_gap_object_eq F

/-! ## 8. Certificat synthétique -/

structure JunctionExhaustionCertificate
    {T : ℝ} {ρ : {ρ : ℂ // IsNontrivialZetaZero ρ}}
    (J : AlignedOfflinePrimeJunction T ρ) : Prop where
  table_defect :
    J.activeGrammar.full.core.tableEntry J.rowIndex J.activeColumn
      ≠ J.activeGrammar.full.core.tableEntry J.reflectedRowIndex J.activeColumn
  prime_gap_nonzero :
    J.activeGrammar.full.core.primeGap J.activeColumn ≠ 0
  zero_height_gap :
    ∃ g ∈ J.activeGrammar.full.core.zeroGaps, g = 0
  mz_eq_m :
    completeGrammarBlockOf zerosPrimeCount zerosPrimePosition zerosPrimeGap J.primeIndex 1
      = J.activeGrammar.full.core.prime.block
  source_encodes_m :
    encodeZeroGrammar canonicalZetaZeroSource J.primeIndex 1
      = J.activeGrammar.full.core.prime.block
  source_roundtrip :
    ∀ (F : ℂ → ℂ), IsPrimeDeterminedZetaContinuation F →
      primeDeterminedZeroSource F = canonicalZetaZeroSource
  weight_dichotomy :
    (gnat J.primeIndex % 6 = 0 ∧ grammarWeight J.primeIndex 0 = 0) ∨
      ((gnat J.primeIndex % 6 = 2 ∨ gnat J.primeIndex % 6 = 4) ∧
        grammarWeight J.primeIndex 0 ≠ 0 ∧
        grammarVoiceStep ρ J.primeIndex 0
          ≠ grammarVoiceStep (reflectConjZero ρ) J.primeIndex 0)
  total_bridge :
    (∑' τ : {ρ : ℂ // IsNontrivialZetaZero ρ},
        zeroPrimeStepContribution τ J.primeIndex 0)
      =
    (smoothedVonMangoldtSum ((p (J.primeIndex + 1) : ℕ) : ℝ)
        - smoothedZeroBackground ((p (J.primeIndex + 1) : ℕ) : ℝ))
      -
    (smoothedVonMangoldtSum ((p J.primeIndex : ℕ) : ℝ)
        - smoothedZeroBackground ((p J.primeIndex : ℕ) : ℝ))
  finite_collective_swap_blind :
    (∑ τ ∈ heightConstellation T,
        zeroPrimeStepContribution (Equiv.swap ρ (reflectConjZero ρ) τ)
          J.primeIndex 0)
      =
    ∑ τ ∈ heightConstellation T,
      zeroPrimeStepContribution τ J.primeIndex 0
  naive_label_uniqueness_rejected : ¬ PrimeSideLabelledEntryUniqueness

theorem certify_compiled_junction_exhaustion
    {T : ℝ} {ρ : {ρ : ℂ // IsNontrivialZetaZero ρ}}
    (J : AlignedOfflinePrimeJunction T ρ) :
    JunctionExhaustionCertificate J := by
  refine {
    table_defect := J.active_table_entries_differ
    prime_gap_nonzero := J.active_prime_gap_ne_zero
    zero_height_gap := ?_
    mz_eq_m := J.active_MZ_eq_M
    source_encodes_m := J.active_zero_source_encoding_eq_M
    source_roundtrip := ?_
    weight_dichotomy := J.active_defect_weight_dichotomy
    total_bridge := J.active_total_column_bridge
    finite_collective_swap_blind := J.active_finite_collective_projection_row_swap_invariant
    naive_label_uniqueness_rejected :=
      J.naive_prime_label_entry_uniqueness_is_impossible_under_offline
  }
  · exact J.activeGrammar.full.offline_forces_zero_gap
      ⟨ρ, J.member, J.offline⟩
  · intro F hF
    exact J.active_primes_determine_exact_zero_source F hF

/-!
## Conclusion de couverture

Le certificat établit simultanément sur les vrais objets : défaut individuel, rigidité première,
`M^Z=M`, source exacte des zéros, gap de hauteur nul, gap premier non nul et pont collectif.
Il établit aussi deux obstructions : les labels de colonne ne déterminent pas la ligne, et les
projections collectives existantes sont invariantes par échange de lignes.

Trois propriétés ne peuvent donc pas être réintroduites sous un autre nom :

* `gap de hauteur = gap premier` : aucune telle égalité n'est démontrée ;
* `mêmes labels premiers -> même entrée` : réfuté par le corpus ;
* invariance/récurrence du rapport réfléchi : l'égalité à deux premiers distincts force déjà la
  ligne critique.

Le corpus ne contient donc toujours pas, après cette composition, de contrainte première
row-sensitive incompatible avec la paire réfléchie. Ceci est un résultat de couverture du
corpus, pas un nouvel axiome, pas une preuve d'impossibilité mathématique et pas la déclaration
d'une nouvelle loi plus faible que RH.
-/

#print axioms RhGap.alignedOfflinePrimeJunction_exists
#print axioms RhGap.AlignedOfflinePrimeJunction.active_table_entries_differ
#print axioms RhGap.AlignedOfflinePrimeJunction.same_column_same_prime_labels_different_entries
#print axioms RhGap.AlignedOfflinePrimeJunction.active_prime_class_projection
#print axioms RhGap.AlignedOfflinePrimeJunction.active_defect_weight_dichotomy
#print axioms RhGap.AlignedOfflinePrimeJunction.active_MZ_eq_M
#print axioms RhGap.AlignedOfflinePrimeJunction.active_total_column_bridge
#print axioms RhGap.AlignedOfflinePrimeJunction.active_finite_collective_projection_row_swap_invariant
#print axioms RhGap.AlignedOfflinePrimeJunction.naive_prime_label_entry_uniqueness_is_impossible_under_offline
#print axioms RhGap.AlignedOfflinePrimeJunction.reflected_pair_ratio_recurrence_fails_at_distinct_primes
#print axioms RhGap.AlignedOfflinePrimeJunction.two_prime_scale_character_faithfulness_separates_reflected_pair
#print axioms RhGap.AlignedOfflinePrimeJunction.window_universal_MZ_transport
#print axioms RhGap.AlignedOfflinePrimeJunction.certify_compiled_junction_exhaustion

end AlignedOfflinePrimeJunction

end RhGap
