/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

/-
Copyright (c) 2026 csim-cognitive-labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: csim-cognitive-labs, OpenAI
-/
import RhGapCriterion.Round26BASemanticPassageRaccord
import RhGapCriterion.Round26B4ConstellationGapPattern
import RhGapCriterion.Round26B4OrderedGapPositionInterface

/-!
# Tour 10BA — chaîne sémantique complète et audit anti-circularité

Ce module formalise la chaîne A+B+C+D avec la correction de couverture : lorsqu'un
intrus produit un gap nul au rang `z`, on construit la fenêtre locale de DEUX membres
(`K=1`) commençant exactement à `z`. Son unique passage est donc confronté à une unique
place première.

A : toute place première progresse et porte la grammaire rigide.
B : R1–R10 couvrent explicitement `K+1` membres, `K` passages et `K` places.
D : un membre hors ligne force un passage successif de gap nul.
C-directe : tous les gaps zéro progressent.

Résultat anti-circularité : C-directe est exactement la ligne critique locale. Elle est
interdite comme prémisse. La seule fermeture admissible passe par une propriété `P`
prime-side indépendante, forcée à une place et réfutée par le gap nul du même passage.
-/

noncomputable section

open Complex Finset BigOperators

namespace RhGap

/-- R11 sous sa forme directe : chaque vrai gap successif de la constellation progresse. -/
def PassageProgressionTransfer (T : ℝ) : Prop :=
  ∀ g ∈ constellationGaps T, 0 < g

/-- D sous forme indexée forte : l'intrus produit une entrée précise de `constellationGaps`
qui vaut exactement zéro. -/
theorem offline_produces_indexed_zero_gap
    (T : ℝ) (hoff : ∃ ρ ∈ positiveRepresentatives T, (ρ : ℂ).re ≠ 1 / 2) :
    ∃ z : ℕ, ∃ hz : z < (constellationGaps T).length,
      (constellationGaps T)[z]'hz = 0 := by
  obtain ⟨g, hgmem, hgzero⟩ := exists_zero_gap_of_off_critical_line T hoff
  obtain ⟨z, hz, hzg⟩ := List.mem_iff_getElem.mp hgmem
  refine ⟨z, hz, ?_⟩
  rw [hzg, hgzero]

/-- La même collision sous la vue positionnelle `orderedInternalGapWithNext`. -/
theorem offline_produces_degenerate_successive_passage
    (T : ℝ) (hoff : ∃ ρ ∈ positiveRepresentatives T, (ρ : ℂ).re ≠ 1 / 2) :
    ∃ z : ℕ, orderedInternalGapWithNext T z = some 0 :=
  exists_position_with_zero_internal_gap_of_off_critical_line T hoff

/-- Un indice réel de gap possède nécessairement les deux membres nécessaires à la fenêtre
locale `K=1`. -/
theorem zero_gap_index_has_two_member_window
    (T : ℝ) {z : ℕ} (hz : z < (constellationGaps T).length) :
    z + (1 + 1) ≤ (positiveRepresentatives T).card := by
  have hlen := constellationGaps_length T
  omega

/-- C-directe est exactement la ligne critique sur la constellation positive. -/
theorem passageProgressionTransfer_iff_critical_line (T : ℝ) :
    PassageProgressionTransfer T ↔
      ∀ ρ ∈ positiveRepresentatives T, (ρ : ℂ).re = 1 / 2 := by
  unfold PassageProgressionTransfer
  exact constellation_gaps_pos_iff_critical_line T
    (fun ρ _ => isNontrivialZetaZero_re_mem_Ioo ρ.property)

/-- Une hypothèse hors ligne réfute donc C-directe/R11 immédiatement. -/
theorem offline_refutes_passageProgressionTransfer
    (T : ℝ) (hoff : ∃ ρ ∈ positiveRepresentatives T, (ρ : ℂ).re ≠ 1 / 2) :
    ¬ PassageProgressionTransfer T := by
  intro htransfer
  have hline := (passageProgressionTransfer_iff_critical_line T).mp htransfer
  obtain ⟨ρ, hρ, hoffρ⟩ := hoff
  exact hoffρ (hline ρ hρ)

/-- R1–R10 restent constructibles dans une fenêtre locale qui CONTIENT le passage nul.
Ceci certifie que les dix rigidités structurelles ne ferment pas seules la contradiction. -/
theorem offline_R1_R10_local_snapshot
    (T : ℝ) (n : ℕ) (hn : 2 ≤ n)
    (hoff : ∃ ρ ∈ positiveRepresentatives T, (ρ : ℂ).re ≠ 1 / 2) :
    ∃ z : ℕ, ∃ hfull : z + (1 + 1) ≤ (positiveRepresentatives T).card,
      Nonempty (SemanticStructuralRaccord T z n 1) ∧
      orderedInternalGapWithNext T z = some 0 := by
  obtain ⟨z, hz, hzero⟩ := offline_produces_indexed_zero_gap T hoff
  have hfull := zero_gap_index_has_two_member_window T hz
  have hpos := constellationGaps_getElem_eq_orderedInternalGapWithNext T z hz
  refine ⟨z, hfull, ⟨canonicalSemanticStructuralRaccord T z n 1 hfull hn⟩, ?_⟩
  rw [hpos, hzero]

/-- État A+B+D au même passage local : sous hypothèse hors ligne on peut choisir une fenêtre
`K=1` dont l'unique passage zéro est nul tandis que l'unique place première attribuée est
strictement progressive. Aucune propriété n'est encore transférée entre les valeurs. -/
theorem semantic_chain_A_B_D_without_C
    (T : ℝ) (n : ℕ) (hn : 2 ≤ n)
    (hoff : ∃ ρ ∈ positiveRepresentatives T, (ρ : ℂ).re ≠ 1 / 2) :
    ∃ z : ℕ, ∃ hfull : z + (1 + 1) ≤ (positiveRepresentatives T).card,
      let R := canonicalSemanticStructuralRaccord T z n 1 hfull hn
      (0 < R.coupled.full.core.primeGap (R.placeOfPassage ⟨0, by omega⟩)) ∧
      orderedInternalGapWithNext T z = some 0 := by
  obtain ⟨z, hz, hzero⟩ := offline_produces_indexed_zero_gap T hoff
  have hfull := zero_gap_index_has_two_member_window T hz
  have hpos := constellationGaps_getElem_eq_orderedInternalGapWithNext T z hz
  refine ⟨z, hfull, ?_, ?_⟩
  · exact (canonicalSemanticStructuralRaccord T z n 1 hfull hn).prime_place_progresses
      ⟨0, by omega⟩
  · rw [hpos, hzero]

/-- Objet de classification logique : ajouter C-directe à R1–R10 ferme l'intrus, mais le
champ ajouté est de force cible et n'est jamais une prémisse admissible. -/
structure SemanticTerminalRaccord (T : ℝ) (z n K : ℕ)
    extends SemanticStructuralRaccord T z n K where
  r11_progression_transfer : PassageProgressionTransfer T

/-- A+B+C+D — avec C-directe, un intrus est impossible. -/
theorem SemanticTerminalRaccord.excludes_offline
    {T : ℝ} {z n K : ℕ} (R : SemanticTerminalRaccord T z n K) :
    ¬ ∃ ρ ∈ positiveRepresentatives T, (ρ : ℂ).re ≠ 1 / 2 := by
  intro hoff
  exact offline_refutes_passageProgressionTransfer T hoff R.r11_progression_transfer

/-- Audit anti-circularité explicite. -/
theorem r11_is_exactly_local_critical_line (T : ℝ) :
    PassageProgressionTransfer T ↔
      ∀ ρ ∈ positiveRepresentatives T, (ρ : ℂ).re = 1 / 2 :=
  passageProgressionTransfer_iff_critical_line T

/-- Interface LOCALE d'une loi indépendante de passage.

`property` est volontairement indexée par les places de la fenêtre. Le type seul ne peut
certifier la provenance « prime-only » de la définition concrète : toute future instance doit
faire l'objet d'un audit de dépendances montrant que `property` et `prime_forces` sont dérivés
exclusivement de l'histoire première et ne cachent ni R11 ni `Re=1/2`. -/
structure IndependentPassageRigidity
    {T : ℝ} {z n K : ℕ} (R : SemanticStructuralRaccord T z n K) where
  property : Fin K → Prop
  prime_forces : ∀ i : Fin K, property i
  zero_gap_forbids : ∀ i : Fin K,
    orderedInternalGapWithNext T (z + i.1) = some 0 → ¬ property i

/-- Une loi indépendante locale ferme immédiatement le passage nul au même rang. -/
theorem IndependentPassageRigidity.contradicts_zero_gap
    {T : ℝ} {z n K : ℕ} {R : SemanticStructuralRaccord T z n K}
    (L : IndependentPassageRigidity R) (i : Fin K)
    (hzero : orderedInternalGapWithNext T (z + i.1) = some 0) : False :=
  L.zero_gap_forbids i hzero (L.prime_forces i)

/-- Chaîne terminale NON CIRCULAIRE, sous la forme exacte à instancier : si l'histoire
première fournit une loi indépendante pour toute fenêtre locale `K=1`, alors aucun intrus
ne peut exister. La future preuve doit construire `law`; ce théorème ne la suppose pas sous
un nom équivalent à la positivité des gaps. -/
theorem independent_passage_law_scheme_excludes_offline
    (T : ℝ) (n : ℕ) (hn : 2 ≤ n)
    (law : ∀ (z : ℕ) (hfull : z + (1 + 1) ≤ (positiveRepresentatives T).card),
      IndependentPassageRigidity
        (canonicalSemanticStructuralRaccord T z n 1 hfull hn)) :
    ¬ ∃ ρ ∈ positiveRepresentatives T, (ρ : ℂ).re ≠ 1 / 2 := by
  intro hoff
  obtain ⟨z, hz, hzero⟩ := offline_produces_indexed_zero_gap T hoff
  have hfull := zero_gap_index_has_two_member_window T hz
  have hpos := constellationGaps_getElem_eq_orderedInternalGapWithNext T z hz
  have hzeroPos : orderedInternalGapWithNext T z = some 0 := by
    rw [hpos, hzero]
  let R := canonicalSemanticStructuralRaccord T z n 1 hfull hn
  have L := law z hfull
  have hzero0 : orderedInternalGapWithNext T (z + (⟨0, by omega⟩ : Fin 1).1) = some 0 := by
    simpa using hzeroPos
  exact L.contradicts_zero_gap ⟨0, by omega⟩ hzero0

#print axioms RhGap.offline_produces_indexed_zero_gap
#print axioms RhGap.offline_produces_degenerate_successive_passage
#print axioms RhGap.zero_gap_index_has_two_member_window
#print axioms RhGap.passageProgressionTransfer_iff_critical_line
#print axioms RhGap.offline_R1_R10_local_snapshot
#print axioms RhGap.semantic_chain_A_B_D_without_C
#print axioms RhGap.SemanticTerminalRaccord.excludes_offline
#print axioms RhGap.r11_is_exactly_local_critical_line
#print axioms RhGap.IndependentPassageRigidity.contradicts_zero_gap
#print axioms RhGap.independent_passage_law_scheme_excludes_offline

end RhGap
