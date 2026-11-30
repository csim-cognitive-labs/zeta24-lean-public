/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

/-
Copyright (c) 2026 csim-cognitive-labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: csim-cognitive-labs, OpenAI
-/
import RhGapCriterion.Round27ALocalZeroContext
import RhGapCriterion.Round27HOrderedHeightFiberContiguity

/-!
# Round 27-I — pont exact entre la fibre locale réelle et l'ordre réel des zéros

Ce module ferme la marge laissée après Round27H : les théorèmes de contiguïté sont maintenant
instanciés sur le vrai membre `ρ`, son vrai réfléchi `reflectConjZero ρ`, le vrai
`LocalZeroContext`, et la vraie liste `orderedPositiveRepresentatives T`.

Aucune égalité de rang zéro↔premier n'est introduite. Le seul indice utilisé ici est un indice
dans la liste des zéros ordonnés. Le module est nonterminal et ne contient aucune lecture de
criticité.
-/

open Complex Finset

noncomputable section

namespace RhGap

/-- Témoins des positions réelles de `ρ` et de son réfléchi dans la vue ordonnée positive. -/
structure OrderedPositiveMirrorPairWitness (T : ℝ)
    (ρ : {z : ℂ // IsNontrivialZetaZero z}) where
  zeroIndex : ℕ
  mirrorIndex : ℕ
  zeroIndex_lt : zeroIndex < (orderedPositiveRepresentatives T).length
  mirrorIndex_lt : mirrorIndex < (orderedPositiveRepresentatives T).length
  zeroAt : (orderedPositiveRepresentatives T)[zeroIndex]'zeroIndex_lt = ρ
  mirrorAt :
    (orderedPositiveRepresentatives T)[mirrorIndex]'mirrorIndex_lt = reflectConjZero ρ

/-- Un vrai zéro positif et borné appartient réellement à la vue ordonnée positive. -/
theorem positive_true_zero_mem_orderedPositiveRepresentatives
    {T : ℝ} (ρ : {z : ℂ // IsNontrivialZetaZero z})
    (hpos : 0 < (ρ : ℂ).im) (hT : |(ρ : ℂ).im| < T) :
    ρ ∈ orderedPositiveRepresentatives T := by
  rw [mem_orderedPositiveRepresentatives]
  exact ⟨hpos, hT⟩

/-- Le vrai réfléchi d'un zéro positif et borné appartient à la même vue ordonnée positive. -/
theorem positive_true_mirror_mem_orderedPositiveRepresentatives
    {T : ℝ} (ρ : {z : ℂ // IsNontrivialZetaZero z})
    (hpos : 0 < (ρ : ℂ).im) (hT : |(ρ : ℂ).im| < T) :
    reflectConjZero ρ ∈ orderedPositiveRepresentatives T := by
  rw [mem_orderedPositiveRepresentatives]
  constructor
  · rw [reflectConjZero_im]
    exact hpos
  · rw [reflectConjZero_im]
    exact hT

/-- Les deux vrais membres possèdent donc des positions réelles dans la liste réellement
utilisée par `Round27H`. -/
theorem orderedPositiveMirrorPairWitness_exists
    {T : ℝ} (ρ : {z : ℂ // IsNontrivialZetaZero z})
    (hpos : 0 < (ρ : ℂ).im) (hT : |(ρ : ℂ).im| < T) :
    Nonempty (OrderedPositiveMirrorPairWitness T ρ) := by
  have hρ := positive_true_zero_mem_orderedPositiveRepresentatives ρ hpos hT
  have hm := positive_true_mirror_mem_orderedPositiveRepresentatives ρ hpos hT
  obtain ⟨i, hi, hri⟩ := List.mem_iff_getElem.mp hρ
  obtain ⟨j, hj, hrj⟩ := List.mem_iff_getElem.mp hm
  exact ⟨{
    zeroIndex := i
    mirrorIndex := j
    zeroIndex_lt := hi
    mirrorIndex_lt := hj
    zeroAt := hri
    mirrorAt := hrj
  }⟩

namespace OrderedPositiveMirrorPairWitness

variable {T : ℝ} {ρ : {z : ℂ // IsNontrivialZetaZero z}}
    (W : OrderedPositiveMirrorPairWitness T ρ)

/-- Les deux positions témoins portent exactement la même hauteur. -/
theorem same_height :
    zeroHeight ((orderedPositiveRepresentatives T).get ⟨W.zeroIndex, W.zeroIndex_lt⟩)
      = zeroHeight ((orderedPositiveRepresentatives T).get
          ⟨W.mirrorIndex, W.mirrorIndex_lt⟩) := by
  have hz := congrArg zeroHeight W.zeroAt
  have hm := congrArg zeroHeight W.mirrorAt
  rw [List.get_eq_getElem, hz, List.get_eq_getElem, hm]
  change (ρ : ℂ).im = ((reflectConjZero ρ : {z : ℂ // IsNontrivialZetaZero z}) : ℂ).im
  exact (reflectConjZero_im ρ).symm

/-- Toute position située entre les deux vraies positions du couple, quel que soit leur ordre,
porte exactement la hauteur de `ρ`. C'est le raccord explicite du lemme de sandwich au vrai
couple miroir. -/
theorem height_eq_zero_between {j : ℕ}
    (hj : j < (orderedPositiveRepresentatives T).length)
    (hbetween :
      (W.zeroIndex ≤ j ∧ j ≤ W.mirrorIndex)
        ∨ (W.mirrorIndex ≤ j ∧ j ≤ W.zeroIndex)) :
    zeroHeight ((orderedPositiveRepresentatives T).get ⟨j, hj⟩) = zeroHeight ρ := by
  have hz :
      zeroHeight ((orderedPositiveRepresentatives T).get ⟨W.zeroIndex, W.zeroIndex_lt⟩)
        = zeroHeight ρ := by
    simpa [List.get_eq_getElem] using congrArg zeroHeight W.zeroAt
  have hm :
      zeroHeight ((orderedPositiveRepresentatives T).get ⟨W.mirrorIndex, W.mirrorIndex_lt⟩)
        = zeroHeight ρ := by
    calc
      zeroHeight ((orderedPositiveRepresentatives T).get ⟨W.mirrorIndex, W.mirrorIndex_lt⟩)
          = zeroHeight (reflectConjZero ρ) := by
              simpa [List.get_eq_getElem] using congrArg zeroHeight W.mirrorAt
      _ = zeroHeight ρ := by
          change ((reflectConjZero ρ : {z : ℂ // IsNontrivialZetaZero z}) : ℂ).im = (ρ : ℂ).im
          exact reflectConjZero_im ρ
  rcases hbetween with hforward | hbackward
  · have hs := orderedHeightFiber_sandwich T W.zeroIndex_lt hj W.mirrorIndex_lt
      hforward.1 hforward.2 W.same_height
    exact hs.trans hz
  · have hs := orderedHeightFiber_sandwich T W.mirrorIndex_lt hj W.zeroIndex_lt
      hbackward.1 hbackward.2 W.same_height.symm
    exact hs.trans hm

/-- Dans l'un des deux ordres possibles du vrai couple, toutes les arêtes internes de
`constellationGaps` entre ses deux positions sont nulles. Aucun choix d'ordre artificiel. -/
theorem internal_constellation_gaps_zero_between :
    (∀ j ∈ Finset.Ico W.zeroIndex W.mirrorIndex,
        ∃ hjC : j < (constellationGaps T).length,
          (constellationGaps T)[j]'hjC = 0)
      ∨
    (∀ j ∈ Finset.Ico W.mirrorIndex W.zeroIndex,
        ∃ hjC : j < (constellationGaps T).length,
          (constellationGaps T)[j]'hjC = 0) := by
  rcases le_total W.zeroIndex W.mirrorIndex with hle | hle
  · left
    exact orderedHeightFiber_internal_zero_gap_forall T W.zeroIndex_lt W.mirrorIndex_lt W.same_height
  · right
    exact orderedHeightFiber_internal_zero_gap_forall T W.mirrorIndex_lt W.zeroIndex_lt W.same_height.symm

end OrderedPositiveMirrorPairWitness

/-- Le vrai `LocalZeroContext` et la vraie vue ordonnée contiennent simultanément le même
couple miroir. Ceci est le pont de type qui manquait dans le rapport du tour précédent. -/
theorem positiveMirrorPair_localContext_and_orderedView
    {T : ℝ} (ρ : {z : ℂ // IsNontrivialZetaZero z})
    (hpos : 0 < (ρ : ℂ).im) (hT : |(ρ : ℂ).im| < T) :
    Nonempty (OrderedPositiveMirrorPairWitness T ρ)
      ∧ (ρ : ℂ) ∈ (canonicalLocalZeroContext ρ hT).members
      ∧ ((reflectConjZero ρ : {z : ℂ // IsNontrivialZetaZero z}) : ℂ)
          ∈ (canonicalLocalZeroContext ρ hT).members := by
  refine ⟨orderedPositiveMirrorPairWitness_exists ρ hpos hT, ?_, ?_⟩
  · exact (canonicalLocalZeroContext ρ hT).zero_mem_members
  · exact (canonicalLocalZeroContext ρ hT).mirror_mem_members

end RhGap

#print axioms RhGap.positive_true_zero_mem_orderedPositiveRepresentatives
#print axioms RhGap.positive_true_mirror_mem_orderedPositiveRepresentatives
#print axioms RhGap.orderedPositiveMirrorPairWitness_exists
#print axioms RhGap.OrderedPositiveMirrorPairWitness.same_height
#print axioms RhGap.OrderedPositiveMirrorPairWitness.height_eq_zero_between
#print axioms RhGap.OrderedPositiveMirrorPairWitness.internal_constellation_gaps_zero_between
#print axioms RhGap.positiveMirrorPair_localContext_and_orderedView
