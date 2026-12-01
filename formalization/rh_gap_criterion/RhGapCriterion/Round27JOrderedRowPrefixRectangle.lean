/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

/-
Copyright (c) 2026 csim-cognitive-labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: csim-cognitive-labs, OpenAI
-/
import RhGapCriterion.Round27ITrueMirrorOrderedFiberBridge
import RhGapCriterion.Round26AWMultiLevelDisturbanceLadder

/-!
# Round 27-J — préfixes ordonnés réels et récupération exacte des lignes

Ce module formalise H3 sans passer par un `tsum` symétrique. Un préfixe est construit sur la
VRAIE liste `orderedPositiveRepresentatives T`; sa différence successive récupère exactement
l'entrée de la ligne située à cette position. Le vrai couple miroir est ensuite instancié via
`OrderedPositiveMirrorPairWitness` et enfin sur une vraie colonne première de famille `2/4`
fournie par `change_family_weighted_step_defect_proved`.

Aucune égalité de rang zéro↔premier : les indices de lignes et l'indice premier restent deux
coordonnées séparées.
-/

open Complex Finset

noncomputable section

namespace RhGap

/-- Entrée d'une ligne d'une liste ordonnée dans une colonne `n,k`; vaut zéro seulement hors du
domaine de la liste. Le `if` est purement un totalisateur de type, pas une hypothèse. -/
noncomputable def orderedRowEntry
    (rows : List {z : ℂ // IsNontrivialZetaZero z}) (n k r : ℕ) : ℂ :=
  if h : r < rows.length then
    zeroPrimeStepContribution (rows.get ⟨r, h⟩) n k
  else 0

/-- Préfixe ordonné : somme des `r` premières lignes, sans sommer les lignes postérieures. -/
noncomputable def orderedRowPrefix
    (rows : List {z : ℂ // IsNontrivialZetaZero z}) (n k r : ℕ) : ℂ :=
  ∑ j ∈ Finset.range r, orderedRowEntry rows n k j

/-- Ajouter une position au préfixe ajoute exactement l'entrée de cette position réelle. -/
theorem orderedRowPrefix_succ_of_lt
    (rows : List {z : ℂ // IsNontrivialZetaZero z}) (n k r : ℕ)
    (hr : r < rows.length) :
    orderedRowPrefix rows n k (r + 1)
      = orderedRowPrefix rows n k r + zeroPrimeStepContribution (rows.get ⟨r, hr⟩) n k := by
  unfold orderedRowPrefix
  rw [Finset.sum_range_succ]
  simp [orderedRowEntry, hr]

/-- La différence de deux préfixes successifs récupère exactement la ligne : c'est la propriété
lossless centrale de H3. -/
theorem orderedRowPrefix_step_eq_entry
    (rows : List {z : ℂ // IsNontrivialZetaZero z}) (n k r : ℕ)
    (hr : r < rows.length) :
    orderedRowPrefix rows n k (r + 1) - orderedRowPrefix rows n k r
      = zeroPrimeStepContribution (rows.get ⟨r, hr⟩) n k := by
  rw [orderedRowPrefix_succ_of_lt rows n k r hr]
  ring

/-- Préfixe spécialisé à la vraie vue ordonnée des zéros. -/
noncomputable def constellationOrderedRowPrefix (T : ℝ) (n k r : ℕ) : ℂ :=
  orderedRowPrefix (orderedPositiveRepresentatives T) n k r

/-- Différence successive du vrai préfixe ordonné. -/
noncomputable def constellationOrderedRowPrefixStep (T : ℝ) (n k r : ℕ) : ℂ :=
  constellationOrderedRowPrefix T n k (r + 1) - constellationOrderedRowPrefix T n k r

/-- Dans un témoin réel du couple miroir, les deux différences de préfixes récupèrent
exactement les deux entrées source-sensitive du couple. -/
theorem OrderedPositiveMirrorPairWitness.prefixSteps_exact
    {T : ℝ} {ρ : {z : ℂ // IsNontrivialZetaZero z}}
    (W : OrderedPositiveMirrorPairWitness T ρ) (n k : ℕ) :
    constellationOrderedRowPrefixStep T n k W.zeroIndex
        = zeroPrimeStepContribution ρ n k
      ∧
    constellationOrderedRowPrefixStep T n k W.mirrorIndex
        = zeroPrimeStepContribution (reflectConjZero ρ) n k := by
  constructor
  · have h := orderedRowPrefix_step_eq_entry
      (orderedPositiveRepresentatives T) n k W.zeroIndex W.zeroIndex_lt
    unfold constellationOrderedRowPrefixStep constellationOrderedRowPrefix
    rw [h]
    simpa [List.get_eq_getElem] using congrArg (fun z => zeroPrimeStepContribution z n k) W.zeroAt
  · have h := orderedRowPrefix_step_eq_entry
      (orderedPositiveRepresentatives T) n k W.mirrorIndex W.mirrorIndex_lt
    unfold constellationOrderedRowPrefixStep constellationOrderedRowPrefix
    rw [h]
    simpa [List.get_eq_getElem] using
      congrArg (fun z => zeroPrimeStepContribution z n k) W.mirrorAt

/-- Un vrai défaut de ligne est donc visible dans les différences de préfixes de la vraie liste,
même si la projection collective totale est invariante par échange des lignes. -/
theorem OrderedPositiveMirrorPairWitness.prefixSteps_separate_of_defect
    {T : ℝ} {ρ : {z : ℂ // IsNontrivialZetaZero z}}
    (W : OrderedPositiveMirrorPairWitness T ρ) (n k : ℕ)
    (hdef : RowContributionDefect ρ (reflectConjZero ρ) n k) :
    constellationOrderedRowPrefixStep T n k W.zeroIndex
      ≠ constellationOrderedRowPrefixStep T n k W.mirrorIndex := by
  obtain ⟨hz, hm⟩ := W.prefixSteps_exact n k
  rw [hz, hm]
  exact hdef

/-- Instanciation H3 sur le vrai couple et une vraie colonne quelconque portant déjà le défaut. -/
theorem positiveMirrorPair_realPrefixDefect_exists
    {T : ℝ} {ρ : {z : ℂ // IsNontrivialZetaZero z}}
    (hpos : 0 < (ρ : ℂ).im) (hT : |(ρ : ℂ).im| < T)
    (n k : ℕ) (hdef : RowContributionDefect ρ (reflectConjZero ρ) n k) :
    ∃ W : OrderedPositiveMirrorPairWitness T ρ,
      constellationOrderedRowPrefixStep T n k W.zeroIndex
        ≠ constellationOrderedRowPrefixStep T n k W.mirrorIndex := by
  obtain ⟨W⟩ := orderedPositiveMirrorPairWitness_exists ρ hpos hT
  exact ⟨W, W.prefixSteps_separate_of_defect n k hdef⟩

/-- Instanciation forte de H3 : tout vrai zéro positif hors ligne possède une vraie colonne
première de famille `2/4`, de poids non nul, sur laquelle les deux vraies différences de
préfixes ordonnés sont distinctes. Les indices de lignes restent des indices de la liste des
zéros; `n` reste l'indice de l'histoire première. -/
theorem positive_offline_true_pair_changeFamily_realPrefixDefect
    {T : ℝ} {ρ : {z : ℂ // IsNontrivialZetaZero z}}
    (hpos : 0 < (ρ : ℂ).im) (hT : |(ρ : ℂ).im| < T)
    (hoff : (ρ : ℂ).re ≠ 1 / 2) :
    ∃ n : ℕ, 2 ≤ n ∧
      (gnat n % 6 = 2 ∨ gnat n % 6 = 4) ∧
      grammarWeight n 0 ≠ 0 ∧
      ∃ W : OrderedPositiveMirrorPairWitness T ρ,
        constellationOrderedRowPrefixStep T n 0 W.zeroIndex
          ≠ constellationOrderedRowPrefixStep T n 0 W.mirrorIndex := by
  obtain ⟨n, hn, hfam, hw, hstep⟩ := change_family_weighted_step_defect_proved hoff
  have hdef : RowContributionDefect ρ (reflectConjZero ρ) n 0 :=
    (rowContributionDefect_grammarVoiceStep_iff_of_weight_ne_zero
      ρ (reflectConjZero ρ) n 0 hw).1 hstep
  obtain ⟨W⟩ := orderedPositiveMirrorPairWitness_exists ρ hpos hT
  exact ⟨n, hn, hfam, hw, W, W.prefixSteps_separate_of_defect n 0 hdef⟩

end RhGap

#print axioms RhGap.orderedRowPrefix_succ_of_lt
#print axioms RhGap.orderedRowPrefix_step_eq_entry
#print axioms RhGap.OrderedPositiveMirrorPairWitness.prefixSteps_exact
#print axioms RhGap.OrderedPositiveMirrorPairWitness.prefixSteps_separate_of_defect
#print axioms RhGap.positiveMirrorPair_realPrefixDefect_exists
#print axioms RhGap.positive_offline_true_pair_changeFamily_realPrefixDefect
