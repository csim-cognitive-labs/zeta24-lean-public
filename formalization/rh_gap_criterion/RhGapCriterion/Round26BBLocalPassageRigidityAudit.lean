/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

/-
Copyright (c) 2026 csim-cognitive-labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: csim-cognitive-labs, OpenAI
-/
import RhGapCriterion.Round26ASTerminalJunctionExhaustion
import RhGapCriterion.Round26AVReflectedDifferenceClosedForm

/-!
# Tour 10BB — audit des candidats locaux de rigidité de passage

Ce module ne crée PAS la loi terminale `P`. Il formalise les exclusions déjà imposées par le
corpus et par E031 avant toute nouvelle recherche :

1. toute propriété qui ne lit que les labels d'une colonne (gap premier, transition, pattern,
   poids) est row-blind ;
2. mêmes labels de colonne peuvent coexister avec deux entrées individuelles différentes ;
3. sur une famille `0`, `grammarVoiceStep` masque toutes les lignes parce que le poids vaut 0 ;
4. hors ligne, le défaut de deux lignes réfléchies survit réellement sur une vraie colonne
   de changement `2/4` ;
5. exiger la compatibilité des deux lignes sur toutes ces colonnes est déjà de force RH.

Conclusion de portée : R6 du raccord sémantique doit être séparée en

* R6a : la PLACE possède la transition canonique — acquis ;
* R6b : le PASSAGE de deux lignes réalise une relation imposée par cette transition — ouvert.

Le présent fichier ferme seulement les faux candidats de R6b. Il n'utilise ni `zeroHeight`
ni `Re ρ` dans la définition d'une nouvelle prémisse.
-/

noncomputable section

open Complex Finset

namespace RhGap

/-- Toute propriété construite uniquement avec les quatre labels canoniques de colonne a la
même valeur de vérité sur deux lignes de la même colonne. C'est le no-go exact des candidats
`transition/famille/pattern/poids` pris seuls. -/
theorem any_column_label_predicate_is_row_blind
    {T : ℝ} {K n : ℕ}
    (a b : ConstellationPrimePatternCrosswalkCell T K)
    (hcol : a.column = b.column)
    (Q : ℕ → Transform6 → PatternBlock n K → ℤ → Prop) :
    Q (crosswalkPrimeGap n a) (crosswalkTransition n a)
        (crosswalkPatternBlock n a) (crosswalkGrammarWeight n a)
      ↔
    Q (crosswalkPrimeGap n b) (crosswalkTransition n b)
        (crosswalkPatternBlock n b) (crosswalkGrammarWeight n b) := by
  obtain ⟨hgap, htransition, hpattern, hweight⟩ :=
    crosswalk_labels_row_independent a b hcol
  rw [hgap, htransition, hpattern, hweight]

/-- Sous un témoin hors ligne réellement aligné, les labels premiers restent les mêmes alors
que les entrées individuelles de la table sont différentes. Les labels seuls ne déterminent
donc pas la valeur de ligne. -/
theorem offline_same_column_labels_do_not_determine_entry
    {T : ℝ} {ρ : {ρ : ℂ // IsNontrivialZetaZero ρ}}
    (J : AlignedOfflinePrimeJunction T ρ) :
    crosswalkPrimeGap J.primeIndex J.leftCell =
        crosswalkPrimeGap J.primeIndex J.rightCell ∧
      crosswalkTransition J.primeIndex J.leftCell =
        crosswalkTransition J.primeIndex J.rightCell ∧
      crosswalkPatternBlock J.primeIndex J.leftCell =
        crosswalkPatternBlock J.primeIndex J.rightCell ∧
      crosswalkGrammarWeight J.primeIndex J.leftCell =
        crosswalkGrammarWeight J.primeIndex J.rightCell ∧
      crosswalkRefinementEntry J.primeIndex J.leftCell
        ≠ crosswalkRefinementEntry J.primeIndex J.rightCell := by
  have h := J.same_column_same_prime_labels_different_entries
  exact ⟨h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.2⟩

/-- Famille `0` : le poids grammatical vaut exactement zéro. -/
theorem grammarWeight_zero_of_family_zero
    {n : ℕ} (hn : 2 ≤ n) (h0 : gnat n % 6 = 0) :
    grammarWeight n 0 = 0 := by
  have hw := grammarWeight_eq_family_signed n 0 (by simpa using hn)
  simp only [Nat.add_zero] at hw
  have h02 : gnat n % 6 ≠ 2 := by omega
  have h04 : gnat n % 6 ≠ 4 := by omega
  rw [hw, if_neg h04, if_neg h02]
  norm_num

/-- La famille `0` masque donc toute différence de ligne au niveau `grammarVoiceStep` : le
même verdict vaut pour des passages ON ordinaires comme pour une paire OFF. -/
theorem family_zero_grammarVoiceStep_is_row_blind
    (ρ σ : {ρ : ℂ // IsNontrivialZetaZero ρ})
    {n : ℕ} (hn : 2 ≤ n) (h0 : gnat n % 6 = 0) :
    grammarVoiceStep ρ n 0 = grammarVoiceStep σ n 0 := by
  have hw : grammarWeight n 0 = 0 := grammarWeight_zero_of_family_zero hn h0
  simp [grammarVoiceStep, hw]

/-- Le défaut hors ligne n'est PAS confiné aux maintenances de famille `0` : il existe une
vraie colonne de changement `2/4` où le poids est non nul et les deux voix pondérées diffèrent. -/
theorem offline_defect_survives_on_genuine_change_family
    {ρ : {ρ : ℂ // IsNontrivialZetaZero ρ}} (hoff : (ρ : ℂ).re ≠ 1 / 2) :
    ∃ n : ℕ, 2 ≤ n ∧ grammarWeight n 0 ≠ 0 ∧
      grammarVoiceStep ρ n 0 ≠ grammarVoiceStep (reflectConjZero ρ) n 0 :=
  strong_change_family_defect_proved hoff

/-- Garde anti-circularité : la règle qui interdirait précisément tout défaut réfléchi sur les
colonnes de changement est déjà équivalente à RH. Elle ne peut jamais être introduite comme
`P` sous un autre nom. -/
theorem reflected_change_family_compatibility_is_target_strength :
    ReflectedChangeFamilyCompatibility ↔ RH :=
  reflectedChangeFamilyCompatibility_iff_RH

/-- Résumé formel du Tour 10BB : les labels de colonne sont insuffisants et le défaut value-level
survit là où la grammaire change réellement. Le prochain candidat doit donc être une relation
row-sensitive supplémentaire, dérivée de l'histoire première et non une propriété des labels. -/
theorem local_label_rigidity_and_offline_value_defect_coexist
    {T : ℝ} {ρ : {ρ : ℂ // IsNontrivialZetaZero ρ}}
    (J : AlignedOfflinePrimeJunction T ρ) :
    GrammarRigid J.activeGrammar.full.core.prime.block ∧
      J.activeGrammar.full.core.tableEntry J.rowIndex J.activeColumn
        ≠ J.activeGrammar.full.core.tableEntry J.reflectedRowIndex J.activeColumn :=
  ⟨J.active_prime_grammar_rigid, J.active_table_entries_differ⟩

#print axioms RhGap.any_column_label_predicate_is_row_blind
#print axioms RhGap.offline_same_column_labels_do_not_determine_entry
#print axioms RhGap.grammarWeight_zero_of_family_zero
#print axioms RhGap.family_zero_grammarVoiceStep_is_row_blind
#print axioms RhGap.offline_defect_survives_on_genuine_change_family
#print axioms RhGap.reflected_change_family_compatibility_is_target_strength
#print axioms RhGap.local_label_rigidity_and_offline_value_defect_coexist

end RhGap
