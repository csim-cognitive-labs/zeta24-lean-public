/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

/-
Copyright (c) 2026 csim-cognitive-labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: csim-cognitive-labs, Claude Opus 5
-/
import RhGapCriterion.ZeroPrimeCompleteGrammarBridge
import RhGapCriterion.Round26B4ConstellationGapElementLocalisation

/-!
# Correctif 10Z — la GRAMMAIRE COMPLÈTE est aveugle à la présence hors ligne

## Objet

Le correctif stratégique demande de tester la Forme B :

```text
trouble collectif hors ligne
→ au moins une contrainte de la grammaire canonique change
```

en s'appuyant sur la structure RICHE (transitions, patterns, familles, ordre,
successions, entrées/sorties, assemblage) et non sur la classe réduite déjà écartée
par `offline_member_leaves_reconstructed_grammar_unchanged`, qui ne portait que sur
les objets `F : (ℕ → ℕ) → (ℕ → ℕ) → α` construits depuis
`(zerosPrimePosition, zerosPrimeGap)` seuls.

Ce module fait ce test. **Résultat : NÉGATIF, et prouvé.**

## Ce qui est établi ici

`CompleteGrammarBlock` (Tour 10S) est l'objet de grammaire COMPLET du programme : il
porte simultanément les treize champs `positions`, `gaps`, `transitions`, `pattern`,
`shape`, `family`, `entry`, `exitState`, `transitionOrder`, `patternOrder`,
`familyOrder`, `globalDensity`, `globalDensityTheta`. C'est exactement la liste
d'objets que le correctif désigne comme la structure à étudier.

Or `completeGrammarBlockOf` est une fonction du TRIPLET `(count, pos, gap)`. Le
transport universel déjà compilé
`zero_reconstructed_any_count_position_gap_object_eq` s'applique donc à lui pour
n'importe quel type d'arrivée. Conséquence, compilée ici :

```lean
theorem offline_member_leaves_complete_grammar_unchanged
    (T : ℝ) (n k : ℕ)
    {ρ : {ρ : ℂ // IsNontrivialZetaZero ρ}}
    (_hmem : ρ ∈ positiveRepresentatives T)
    (_hoff : (ρ : ℂ).re ≠ 1 / 2) :
    completeGrammarBlockOf zerosPrimeCount zerosPrimePosition zerosPrimeGap n k
      = completeGrammarBlockOf piCount p gnat n k
```

Les deux hypothèses sur `ρ` sont consommées SANS être utilisées — et c'est
précisément l'énoncé. La présence d'un membre hors de la droite critique ne modifie
AUCUN des treize champs, y compris les trois successions ordonnées, l'ordre, les
états d'entrée/sortie et les densités globales.

## Portée exacte — à ne pas sur-lire

Ce module ne dit PAS que la grammaire est un mauvais outil, ni que la stratégie
grammaticale est fausse. Il dit exactement ceci :

* la Forme B ne peut pas être démontrée sur les objets grammaticaux ACTUELS du
  dépôt : elle y est réfutée, pas seulement non prouvée ;
* la Forme A ne peut pas produire de contradiction sur ces objets : la constellation
  troublée réalise DÉJÀ, inconditionnellement, exactement la même grammaire complète
  que l'histoire première canonique.

La raison est structurelle et se lit sur les définitions : la seule route compilée
qui va de la constellation vers la grammaire passe par le triplet reconstruit
`(zerosPrimeCount, zerosPrimePosition, zerosPrimeGap)`, dont il est prouvé ailleurs
qu'il est ÉGAL au triplet premier canonique. L'identité des membres — et donc le
trouble « deux membres distincts à la même hauteur » — est effacée AVANT que la
grammaire ne soit formée.

Le trouble, lui, vit dans `constellationHeights T` / `positiveRepresentatives T`,
objets qui ne sont routés vers aucun objet grammatical.

C'est la confirmation, au niveau de la grammaire COMPLÈTE (treize champs), de la
dichotomie déjà enregistrée au Tour 10P : les objets grammaticaux sont contraints
mais insensibles aux membres ; les objets sensibles aux membres ne sont contraints
par rien. Les deux colonnes sont disjointes.

`0 sorry`, `0 admit`, aucun nouvel axiome. `rh_claimed = false`.
-/

noncomputable section

namespace RhGap

/-! ## 1. Aveuglement de la grammaire COMPLÈTE -/

/-- **RÉSULTAT NÉGATIF, FORME B RÉFUTÉE SUR LES OBJETS ACTUELS.** L'objet de grammaire
COMPLET — treize champs, dont les transitions, les patterns, les familles, l'ordre, les
trois successions, les entrées/sorties et les densités globales — construit depuis le
triplet reconstruit est égal à celui construit depuis l'histoire première canonique,
MÊME lorsqu'un membre de la constellation est hors de la droite critique.

Les deux hypothèses sur `ρ` sont consommées sans être utilisées : c'est l'énoncé
même de l'aveuglement. -/
theorem offline_member_leaves_complete_grammar_unchanged
    (T : ℝ) (n k : ℕ)
    {ρ : {ρ : ℂ // IsNontrivialZetaZero ρ}}
    (_hmem : ρ ∈ positiveRepresentatives T)
    (_hoff : (ρ : ℂ).re ≠ 1 / 2) :
    completeGrammarBlockOf zerosPrimeCount zerosPrimePosition zerosPrimeGap n k
      = completeGrammarBlockOf piCount p gnat n k :=
  zero_completeGrammarBlock_eq_prime_completeGrammarBlock n k

/-- Version méta : AUCUNE fonction déterministe du triplet reconstruit — quel que soit
son type d'arrivée — ne peut porter la différence. Généralise
`offline_member_leaves_reconstructed_grammar_unchanged` du couple `(pos, gap)` au
triplet `(count, pos, gap)`, c'est-à-dire à toute la couche de grammaire complète. -/
theorem offline_member_leaves_any_count_position_gap_object_unchanged
    {α : Type} (F : (ℕ → ℕ) → (ℕ → ℕ) → (ℕ → ℕ) → α) (T : ℝ)
    {ρ : {ρ : ℂ // IsNontrivialZetaZero ρ}}
    (_hmem : ρ ∈ positiveRepresentatives T)
    (_hoff : (ρ : ℂ).re ≠ 1 / 2) :
    F zerosPrimeCount zerosPrimePosition zerosPrimeGap = F piCount p gnat :=
  zero_reconstructed_any_count_position_gap_object_eq F

/-! ## 2. Les huit candidats de la Forme B, un par un

Le correctif énumère exactement huit contraintes grammaticales candidates :
`transition`, `pattern`, `family`, `order`, `succession`, `entry`, `exit`,
`assembly`. Chacune est ici prouvée INCHANGÉE par la présence hors ligne. Aucune ne
peut donc porter la contradiction dans sa forme actuelle. -/

/-- **Candidat 1 — TRANSITIONS : inchangées.** -/
theorem offline_transitions_unchanged (T : ℝ) (n k : ℕ)
    {ρ : {ρ : ℂ // IsNontrivialZetaZero ρ}}
    (hmem : ρ ∈ positiveRepresentatives T) (hoff : (ρ : ℂ).re ≠ 1 / 2) :
    (completeGrammarBlockOf zerosPrimeCount zerosPrimePosition zerosPrimeGap n k).transitions
      = (completeGrammarBlockOf piCount p gnat n k).transitions := by
  rw [offline_member_leaves_complete_grammar_unchanged T n k hmem hoff]

/-- **Candidat 2 — PATTERN : inchangé.** -/
theorem offline_pattern_unchanged (T : ℝ) (n k : ℕ)
    {ρ : {ρ : ℂ // IsNontrivialZetaZero ρ}}
    (hmem : ρ ∈ positiveRepresentatives T) (hoff : (ρ : ℂ).re ≠ 1 / 2) :
    (completeGrammarBlockOf zerosPrimeCount zerosPrimePosition zerosPrimeGap n k).pattern
      = (completeGrammarBlockOf piCount p gnat n k).pattern := by
  rw [offline_member_leaves_complete_grammar_unchanged T n k hmem hoff]

/-- **Candidat 3 — FAMILLE : inchangée.** -/
theorem offline_family_unchanged (T : ℝ) (n k : ℕ)
    {ρ : {ρ : ℂ // IsNontrivialZetaZero ρ}}
    (hmem : ρ ∈ positiveRepresentatives T) (hoff : (ρ : ℂ).re ≠ 1 / 2) :
    (completeGrammarBlockOf zerosPrimeCount zerosPrimePosition zerosPrimeGap n k).family
      = (completeGrammarBlockOf piCount p gnat n k).family := by
  rw [offline_member_leaves_complete_grammar_unchanged T n k hmem hoff]

/-- **Candidat 4 — ORDRE (positions ordonnées) : inchangé.** -/
theorem offline_positions_order_unchanged (T : ℝ) (n k : ℕ)
    {ρ : {ρ : ℂ // IsNontrivialZetaZero ρ}}
    (hmem : ρ ∈ positiveRepresentatives T) (hoff : (ρ : ℂ).re ≠ 1 / 2) :
    (completeGrammarBlockOf zerosPrimeCount zerosPrimePosition zerosPrimeGap n k).positions
      = (completeGrammarBlockOf piCount p gnat n k).positions := by
  rw [offline_member_leaves_complete_grammar_unchanged T n k hmem hoff]

/-- **Candidat 5a — SUCCESSION de transitions : inchangée.** -/
theorem offline_transitionOrder_unchanged (T : ℝ) (n k : ℕ)
    {ρ : {ρ : ℂ // IsNontrivialZetaZero ρ}}
    (hmem : ρ ∈ positiveRepresentatives T) (hoff : (ρ : ℂ).re ≠ 1 / 2) :
    (completeGrammarBlockOf zerosPrimeCount zerosPrimePosition zerosPrimeGap n k).transitionOrder
      = (completeGrammarBlockOf piCount p gnat n k).transitionOrder := by
  rw [offline_member_leaves_complete_grammar_unchanged T n k hmem hoff]

/-- **Candidat 5b — SUCCESSION de patterns : inchangée.** -/
theorem offline_patternOrder_unchanged (T : ℝ) (n k : ℕ)
    {ρ : {ρ : ℂ // IsNontrivialZetaZero ρ}}
    (hmem : ρ ∈ positiveRepresentatives T) (hoff : (ρ : ℂ).re ≠ 1 / 2) :
    (completeGrammarBlockOf zerosPrimeCount zerosPrimePosition zerosPrimeGap n k).patternOrder
      = (completeGrammarBlockOf piCount p gnat n k).patternOrder := by
  rw [offline_member_leaves_complete_grammar_unchanged T n k hmem hoff]

/-- **Candidat 5c — SUCCESSION de familles : inchangée.** -/
theorem offline_familyOrder_unchanged (T : ℝ) (n k : ℕ)
    {ρ : {ρ : ℂ // IsNontrivialZetaZero ρ}}
    (hmem : ρ ∈ positiveRepresentatives T) (hoff : (ρ : ℂ).re ≠ 1 / 2) :
    (completeGrammarBlockOf zerosPrimeCount zerosPrimePosition zerosPrimeGap n k).familyOrder
      = (completeGrammarBlockOf piCount p gnat n k).familyOrder := by
  rw [offline_member_leaves_complete_grammar_unchanged T n k hmem hoff]

/-- **Candidat 6 — ENTRÉE : inchangée.** -/
theorem offline_entry_unchanged (T : ℝ) (n k : ℕ)
    {ρ : {ρ : ℂ // IsNontrivialZetaZero ρ}}
    (hmem : ρ ∈ positiveRepresentatives T) (hoff : (ρ : ℂ).re ≠ 1 / 2) :
    (completeGrammarBlockOf zerosPrimeCount zerosPrimePosition zerosPrimeGap n k).entry
      = (completeGrammarBlockOf piCount p gnat n k).entry := by
  rw [offline_member_leaves_complete_grammar_unchanged T n k hmem hoff]

/-- **Candidat 7 — SORTIE : inchangée.** -/
theorem offline_exit_unchanged (T : ℝ) (n k : ℕ)
    {ρ : {ρ : ℂ // IsNontrivialZetaZero ρ}}
    (hmem : ρ ∈ positiveRepresentatives T) (hoff : (ρ : ℂ).re ≠ 1 / 2) :
    (completeGrammarBlockOf zerosPrimeCount zerosPrimePosition zerosPrimeGap n k).exitState
      = (completeGrammarBlockOf piCount p gnat n k).exitState := by
  rw [offline_member_leaves_complete_grammar_unchanged T n k hmem hoff]

/-- **Candidat 8 — ASSEMBLAGE (forme de pattern indépendante de la position, la loi
de composition des blocs) : inchangé.** -/
theorem offline_shape_assembly_unchanged (T : ℝ) (n k : ℕ)
    {ρ : {ρ : ℂ // IsNontrivialZetaZero ρ}}
    (hmem : ρ ∈ positiveRepresentatives T) (hoff : (ρ : ℂ).re ≠ 1 / 2) :
    (completeGrammarBlockOf zerosPrimeCount zerosPrimePosition zerosPrimeGap n k).shape
      = (completeGrammarBlockOf piCount p gnat n k).shape := by
  rw [offline_member_leaves_complete_grammar_unchanged T n k hmem hoff]

/-! ## 3. Conclusion formelle du test de Forme B

La Forme B demandait : « trouble hors ligne → au moins une contrainte canonique
change ». Les huit candidats énumérés par le correctif sont tous prouvés inchangés
ci-dessus, ainsi que l'objet complet lui-même. La Forme B est donc RÉFUTÉE sur les
objets grammaticaux actuels — ce n'est pas un échec de recherche, c'est un théorème.

Symétriquement la Forme A (« même grammaire complète → même réalisation collective »)
ne peut produire aucune contradiction : l'égalité de grammaire complète est déjà
vraie INCONDITIONNELLEMENT, y compris pour une constellation troublée. Elle ne
distingue donc pas les deux cas.

Ce que cela laisse exactement ouvert est énoncé, sans route de remplacement, dans
`docs/RH_STRATEGIE_MATHEMATIQUE.md` §22. -/

end RhGap

/-!
## Audit d'axiomes — correctif 10Z
-/

#print axioms RhGap.offline_member_leaves_complete_grammar_unchanged
#print axioms RhGap.offline_member_leaves_any_count_position_gap_object_unchanged
#print axioms RhGap.offline_transitions_unchanged
#print axioms RhGap.offline_pattern_unchanged
#print axioms RhGap.offline_family_unchanged
#print axioms RhGap.offline_positions_order_unchanged
#print axioms RhGap.offline_transitionOrder_unchanged
#print axioms RhGap.offline_patternOrder_unchanged
#print axioms RhGap.offline_familyOrder_unchanged
#print axioms RhGap.offline_entry_unchanged
#print axioms RhGap.offline_exit_unchanged
#print axioms RhGap.offline_shape_assembly_unchanged
