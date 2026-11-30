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

/-!
# Tour 10AQ/10AR — interface terminale honnête après récupération relationnelle

L'ancienne version de ce fichier contenait un `sorry` dans
`full_coupled_rigidity_excludes_offline` et présentait le contexte accumulé comme une
« unique arête terminale ». Cette présentation est supprimée.

Le Tour 10AR a maintenant composé explicitement les rigidités relationnelles réellement
présentes dans le corpus : même vrai zéro, paire réfléchie, même hauteur, ordre distinct,
gap interne nul, vraie colonne première défaillante après les cas initiaux, lois grammaticales
de cette même colonne, séparation LEFT/RIGHT, transport LEFT/RIGHT/REST jusqu'aux évaluations
premières, détermination premiers→source exacte des zéros et `M^Z=M`.

Le théorème `relational_bundle_no_strength_gain` prouve cependant que ce bundle est déjà une
conséquence de l'hypothèse hors ligne. Il ne peut donc pas être traité comme une prémisse
indépendante ajoutant de la force logique. La seule interface terminale légitime est désormais
une EXCLUSION INDÉPENDANTE de la configuration hors ligne portant ce bundle.

Ce fichier ne suppose pas cette exclusion et ne revendique pas RH. Il formalise seulement :

* l'équivalence exacte entre « exclusion du bundle hors ligne » et « exclusion hors ligne » ;
* la chaîne conditionnelle correcte de cette exclusion vers la ligne critique bornée puis
  globale ;
* les signatures de gaps et de cardinalité qui suivent conditionnellement.

Aucun `sorry`, aucun `admit`, aucun nouvel axiome, aucune prémisse RH-equivalente cachée.
-/

noncomputable section

open Complex Finset

namespace RhGap

/-- Nom de l'interface terminale encore non acquise. Cette proposition n'est ni un axiome ni
un champ d'une structure : elle est seulement le type précis qu'une future preuve indépendante
devrait établir. -/
def FullCoupledRigidityOfflineExclusion : Prop :=
  ∀ T ρ, ρ ∈ positiveRepresentatives T → (ρ : ℂ).re ≠ 1 / 2 →
    RelationalRigidityBundle T ρ → False

/-- L'interface terminale n'est pas plus faible que l'exclusion hors ligne elle-même :
le bundle relationnel est déjà dérivable de `hoff`. -/
theorem full_coupled_rigidity_exclusion_iff_offline_exclusion :
    FullCoupledRigidityOfflineExclusion ↔
      (∀ T ρ, ρ ∈ positiveRepresentatives T → (ρ : ℂ).re ≠ 1 / 2 → False) := by
  exact relational_bundle_exclusion_iff_offline_exclusion

/-- Si une preuve indépendante de l'exclusion terminale est fournie, toute constellation
positive canonique est sur la ligne critique. -/
theorem all_positiveRepresentatives_on_critical_line_of_exclusion
    (hexcl : FullCoupledRigidityOfflineExclusion) (T : ℝ) :
    ∀ ρ ∈ positiveRepresentatives T, (ρ : ℂ).re = 1 / 2 := by
  intro ρ hρ
  by_contra hoff
  exact hexcl T ρ hρ hoff (relational_rigidity_recovery hρ hoff)

/-- Sous la même exclusion indépendante, tous les gaps de hauteur des constellations
positives sont strictement positifs. -/
theorem all_constellation_gaps_strictly_positive_of_exclusion
    (hexcl : FullCoupledRigidityOfflineExclusion) (T : ℝ) :
    ∀ g ∈ constellationGaps T, 0 < g :=
  constellationGaps_pos_of_critical_line T
    (all_positiveRepresentatives_on_critical_line_of_exclusion hexcl T)

/-- Fermeture globale conditionnelle correctement typée. Aucune exclusion n'est fabriquée :
si `FullCoupledRigidityOfflineExclusion` est démontré indépendamment, tous les zéros non
triviaux sont sur la ligne critique. -/
theorem riemann_hypothesis_of_full_coupled_rigidity_exclusion
    (hexcl : FullCoupledRigidityOfflineExclusion) :
    ∀ ρ : ℂ, IsNontrivialZetaZero ρ → ρ.re = 1 / 2 :=
  rh_of_relational_bundle_exclusion hexcl

/-- La signature globale par cardinalité des hauteurs suit de la même exclusion, via
l'équivalence critique déjà compilée. -/
theorem all_height_constellations_preserve_height_cardinality_of_exclusion
    (hexcl : FullCoupledRigidityOfflineExclusion) :
    ∀ T : ℝ,
      ((heightConstellation T).image zeroHeight).card
        = (heightConstellation T).card := by
  exact (all_height_card_equal_iff_global_critical_line).2
    (riemann_hypothesis_of_full_coupled_rigidity_exclusion hexcl)

/-- La récupération relationnelle elle-même reste entièrement inconditionnelle sous la seule
hypothèse locale hors ligne ; cette projection est exposée ici pour l'entrée terminale. -/
theorem full_coupled_rigidity_offline_snapshot
    {T : ℝ} {ρ : {ρ : ℂ // IsNontrivialZetaZero ρ}}
    (hρ : ρ ∈ positiveRepresentatives T)
    (hoff : (ρ : ℂ).re ≠ 1 / 2) :
    RelationalRigidityBundle T ρ :=
  relational_rigidity_recovery hρ hoff

#print axioms RhGap.full_coupled_rigidity_exclusion_iff_offline_exclusion
#print axioms RhGap.all_positiveRepresentatives_on_critical_line_of_exclusion
#print axioms RhGap.all_constellation_gaps_strictly_positive_of_exclusion
#print axioms RhGap.riemann_hypothesis_of_full_coupled_rigidity_exclusion
#print axioms RhGap.all_height_constellations_preserve_height_cardinality_of_exclusion
#print axioms RhGap.full_coupled_rigidity_offline_snapshot

end RhGap
