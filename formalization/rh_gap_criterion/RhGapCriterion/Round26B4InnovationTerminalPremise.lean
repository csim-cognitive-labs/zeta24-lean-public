/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

/-
Copyright (c) 2026 csim-cognitive-labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: csim-cognitive-labs
-/
import RhGapCriterion.Round26ACorrectedBridge
import RhGapCriterion.Round26M58ScaleFourEquivalence
import RhGapCriterion.Round26M56ZeroMetaPatternScaleRigidity

/-!
# Substitution de la prémisse `aT` par la prémisse d'innovation dans la route terminale

Ce fichier ne contient AUCUN nouvel objet (`def`, `structure`) et AUCUN nouveau contenu
mathématique. Il compose exclusivement des théorèmes déjà compilés.

## Situation auditée

La route terminale compilée `R_and_aT_window_subexponential_implies_theta_mellin` possède
DEUX prémisses ouvertes :

* `Subexponential (fun U => normalizedRWindowEnergy 2 (U + log 2))` — de force RH
  (`theoremA` identifie `R` à l'écart de Chebyshev aux points premiers, donc cette énergie
  est le carré moyen dyadique classique) ;
* `Subexponential (fun U => normalizedATWindowEnergy 2 (U + log 2))` — énergie quadratique
  des incréments, aveugle au signe de `aT`, donc NON terminale.

Les trois ingrédients suivants sont déjà compilés mais n'avaient jamais été composés :

* `normalizedATWindowEnergy_le_innovation_energy` (borne ponctuelle en `U`) ;
* `normalizedCoboundaryWindowEnergy_subexponential` (INCONDITIONNEL) ;
* `zero_reconstructed_normalized_innovation_window_energy_eq` (réalisation reconstruite
  depuis la source complète des zéros, égalité exacte).

## Contenu

1. `normalizedATWindowEnergy_subexponential_of_innovation` — transfert de
   sous-exponentialité de l'innovation vers `aT`, le cobord étant absorbé
   inconditionnellement.
2. `riemann_hypothesis_from_R_and_innovation_window_subexponential` — la route terminale
   avec la prémisse non terminale portée par `normalizedInnovationWindowEnergy`.
3. `riemann_hypothesis_from_R_and_zero_reconstructed_innovation_window_subexponential` — la
   MÊME route, sa prémisse non terminale étant énoncée sur la réalisation reconstruite
   depuis la source complète des zéros. C'est le premier énoncé du dépôt qui atteigne
   `RiemannHypothesis` en utilisant effectivement l'égalité des deux réalisations de
   l'unique grammaire canonique.

## Portée — à ne pas sur-lire

Aucune des deux prémisses n'est prouvée ici. La prémisse `normalizedRWindowEnergy` reste de
force RH ; ces théorèmes ne réduisent donc PAS la route terminale à un énoncé plus faible
que RH. Ce qu'ils établissent est que la SECONDE prémisse, non terminale, peut être portée
par l'innovation grammaticale et par la réalisation reconstruite depuis les zéros, sans
hypothèse supplémentaire.
-/

namespace RhGap

open Finset

/-- **Le cobord grammatical reste sous-exponentiel après translation de la fenêtre.**
Spécialisation de `normalizedCoboundaryWindowEnergy_subexponential` (inconditionnel) au
décalage `U ↦ U + s` avec `s ≥ 0`, seule forme utilisable par la route terminale, qui
travaille en `U + log 2`. -/
theorem normalizedCoboundaryWindowEnergy_subexponential_shift
    {r s : ℝ} (hr : 1 ≤ r) (hs : 0 ≤ s) :
    Subexponential (fun U => normalizedCoboundaryWindowEnergy r (U + s)) := by
  intro ε hε
  obtain ⟨C, hC, hb⟩ := normalizedCoboundaryWindowEnergy_subexponential hr ε hε
  refine ⟨C * Real.exp (ε * s), by positivity, ?_⟩
  intro u hu
  have h := hb (u + s) (by linarith)
  have heq : Real.exp (ε * (u + s)) = Real.exp (ε * u) * Real.exp (ε * s) := by
    rw [show ε * (u + s) = ε * u + ε * s from by ring, Real.exp_add]
  rw [heq] at h
  calc normalizedCoboundaryWindowEnergy r (u + s)
      ≤ C * (Real.exp (ε * u) * Real.exp (ε * s)) := h
    _ = C * Real.exp (ε * s) * Real.exp (ε * u) := by ring

/-- **Transfert de sous-exponentialité : innovation ⟹ `aT`.**

Composition de la borne ponctuelle déjà compilée
`normalizedATWindowEnergy_le_innovation_energy` avec la sous-exponentialité
INCONDITIONNELLE du cobord. Aucune hypothèse nouvelle : le cobord `phiOf` est à valeurs
dans `[0,1]`, donc son énergie normalisée décroît comme `exp (-U)`.

Conséquence : toute croissance sur-sous-exponentielle de `normalizedATWindowEnergy` est
portée intégralement par `normalizedInnovationWindowEnergy`. -/
theorem normalizedATWindowEnergy_subexponential_of_innovation
    {r s : ℝ} (hr : 1 ≤ r) (hs : 0 ≤ s)
    (hJ : Subexponential (fun U => normalizedInnovationWindowEnergy r (U + s))) :
    Subexponential (fun U => normalizedATWindowEnergy r (U + s)) := by
  intro ε hε
  obtain ⟨C1, hC1, hb1⟩ := hJ ε hε
  obtain ⟨C2, hC2, hb2⟩ := normalizedCoboundaryWindowEnergy_subexponential_shift hr hs ε hε
  refine ⟨2 * C1 + 2 * C2, by positivity, ?_⟩
  intro u hu
  have hle := normalizedATWindowEnergy_le_innovation_energy hr (u + s)
  have h1 := hb1 u hu
  have h2 := hb2 u hu
  have hexp : (0 : ℝ) < Real.exp (ε * u) := Real.exp_pos _
  calc normalizedATWindowEnergy r (u + s)
      ≤ 2 * normalizedInnovationWindowEnergy r (u + s)
          + 2 * normalizedCoboundaryWindowEnergy r (u + s) := hle
    _ ≤ 2 * (C1 * Real.exp (ε * u)) + 2 * (C2 * Real.exp (ε * u)) := by linarith
    _ = (2 * C1 + 2 * C2) * Real.exp (ε * u) := by ring

/-- **Réciproque du transfert : `aT` ⟹ innovation.**

Symétrique du précédent, via `normalizedInnovationWindowEnergy_le_AT`. Avec le théorème
précédent, ceci établit que les deux prémisses sont ÉQUIVALENTES en sous-exponentialité :
la substitution effectuée ci-dessous ne perd et n'ajoute aucune information. -/
theorem normalizedInnovationWindowEnergy_subexponential_of_AT
    {r s : ℝ} (hr : 1 ≤ r) (hs : 0 ≤ s)
    (haT : Subexponential (fun U => normalizedATWindowEnergy r (U + s))) :
    Subexponential (fun U => normalizedInnovationWindowEnergy r (U + s)) := by
  intro ε hε
  obtain ⟨C1, hC1, hb1⟩ := haT ε hε
  obtain ⟨C2, hC2, hb2⟩ := normalizedCoboundaryWindowEnergy_subexponential_shift hr hs ε hε
  refine ⟨2 * C1 + 2 * C2, by positivity, ?_⟩
  intro u hu
  have hle := normalizedInnovationWindowEnergy_le_AT hr (u + s)
  have h1 := hb1 u hu
  have h2 := hb2 u hu
  calc normalizedInnovationWindowEnergy r (u + s)
      ≤ 2 * normalizedATWindowEnergy r (u + s)
          + 2 * normalizedCoboundaryWindowEnergy r (u + s) := hle
    _ ≤ 2 * (C1 * Real.exp (ε * u)) + 2 * (C2 * Real.exp (ε * u)) := by linarith
    _ = (2 * C1 + 2 * C2) * Real.exp (ε * u) := by ring

/-- **Route terminale compilée, prémisse non terminale portée par l'innovation.**

Substitution stricte dans `R_and_aT_window_subexponential_implies_theta_mellin` puis
`riemann_hypothesis_from_thetaMellin_subexponential`.

La prémisse `hR` reste de force RH ; ce théorème ne l'affaiblit pas. Sa valeur est de
déplacer la prémisse NON terminale sur `normalizedInnovationWindowEnergy`, objet muni de la
partition grammaticale et d'une réalisation reconstruite exacte depuis la source complète
des zéros. -/
theorem riemann_hypothesis_from_R_and_innovation_window_subexponential
    (hR : Subexponential (fun U => normalizedRWindowEnergy 2 (U + Real.log 2)))
    (hJ : Subexponential (fun U => normalizedInnovationWindowEnergy 2 (U + Real.log 2))) :
    RiemannHypothesis :=
  riemann_hypothesis_from_thetaMellin_subexponential
    (R_and_aT_window_subexponential_implies_theta_mellin hR
      (normalizedATWindowEnergy_subexponential_of_innovation (by norm_num)
        (Real.log_nonneg (by norm_num)) hJ))

/-- **La même route, prémisse non terminale énoncée sur la réalisation reconstruite depuis
la source complète des zéros.**

`zero_reconstructed_normalized_innovation_window_energy_eq` identifie exactement l'énergie
d'innovation construite depuis le couple position/écart reconstruit depuis les zéros et
l'énergie canonique — tous les termes diagonaux et croisés, la pondération de Gram entière.
La substitution est donc une réécriture, sans perte.

`MZ_EQ_M` est ici effectivement UTILISÉ dans une route atteignant `RiemannHypothesis`. -/
theorem riemann_hypothesis_from_R_and_zero_reconstructed_innovation_window_subexponential
    (hR : Subexponential (fun U => normalizedRWindowEnergy 2 (U + Real.log 2)))
    (hJZ : Subexponential (fun U =>
      normalizedInnovationWindowEnergyFrom zerosPrimePosition zerosPrimeGap 2
        (U + Real.log 2))) :
    RiemannHypothesis := by
  simp only [zero_reconstructed_normalized_innovation_window_energy_eq] at hJZ
  exact riemann_hypothesis_from_R_and_innovation_window_subexponential hR hJZ

end RhGap

section AxiomAudit

open RhGap

#print axioms normalizedCoboundaryWindowEnergy_subexponential_shift
#print axioms normalizedATWindowEnergy_subexponential_of_innovation
#print axioms normalizedInnovationWindowEnergy_subexponential_of_AT
#print axioms riemann_hypothesis_from_R_and_innovation_window_subexponential
#print axioms
  riemann_hypothesis_from_R_and_zero_reconstructed_innovation_window_subexponential

end AxiomAudit
