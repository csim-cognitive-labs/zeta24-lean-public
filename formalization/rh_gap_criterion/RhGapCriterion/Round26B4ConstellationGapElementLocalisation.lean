/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

/-
Copyright (c) 2026 csim-cognitive-labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: csim-cognitive-labs, Anthropic
-/
import RhGapCriterion.Round26B4ConstellationGapPattern
import RhGapCriterion.ZeroReconstructedMetaPattern

/-!
# Tour 26-B4 — localisation de la différence propre dans l'élément ÉCART

Ce module répond à une question de LOCALISATION, et à rien d'autre : parmi les objets
déjà définis, lequel porte nécessairement la différence imposée par la présence d'un
membre hors de la droite critique ?

Deux résultats de portée EXACTE et de signes opposés sont établis.

## Partie 1 — résultat POSITIF : l'écart de la constellation porte la valeur exacte `0`

`off_critical_line_gives_zero_constellation_gap` établit qu'un membre hors de la droite
critique force un écart de la constellation à valoir EXACTEMENT `0`.

Ce n'est pas une borne, pas un score, pas une proportion : c'est une valeur exacte, et
c'est la seule valeur que les écarts d'une constellation entièrement sur la droite
critique ne peuvent jamais prendre.

Le raffinement par rapport à `constellation_gaps_pos_iff_critical_line` est précisément
le passage de « les écarts ne sont pas tous strictement positifs » à « un écart vaut
exactement `0` ». C'est ce passage à la VALEUR EXACTE qui est nouveau ici ; il consomme
en outre `constellationGaps_nonneg`, absent de l'équivalence.

`off_critical_line_gives_constellation_heights_not_nodup` exhibe la cause structurelle
sans passer par l'équivalence : deux membres DISTINCTS de la constellation portent la
même hauteur.

## Partie 2 — résultat NÉGATIF : la grammaire reconstruite est aveugle à cette présence

`offline_member_leaves_reconstructed_grammar_unchanged` établit que TOUT objet construit
depuis l'histoire des premiers reconstruite depuis les zéros est ÉGAL à l'objet construit
depuis l'histoire des premiers canonique, y compris lorsque la constellation contient un
membre hors de la droite critique.

Les hypothèses d'appartenance et de position hors ligne sont volontairement CONSOMMÉES
SANS ÊTRE UTILISÉES : c'est exactement le contenu du théorème. La conclusion ne dépend
pas de ces hypothèses, donc l'écart reconstruit, la transition reconstruite, le pattern
reconstruit et la famille reconstruite ne peuvent PAS porter la différence recherchée.
L'identité sous-jacente (`psiRecoveredFromZeros_eq_psi`) est inconditionnelle : elle vaut
sans aucune hypothèse sur la position des zéros, et c'est pour cette raison qu'elle
absorbe la différence.

Portée exacte de la partie 2 : elle écarte la FAMILLE des objets reconstruits. Elle
n'établit aucune impossibilité générale et ne réfute aucune autre route.

Aucun énoncé de ce module ne démontre l'hypothèse de Riemann, ne borne `B4`, ne fixe de
région sans zéro, et ne modifie aucun statut sémantique.
-/

noncomputable section

namespace RhGap

/-! ## Partie 1 — l'élément ÉCART porte la valeur exacte `0` -/

/-- **Cause structurelle.** Un membre hors de la droite critique force deux membres
DISTINCTS de la même constellation à porter la même hauteur : la suite des hauteurs
ordonnées n'est donc pas sans répétition.

Cet énoncé ne passe pas par l'équivalence `constellation_gaps_pos_iff_critical_line` ; il
consomme directement la collision de hauteur déjà compilée. -/
theorem off_critical_line_gives_constellation_heights_not_nodup (T : ℝ)
    {ρ : {ρ : ℂ // IsNontrivialZetaZero ρ}} (hmem : ρ ∈ positiveRepresentatives T)
    (hre0 : 0 < (ρ : ℂ).re) (hre1 : (ρ : ℂ).re < 1) (hoff : (ρ : ℂ).re ≠ 1 / 2) :
    ¬ (constellationHeights T).Nodup := by
  intro hnodup
  obtain ⟨σ, hσmem, hσne, hσim⟩ :=
    off_critical_line_gives_height_collision T hmem hre0 hre1 hoff
  have hmem_ord : ∀ τ : {ρ : ℂ // IsNontrivialZetaZero ρ},
      τ ∈ positiveRepresentatives T → τ ∈ orderedPositiveRepresentatives T := by
    intro τ hτ
    exact List.mem_toFinset.mp (by rw [orderedPositiveRepresentatives_toFinset T]; exact hτ)
  have hinj := List.inj_on_of_nodup_map hnodup
  exact hσne (hinj (hmem_ord σ hσmem) (hmem_ord ρ hmem) hσim)

/-- **Résultat de localisation.** Si toute la constellation est dans la bande ouverte et
qu'un de ses membres est hors de la droite critique, alors l'un des ÉCARTS de la
constellation vaut EXACTEMENT `0`.

La valeur est exacte. Aucun seuil, aucune proportion, aucun score n'intervient.

Portée : l'énoncé nomme l'élément qui porte la différence et la valeur qu'il y prend. Il
ne dit pas à quelle position de l'histoire des premiers cet écart se rattache, et il ne
produit aucune incompatibilité avec l'histoire réelle des premiers. -/
theorem off_critical_line_gives_zero_constellation_gap (T : ℝ)
    (hstrip : ∀ ρ ∈ positiveRepresentatives T, 0 < (ρ : ℂ).re ∧ (ρ : ℂ).re < 1)
    {ρ : {ρ : ℂ // IsNontrivialZetaZero ρ}} (hmem : ρ ∈ positiveRepresentatives T)
    (hoff : (ρ : ℂ).re ≠ 1 / 2) :
    ∃ g ∈ constellationGaps T, g = 0 := by
  have hnotline : ¬ (∀ τ ∈ positiveRepresentatives T, (τ : ℂ).re = 1 / 2) := by
    intro hline
    exact hoff (hline ρ hmem)
  have hnotpos : ¬ (∀ g ∈ constellationGaps T, 0 < g) := by
    intro hpos
    exact hnotline ((constellation_gaps_pos_iff_critical_line T hstrip).mp hpos)
  obtain ⟨g, hgmem, hgle⟩ : ∃ g ∈ constellationGaps T, g ≤ 0 := by
    by_contra hcon
    exact hnotpos fun g hg => not_le.mp fun hle => hcon ⟨g, hg, hle⟩
  exact ⟨g, hgmem, le_antisymm hgle (constellationGaps_nonneg T g hgmem)⟩

/-- **Contraste exact.** Une constellation entièrement sur la droite critique ne porte
jamais l'écart `0`. C'est ce contraste qui fait de la valeur `0` une différence exacte et
non une simple altération de valeur. -/
theorem critical_line_constellation_has_no_zero_gap (T : ℝ)
    (hline : ∀ ρ ∈ positiveRepresentatives T, (ρ : ℂ).re = 1 / 2) :
    ∀ g ∈ constellationGaps T, g ≠ 0 := by
  intro g hgmem
  exact ne_of_gt (constellationGaps_pos_of_critical_line T hline g hgmem)

/-! ## Partie 2 — la grammaire reconstruite est aveugle à la présence hors ligne -/

/-- **Aveuglement de la grammaire reconstruite (résultat NÉGATIF).** Tout objet construit
de façon déterministe depuis les positions et les écarts premiers RECONSTRUITS depuis les
zéros est égal à l'objet construit depuis l'histoire des premiers canonique — même
lorsqu'un membre de la constellation est hors de la droite critique.

Les deux hypothèses sur `ρ` sont consommées sans être utilisées, et c'est précisément
l'énoncé : la conclusion ne dépend pas d'elles. Aucun écart reconstruit, aucune transition
reconstruite, aucun pattern reconstruit et aucune famille reconstruite ne peut donc porter
la différence propre.

Portée : cet énoncé écarte la famille des objets reconstruits. Il n'établit aucune
impossibilité générale. -/
theorem offline_member_leaves_reconstructed_grammar_unchanged
    {α : Type} (F : (ℕ → ℕ) → (ℕ → ℕ) → α) (T : ℝ)
    {ρ : {ρ : ℂ // IsNontrivialZetaZero ρ}}
    (_hmem : ρ ∈ positiveRepresentatives T)
    (_hoff : (ρ : ℂ).re ≠ 1 / 2) :
    F zerosPrimePosition zerosPrimeGap = F p gnat :=
  zero_reconstructed_any_derived_object_eq F

/-- Instance concrète de l'aveuglement : le bloc de pattern reconstruit — donc ses
indices, ses positions, ses écarts et ses transitions — est inchangé par la présence d'un
membre hors de la droite critique. -/
theorem offline_member_leaves_reconstructed_pattern_block_unchanged (T : ℝ)
    {ρ : {ρ : ℂ // IsNontrivialZetaZero ρ}}
    (hmem : ρ ∈ positiveRepresentatives T)
    (hoff : (ρ : ℂ).re ≠ 1 / 2) (n k : ℕ) :
    patternBlockOf zerosPrimePosition zerosPrimeGap n k = patternBlockOf p gnat n k :=
  offline_member_leaves_reconstructed_grammar_unchanged
    (fun pos gap => patternBlockOf pos gap n k) T hmem hoff

/-- Instance concrète de l'aveuglement : l'écart premier reconstruit à toute position est
inchangé par la présence d'un membre hors de la droite critique. -/
theorem offline_member_leaves_reconstructed_prime_gap_unchanged (T : ℝ)
    {ρ : {ρ : ℂ // IsNontrivialZetaZero ρ}}
    (hmem : ρ ∈ positiveRepresentatives T)
    (hoff : (ρ : ℂ).re ≠ 1 / 2) (n : ℕ) :
    zerosPrimeGap n = gnat n :=
  offline_member_leaves_reconstructed_grammar_unchanged
    (fun _pos gap => gap n) T hmem hoff

end RhGap

/-!
## Audit d'axiomes
-/

#print axioms RhGap.off_critical_line_gives_constellation_heights_not_nodup
#print axioms RhGap.off_critical_line_gives_zero_constellation_gap
#print axioms RhGap.critical_line_constellation_has_no_zero_gap
#print axioms RhGap.offline_member_leaves_reconstructed_grammar_unchanged
#print axioms RhGap.offline_member_leaves_reconstructed_pattern_block_unchanged
#print axioms RhGap.offline_member_leaves_reconstructed_prime_gap_unchanged
