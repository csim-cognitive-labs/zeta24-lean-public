/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

/-
Copyright (c) 2026 csim-cognitive-labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: csim-cognitive-labs, Claude Sonnet 5
-/
import RhGapCriterion.Basic
import RhGapCriterion.Round26B4ConstellationGapPattern
import RhGapCriterion.Round26B4ConstellationPrimePatternCrosswalk
import RhGapCriterion.ZetaZeroHeightTruncation

/-!
# Interface positionnelle des deux côtés de la confrontation grammaticale

Ce module met les deux côtés de la confrontation grammaticale dans la MÊME forme
positionnelle, ordonnée, et NE FAIT RIEN DE PLUS.

* côté premiers : l'histoire canonique des premiers ne présente JAMAIS un écart nul à
  aucune position `n` — `gnat n ≠ 0` pour tout `n`, sans hypothèse ;
* côté constellation : une constellation contenant un membre hors de la droite critique
  présente un écart interne nul à UNE position déterminée de son énumération ordonnée —
  `orderedInternalGapWithNext T i = some 0` pour un certain `i`, à partir de l'unique
  hypothèse explicite qu'un représentant positif a une partie réelle différente de `1/2`.

Ce que ce fichier NE prouve PAS et ne doit JAMAIS être lu comme prouvant :

* AUCUNE correspondance entre la position `i` de la constellation et la position `n` des
  premiers n'est établie ici — les deux côtés restent deux structures positionnelles
  séparées, seulement mises dans la même FORME (un indice naturel, une valeur optionnelle) ;
* AUCUNE décision sur la droite critique n'est prise ici : la partie 3 part d'un zéro hors
  droite critique DÉJÀ SUPPOSÉ (hypothèse explicite `hoff`) et en tire une conséquence
  positionnelle, elle ne décide rien par elle-même ;
* aucun théorème de ce fichier ne prend en hypothèse une correspondance d'ordre, un énoncé
  de positivité d'écart, ou un énoncé sur la droite critique pour en conclure quoi que ce
  soit sur la droite critique ; tous les énoncés sont inconditionnels, à l'exception de
  l'hypothèse `hoff` explicitement nommée dans la partie 3 ;
* aucune borne, aucune somme, aucune projection collective n'intervient : uniquement des
  positions individuelles et les valeurs qui leur sont attachées.

## Partie 1 — l'histoire canonique des premiers n'a jamais d'écart nul

`gnat n` est strictement positif pour tout `n`, donc jamais nul : `one_le_gnat`,
`gnat_ne_zero`, `gnat_pos`.

## Partie 2 — identification positionnelle de l'écart de constellation

`constellationGaps_getElem_eq_orderedInternalGapWithNext` : l'écart interne à la position `i`
de la vue ordonnée (`orderedInternalGapWithNext`, déjà défini dans
`Round26B4ConstellationPrimePatternCrosswalk.lean`) coïncide EXACTEMENT avec l'entrée d'indice
`i` de `constellationGaps T` (déjà défini dans `Round26B4ConstellationGapPattern.lean`). C'est
une identité positionnelle pure, aucune analyse.

## Partie 3 — un membre hors droite critique force un écart nul à une position déterminée

À partir de l'hypothèse explicite qu'un représentant positif de la constellation a une partie
réelle différente de `1/2`, combinée à l'équivalence déjà compilée
`constellation_gaps_pos_iff_critical_line` (dont l'hypothèse de bande est déchargée ici par
`isNontrivialZetaZero_re_mem_Ioo`, inconditionnelle), on obtient un écart nul quelque part
dans `constellationGaps T`, puis, par la partie 2, une position `i` déterminée à laquelle
`orderedInternalGapWithNext T i = some 0`.
-/

noncomputable section

namespace RhGap

/-! ## Partie 1 — l'histoire canonique des premiers n'a jamais d'écart nul -/

/-- **L'écart canonique entre deux premiers consécutifs est toujours au moins `1`.**
Conséquence directe de la stricte croissance de `p` : `p n < p (n+1)`, donc la soustraction
naturelle `gnat n = p (n+1) - p n` est strictement positive. -/
theorem one_le_gnat (n : ℕ) : 1 ≤ gnat n := by
  have hlt : p n < p (n + 1) := p_strictMono (Nat.lt_succ_self n)
  unfold gnat
  omega

/-- **L'écart canonique entre deux premiers consécutifs n'est jamais nul.** -/
theorem gnat_ne_zero (n : ℕ) : gnat n ≠ 0 := by
  have h := one_le_gnat n
  omega

/-- **Forme de lisibilité, dans le même moule que le côté constellation** : l'écart canonique
entre deux premiers consécutifs est strictement positif. -/
theorem gnat_pos (n : ℕ) : 0 < gnat n := one_le_gnat n

/-! ## Partie 2 — identification positionnelle de l'écart de constellation -/

/-- Restatement immédiat de `constellationGaps_length` sous la forme portée par la longueur de
la vue ordonnée elle-même (plutôt que par le cardinal du Finset des représentants positifs). -/
theorem constellationGaps_length_eq (T : ℝ) :
    (constellationGaps T).length = (orderedPositiveRepresentatives T).length - 1 := by
  rw [constellationGaps_length]
  unfold orderedPositiveRepresentatives
  rw [Finset.length_sort]

/-- **Identification positionnelle.** L'écart interne à la position `i` de la vue ordonnée
(défini indépendamment comme `orderedInternalGapWithNext`) est EXACTEMENT l'entrée d'indice
`i` de `constellationGaps T`. Aucune analyse ici : c'est un dépliage des deux définitions,
`constellationGaps` étant un `zipWith` des hauteurs et de leur queue. -/
theorem constellationGaps_getElem_eq_orderedInternalGapWithNext
    (T : ℝ) (i : ℕ) (hi : i < (constellationGaps T).length) :
    orderedInternalGapWithNext T i = some ((constellationGaps T)[i]'hi) := by
  have hlen := constellationGaps_length_eq T
  have hi' : i < (orderedPositiveRepresentatives T).length - 1 := by omega
  have hilt : i < (orderedPositiveRepresentatives T).length := by omega
  have hnext : i + 1 < (orderedPositiveRepresentatives T).length := by omega
  unfold orderedInternalGapWithNext
  rw [dif_pos hilt, dif_pos hnext]
  congr 1
  have hlenCH : (constellationHeights T).length
      = (orderedPositiveRepresentatives T).length := by
    unfold constellationHeights
    rw [List.length_map]
  have hiltC : i < (constellationHeights T).length := hlenCH ▸ hilt
  have hnextC : i + 1 < (constellationHeights T).length := hlenCH ▸ hnext
  have hval : (constellationGaps T)[i]'hi
      = zeroHeight ((orderedPositiveRepresentatives T).get ⟨i + 1, hnext⟩)
        - zeroHeight ((orderedPositiveRepresentatives T).get ⟨i, hilt⟩) := by
    have hsome : (constellationGaps T)[i]? = some ((constellationGaps T)[i]'hi) :=
      List.getElem?_eq_getElem hi
    unfold constellationGaps at hsome
    have hzip : (List.zipWith (fun a b => b - a) (constellationHeights T)
        (constellationHeights T).tail)[i]?
        = some ((constellationGaps T)[i]'hi) := hsome
    rw [List.getElem?_zipWith_eq_some] at hzip
    obtain ⟨a, b, ha, hb, hab⟩ := hzip
    rw [List.getElem?_tail] at hb
    have ha' : (constellationHeights T)[i]'hiltC = a := by
      have := List.getElem?_eq_some_iff.mp ha
      obtain ⟨h', he⟩ := this
      simpa using he
    have hb' : (constellationHeights T)[i + 1]'hnextC = b := by
      have := List.getElem?_eq_some_iff.mp hb
      obtain ⟨h', he⟩ := this
      simpa using he
    have hheight_i : (constellationHeights T)[i]'hiltC
        = zeroHeight ((orderedPositiveRepresentatives T).get ⟨i, hilt⟩) := by
      unfold constellationHeights
      simp [List.getElem_map, List.get_eq_getElem]
    have hheight_i1 : (constellationHeights T)[i + 1]'hnextC
        = zeroHeight ((orderedPositiveRepresentatives T).get ⟨i + 1, hnext⟩) := by
      unfold constellationHeights
      simp [List.getElem_map, List.get_eq_getElem]
    rw [← hab, ← ha', ← hb', hheight_i, hheight_i1]
  exact hval.symm

/-! ## Partie 3 — un membre hors droite critique force un écart nul à une position déterminée -/

/-- **Un membre de la constellation hors de la droite critique force un écart nul quelque
part dans `constellationGaps T`.** L'hypothèse de bande de
`constellation_gaps_pos_iff_critical_line` est déchargée sans condition supplémentaire par
`isNontrivialZetaZero_re_mem_Ioo`. -/
theorem exists_zero_gap_of_off_critical_line (T : ℝ)
    (hoff : ∃ ρ ∈ positiveRepresentatives T, (ρ : ℂ).re ≠ 1 / 2) :
    ∃ g ∈ constellationGaps T, g = 0 := by
  have hstrip : ∀ ρ ∈ positiveRepresentatives T, 0 < (ρ : ℂ).re ∧ (ρ : ℂ).re < 1 := by
    intro ρ _
    exact isNontrivialZetaZero_re_mem_Ioo ρ.property
  have hiff := constellation_gaps_pos_iff_critical_line T hstrip
  have hnotline : ¬ (∀ ρ ∈ positiveRepresentatives T, (ρ : ℂ).re = 1 / 2) := by
    rintro hline
    obtain ⟨ρ, hρmem, hρoff⟩ := hoff
    exact hρoff (hline ρ hρmem)
  have hnotpos : ¬ (∀ g ∈ constellationGaps T, 0 < g) := fun h => hnotline (hiff.mp h)
  push Not at hnotpos
  obtain ⟨g, hgmem, hgle⟩ := hnotpos
  have hgnonneg : 0 ≤ g := constellationGaps_nonneg T g hgmem
  exact ⟨g, hgmem, le_antisymm hgle hgnonneg⟩

/-- **Forme positionnelle : un membre hors de la droite critique force un écart interne nul
à UNE position déterminée de l'énumération ordonnée.** Combine l'existence d'un écart nul
(`exists_zero_gap_of_off_critical_line`) avec l'identification positionnelle
(`constellationGaps_getElem_eq_orderedInternalGapWithNext`). Aucune correspondance avec une
position de l'histoire des premiers n'est affirmée : seule la position `i` DANS la
constellation est produite. -/
theorem exists_position_with_zero_internal_gap_of_off_critical_line
    (T : ℝ) (hoff : ∃ ρ ∈ positiveRepresentatives T, (ρ : ℂ).re ≠ 1 / 2) :
    ∃ i : ℕ, orderedInternalGapWithNext T i = some 0 := by
  obtain ⟨g, hgmem, hgzero⟩ := exists_zero_gap_of_off_critical_line T hoff
  obtain ⟨i, hi, hival⟩ := List.mem_iff_getElem.mp hgmem
  refine ⟨i, ?_⟩
  rw [constellationGaps_getElem_eq_orderedInternalGapWithNext T i hi, hival, hgzero]

end RhGap

/-!
## Audit d'axiomes — interface positionnelle des écarts
-/

#print axioms RhGap.one_le_gnat
#print axioms RhGap.gnat_ne_zero
#print axioms RhGap.gnat_pos
#print axioms RhGap.constellationGaps_length_eq
#print axioms RhGap.constellationGaps_getElem_eq_orderedInternalGapWithNext
#print axioms RhGap.exists_zero_gap_of_off_critical_line
#print axioms RhGap.exists_position_with_zero_internal_gap_of_off_critical_line
