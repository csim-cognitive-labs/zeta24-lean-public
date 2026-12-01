/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

/-
Copyright (c) 2026 csim-cognitive-labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: csim-cognitive-labs, Anthropic
-/
import RhGapCriterion.Round26DIChi3SpectralSeparation

/-!
# Tour 10DZ / Round 26-EW — la coordonnée cross est hors du span des trois autres

`Round26EQ` (Tour 10DX) a montré que le canal cobord `tau15Surface - tau51Surface`
(porté par `sectorCoboundaryCoord`) est holomorphe sur `Re s > 0`, donc aveugle aux
zéros ; `Round26CO` fournit un candidat de continuation pour la coordonnée globale
(`primeGrammarChannelContinuation`) et `Round26DM` pour la coordonnée `χ₃`
(`grammarCombinedChannel`). Aucun candidat de continuation n'existe dans le dépôt
pour `sectorCrossCoord`.

Ce module établit un fait purement linéaire-algébrique exact : la coordonnée
`sectorCrossCoord` n'est **linéairement** exprimable à partir d'aucune combinaison
des trois autres coordonnées `sectorGlobalCoord`, `sectorChi3Coord`,
`sectorCoboundaryCoord`, quels que soient les coefficients complexes choisis. Les
trois coordonnées pour lesquelles le dépôt possède un candidat de continuation
(global via `primeGrammarChannelContinuation`, cobord via `coboundaryChannelLimit`,
χ₃ via `grammarCombinedChannel`) engendrent donc un espace de dimension au plus 3
qui ne contient PAS la coordonnée cross. Ceci ne dit rien sur l'existence d'une
continuation NON LINÉAIRE du cross : c'est une borne exacte sur ce que les données
linéaires disponibles fournissent, pas une impossibilité de continuation.

Aucun drapeau RH ne bouge dans ce module.
-/

open Complex

noncomputable section

namespace RhGap

/-! ## La coordonnée cross est hors du span linéaire des trois autres -/

/-- **La coordonnée cross n'est linéairement exprimable à partir d'aucune
combinaison complexe des coordonnées globale, `χ₃` et cobord (Tour 10DZ, vérifié
machine).**

Les trois coordonnées `sectorGlobalCoord`, `sectorChi3Coord`, `sectorCoboundaryCoord`
sont exactement les trois pour lesquelles le dépôt possède un candidat de
continuation méromorphe (`primeGrammarChannelContinuation`, `grammarCombinedChannel`,
`coboundaryChannelLimit` respectivement). Elles engendrent un espace de dimension au
plus 3 dans l'espace des fonctionnelles linéaires sur `Transform6 → ℂ`. Ce théorème
montre que `sectorCrossCoord` n'appartient pas à cet espace : aucun triplet de
coefficients complexes `(a, b, c)` ne réalise
`sectorCrossCoord v = a * sectorGlobalCoord v + b * sectorChi3Coord v
  + c * sectorCoboundaryCoord v` pour tout `v`.

Ceci ne dit rien sur l'existence d'une continuation NON LINÉAIRE du cross : c'est
une borne exacte sur ce que les données linéaires disponibles fournissent. -/
theorem sectorCrossCoord_not_in_span_global_chi3_coboundary :
    ¬ ∃ a b c : ℂ, ∀ v : Transform6 → ℂ,
        sectorCrossCoord v
          = a * sectorGlobalCoord v + b * sectorChi3Coord v + c * sectorCoboundaryCoord v := by
  rintro ⟨a, b, c, h⟩
  have h11 := h (fun t => if t = Transform6.tau11 then 1 else 0)
  have h55 := h (fun t => if t = Transform6.tau55 then 1 else 0)
  have h15 := h (fun t => if t = Transform6.tau15 then 1 else 0)
  have h51 := h (fun t => if t = Transform6.tau51 then 1 else 0)
  simp [sectorCrossCoord, sectorGlobalCoord, sectorChi3Coord, sectorCoboundaryCoord]
    at h11 h55 h15 h51
  -- h11 : 0 = a + b
  -- h55 : 0 = a - b
  -- h15 : 1 = a + b + c
  -- h51 : 1 = a - b - c
  have hab : a + b = 0 := h11.symm
  have hab' : a - b = 0 := h55.symm
  have hc1 : a + b + c = 1 := h15.symm
  have hc2 : a - b - c = 1 := h51.symm
  have hc : c = 1 := by linear_combination hc1 - hab
  have hc' : c = -1 := by linear_combination hab' - hc2
  have : (1 : ℂ) = -1 := hc ▸ hc'
  norm_num at this

/-! ## Note (Tour 10DZ) — ce qui n'a PAS été construit

La continuation du canal chi3 ALIGNÉ n'est pas construite dans ce module. Elle exigerait
l'analogue chi3-tordu de `primePowerCorrectionMellin`, c'est-à-dire la transformée de Mellin
de l'excès prime-power TORDU TERME À TERME (`somme sur p^m, m >= 2, de chi3(p^m) * log p`),
et non un caractère évalué en un point de l'axe réel. Une tentative de substitution par
`chi3(floor x) * (psi x - theta x)` a été écrite puis RETIRÉE : elle vérifie bien la
domination et l'analyticité, mais elle n'admet aucun théorème d'accord avec la série de
Dirichlet chi3 alignée sur `Re s > 1`, donc elle ne réalise pas le claim.

STATUS = NOT_CONSTRUCTED (ni prouvé impossible).
-/

end RhGap
