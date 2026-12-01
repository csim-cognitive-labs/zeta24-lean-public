# E308 — Invariance radiale : démontré, observé, non démontré

## Cible

`β₁ = 1/2 ⟹ ∀ n ≥ 1, β_n = 1/2`, sur la progression des fréquences authentiques successives.

## Démontré (Lean, axiomes standard)

* `β₁ = 1/2` (premier zéro) : `anchor_canonical_one`.
* Côté haut exclu sur tout passage qui monte depuis un historique ON (miroir).
* `proportional_profiles_iff` : deux profils `x^{β₁}`, `x^{β₂}` sont proportionnels sur `x > 0` ⟺ `β₁ = β₂`. Une loi d'échelle
  commune est donc exactement un exposant commun.
* `critical_envelope_law` : à `β = 1/2`, l'enveloppe du canal `ψ(x) − x` est `2√x/√(1/4 + T²)` ;
  `common_exponent_ratio` : à exposant commun, le rapport de deux enveloppes ne dépend que des hauteurs.
* `radial_conservation_law_iff_riemannHypothesis` : sous l'ancre, la loi de conservation (historique ON) ⟺ RH.

## Première implication non démontrée

Au premier changement supposé de régime (départ ON, historique ON, passage consécutif qui monte, arrivée `β_l < 1/2`) :
aucun théorème du dépôt ne contredit `β_l < 1/2`. Le contexte compilé du but `:401` (rigidité E305, saut collectif E304,
comptage, grammaire, contacts, cellules, reconstruction) est satisfait par une arrivée `β_l = 1/4`
(`reducedContactSystem_not_identifying`, `fixedRaccords_any_assignment`).

## Observé (E308, numérique, non une preuve)

Voir `E308_PRIME_ONLY_INVERSION.md` : les fréquences détectées depuis les premiers seuls coïncident avec les hauteurs des
13 premiers zéros ; les exposants ajustés sont compatibles avec 1/2 à l'erreur de troncature près, et l'imposition `β = 1/2`
(mode C) ne dégrade pas la prédiction hors échantillon. Une observation de compatibilité sur 13 modes et `x ≤ 10⁸` ne borne aucun
zéro plus haut.
