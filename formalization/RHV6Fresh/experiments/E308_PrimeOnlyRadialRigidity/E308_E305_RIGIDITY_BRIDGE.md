# E308 — Pont depuis la rigidité E305 : ce qu'elle donne exactement

## Acquis conservés (E305, `Terminal/FixedGapRaccords.lean`, compilé, axiomes standard)

Avec `G_ρ(n) = (p_{n+1}^ρ − p_n^ρ)/ρ` (forme `primeGapContribution`, variable `u = log x`) :

| Énoncé | Théorème | Portée |
|---|---|---|
| contribution = primitive `e^{ρu}/ρ` aux deux bornes | `gapTerm_eq_primitive_sub` | tout `ρ ≠ 0` |
| télescopage sur toute chaîne d'écarts | `primeGapContribution_chain` | tout `ρ ≠ 0` |
| mêmes contributions sur tous les écarts de rang `≥ N` ⟹ `ρ₁ = ρ₂` | `prime_gap_contributions_determine_point` | `Re, Im > 0` |
| deux points distincts diffèrent au-delà de tout rang | `distinct_points_differ_beyond_any_rank` | idem |
| déplacement radial à hauteur fixée lu au-delà de tout rang | `radial_displacement_changes_gaps` | `β, β' > 0` |
| raccords fixés pour toute partie réelle `> 0` | `fixed_raccords_any_radial` | idem |

Aucune liberté de déplacement d'un zéro authentique n'est réintroduite : chaque vrai zéro est déterminé par ses contributions
(`trueZero_determined_by_prime_gaps`).

## Ce que la rigidité ne donne pas (E308, `Terminal/PrimeOnlyRadialRigidity.lean`, compilé)

* `rigidity_does_not_equalize_radial` : `1/2 + 14i` et `1/4 + 21i` ont tous deux leurs raccords fixés. La non-déplaçabilité
  d'UN point ne donne aucune égalité entre les parties réelles de DEUX points distincts.
* `fixedRaccords_any_assignment` : toute assignation `(β, T)`, `β > 0`, `T > 0`, donne un point aux raccords fixés.

## Implication collective

Le passage « rigidité individuelle → unicité de décomposition collective » est un énoncé distinct. Dans le dépôt, l'unicité
collective est démontrée par un autre chemin (Mellin, lecture du pôle) : dans toute représentation du canal, chaque zéro figure
avec sa multiplicité et aucun intrus n'a de poids (`contains_member`, `no_intruder`, `recovers_member`,
`cpow_series_fibre_sum_zero`). Elle détermine la famille ; elle ne dit pas où sont les parties réelles. Elle est vraie aussi pour
le monde `ζ(s−δ)ζ(s+δ)` (dont tous les zéros sont hors ligne).

Chaîne : écarts exacts → signal collectif (formule explicite lissée, `smoothedRemainder_eq_tsum_residueTerm`) → signatures
(unicité, compilée) → positions authentiques (identifiées, compilé) → conservation radiale (**non démontrée** ; voir
`E308_RADIAL_INVARIANCE.md`).
