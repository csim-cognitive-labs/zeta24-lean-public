# Audit de fermeture arithmétique — 22 octobre 2026

## Résultat

Le commit `c46e4e3fcec363ac9d49ac6f54e1217b764e3223` confirme les douze TDD de
l’exposant critique. Ils donnent des conséquences conditionnelles et les
équivalences déjà connues ; ils ne fournissent pas une borne arithmétique
indépendante `θ* ≤ 1/2`.

La meilleure borne démontrée depuis `Λ`, `ψ` et Chebyshev reste
`smoothedRemainder_linear_growth`, donc un exposant admissible `1`. Les
identités `windowResidual_eq` et `cumulativeResidual_shift` reconstruisent
exactement les sommes aux rangs premiers, mais ne bornent pas leurs termes
croisés ni leur somme cumulée à un exposant `< 1`.

## Candidats testés

Le module `TDD_ArithmeticCandidate.lean` teste deux candidats et conserve leurs
hypothèses visibles.

| Candidat | Conséquence Lean | Preuve depuis les premiers | Statut |
|---|---|---|---|
| `|p_k - ϑ(p_k)| ≤ C p_k^η`, `1/2 < η ≤ 1` | `rZeroRadialPosition ρ ≤ η` | absente | raccord conditionnel |
| `|weightedResidual α m| ≤ B`, `1/2 < α ≤ 1` | `rZeroRadialPosition ρ ≤ α` | absente | raccord conditionnel |
| famille de ces bornes pour tout exposant `> 1/2` | RH | non démontrée | condition équivalente/fermeture connue |

Une borne à un exposant fixe `η > 1/2` ne suffit pas à RH. La famille en tout
`η > 1/2` est précisément une route de type RH et n’est pas renommée
« prémisse minimale ».

## Fenêtres, contacts et expériences

Les fenêtres donnent des identités exactes et des décompositions d’énergie.
Les contacts et leurs inversions reconstruisent `(β,T)` quand les contacts
sont déjà fournis. Aucun théorème actuel ne relie uniformément ces contacts à
une majoration du reste collectif. Les expériences numériques restent des
mesures ou des contre-exemples de modèles finis, jamais des preuves uniformes.

## But terminal

`Terminal/DemonstrationChain.lean:854`,
`authentic_engaged_cascade_forbids_insertion`, reste ouvert. Le contexte
démontre le gel de la cascade (`hFrozen`) mais ne démontre pas que ce gel est
contradictoire avec les premiers. Ajouter une telle contradiction serait
introduire exactement le raccord indépendant manquant.

Le build global imprime en outre `sorryAx` pour
`riemannHypothesis_terminal` et
`mirror_domination_premise_iff_riemannHypothesis`. Ces faits historiques ne
peuvent pas être utilisés comme preuves terminales sans audit supplémentaire.

## Conclusion

Issue actuelle : **B — fermeture conditionnelle**. Aucune fermeture RH
indépendante n’a été obtenue dans cette itération. Le résultat négatif est
mathématique : les objets premiers disponibles fournissent des identités et
une borne `O(x)`, mais pas le contrôle collectif sous-linéaire requis.
