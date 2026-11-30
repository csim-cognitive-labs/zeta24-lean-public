# Audit canonique E358–E363

| Objet | Définition canonique | Module source | Représentation expérimentale | Écart |
|---|---|---|---|---|
| Écart | différence de deux premiers consécutifs | `Terminal/PrimeGrammarQuantitative.lean`, `gapResidual` et `Grammar/Mod6Rigidity.lean` | entier `p[n+1]-p[n]` | aucun |
| Pattern | aucune structure Lean nommée plus riche que les mots de classes | `Grammar/Mod6Rigidity.lean` pour les classes | mot de classes modulo 6 de longueur 2–12 | couche expérimentale |
| Famille | états/classes modulo 6 seulement | `GoodMod6`, `gapClass6`, `state6` | `0`, `2`, `4` | ne pas appeler cela une famille sémantique plus forte |
| Méta-pattern | aucune définition Lean canonique retrouvée | — | compositions de mots et répétitions | conjectural/descriptif |
| Transition | paire d'états `state6` | `PrimeTransitionDecomposition.lean` | `00`, `01`, `10`, `11` | aucun pour la couche modulo 6 |
| Alternance | classes non nulles successives distinctes | `gapClass6_alternates`, `primeGapClass6_alternates` | test exhaustif des fenêtres | test d'une identité déjà démontrée |
| Ordre | ordre naturel des indices/premiers | monotonie de `fnPrimeAtRank` | positions globales et frontières | aucune loi supplémentaire établie |

Les patterns, familles et méta-patterns historiques au sens plus riche ne sont donc pas
silencieusement remplacés par des classes modulo 6. Les résultats E358–E363 les traitent
comme des observables finies et recherchent des invariants qui se réduisent, ou non, à la
couche Lean canonique.
