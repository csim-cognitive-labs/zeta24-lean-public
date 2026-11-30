# Phase D — pertes sous agrégation

Le tenseur brut `T[branch,p,m]`, avec toutes ses coordonnées, est sauvegardé dans
`PHASE_D_RAW_TENSOR.json`. Chaque agrégation a été appliquée séparément avant toute composition.

| Carte | Verdict | Information perdue de façon démontrée |
|---|---|---|
| D1 branche | `PROVEN_NONINJECTIVE` | identité du membre et signe ordonné de `d`; invariance de la somme sous permutation directe/réfléchie |
| D2 `m` | `PROVEN_NONINJECTIVE` | décomposition générique par étage pour un tenseur arbitraire |
| D3 `p` | `PROVEN_NONINJECTIVE` | décomposition générique par premier pour un tenseur arbitraire |
| D4 branche→`m` | `PROVEN_NONINJECTIVE` | pertes D1 et D2 |
| D5 branche→`p` | `PROVEN_NONINJECTIVE` | pertes D1 et D3 |
| D6 `m`→`p` | `PROVEN_NONINJECTIVE` | identités `m` et `p` |
| D7 branche→`m`→`p` | `PROVEN_NONINJECTIVE` | toutes les identités d'indices |

La preuve de non-injectivité est algébrique : toute somme finie possède un noyau non trivial sur
l'espace des tenseurs arbitraires dès qu'un axe sommé contient au moins deux coordonnées. Pour D1,
la permutation des deux branches donne en outre la collision structurelle `d↔-d`.

Cela ne prouve pas qu'une sous-variété fortement contrainte d'atomes de Von Mangoldt n'admet jamais
d'inverse. Aucun inverse à gauche de cette nature n'a été trouvé : ce point est `UNKNOWN`, pas une
conclusion tirée d'une collision numérique. Les verdicts machine-lisibles sont dans
`AGGREGATION_LOSS.csv`.
