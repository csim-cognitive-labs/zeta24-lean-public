# E25 — Zéro hors ligne hypothétique dans la tour von Mangoldt

## Provenance et statut

- Pré-enregistrement : commit `0f3b0771af9a9e43cd1a13db284c31674df8aa2d`.
- Objet testé : la paire hypothétique `rho = 3/5 + i*gamma_hypothetical_off` et `1-rho_bar = 2/5 + i*gamma_hypothetical_off`.
- Cette paire est une hypothèse de contradiction, pas un zéro observé.
- Protocole exact : 100 premiers, étages `m = 1,2,4,8`, 800 cellules brutes.
- Aucune somme, aucun cumul, aucune moyenne, aucun lissage, aucun flottant, aucune approximation et aucune énergie totale.

## Résultat exact cellule par cellule

À la cellule `(p,m)`, les deux branches ont la même phase symbolique et le même poids de von Mangoldt `log(p)`. Leurs exposants radiaux complets sont respectivement `-3m/5` et `-2m/5`. Après centrage sur la ligne critique, les exposants sont `-m/10` et `+m/10`; l'exposant du rapport réfléchi/direct est donc `m/5 = 2md` avec `d=1/10`.

| étage `m` | centré direct | centré réfléchi | complet direct | complet réfléchi | rapport réfléchi/direct |
|---:|---:|---:|---:|---:|---:|
| 1 | `-1/10` | `+1/10` | `-3/5` | `-2/5` | `+1/5` |
| 2 | `-1/5` | `+1/5` | `-6/5` | `-4/5` | `+2/5` |
| 4 | `-2/5` | `+2/5` | `-12/5` | `-8/5` | `+4/5` |
| 8 | `-4/5` | `+4/5` | `-24/5` | `-16/5` | `+8/5` |

Tous les gates ont zéro échec : phase commune, exposants centrés opposés, déformation relative non nulle, transport exact entre étages, décroissance des atomes complets, support inchangé, contexte grammatical inchangé et contexte de pivot inchangé.

## Déformation de la tour

La tour ne détruit pas le défaut horizontal. Elle le transporte verticalement : l'exposant de la déformation est multiplié exactement par le rang `m`. Les deux atomes complets décroissent parce que les deux parties réelles restent dans la bande critique, tandis que leur déséquilibre relatif croît comme une puissance d'exposant `2md`.

Cette déformation ne change ni les premiers porteurs, ni les rangs de puissance, ni la grammaire, ni les familles, ni les pivots. Une tour unique peut donc porter deux lectures radiales distinctes sans se dédoubler.

Les étages supérieurs n'ajoutent pas une information indépendante : leurs exposants sont les multiples exacts de ceux de l'étage 1. Ils ajoutent une redondance structurée et des contrôles de cohérence, pas une nouvelle équation d'exclusion.

## Ce que la tour apporte à von Mangoldt

La tour rend explicite l'indexation par puissances premières déjà contenue dans la fonction de von Mangoldt. Elle permet surtout de conserver, avant toute somme, chaque atome local avec sa branche, son premier, son rang, son poids, sa phase et son exposant radial.

Elle apporte ainsi :

1. une stratification exacte par `p^m` ;
2. la conservation de la provenance des deux branches ;
3. une loi de transport inter-étages vérifiable exactement ;
4. la distinction entre décroissance absolue des atomes et croissance de leur déséquilibre relatif ;
5. un audit des transformations qui détecte immédiatement toute perte par agrégation.

Elle n'ajoute cependant aucune nouvelle identité au canal de von Mangoldt et ne fournit aucune loi première interdisant le défaut `d != 0`. Elle expose et certifie la déformation ; elle ne l'exclut pas.

## Verdict

```text
OFFLINE_DEFORMATION_PRESERVED_EXACTLY = true
HIGHER_LEVELS_ADD_INDEPENDENT_INFORMATION = false
HIGHER_LEVELS_ADD_REDUNDANCY_AND_CONSISTENCY_CHECKS = true
PRIME_SPECIFIC_EXCLUSION_FOUND = false
CONTRADICTION_FOUND = false
RH_PROVED = false
```

La tour est compatible avec von Mangoldt et améliore la fidélité de représentation. Pour devenir un outil de contradiction, elle doit encore recevoir une contrainte indépendante issue des vrais premiers, portant sur la même cellule brute et incompatible avec l'exposant relatif `2md`.
