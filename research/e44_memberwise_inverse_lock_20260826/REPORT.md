# E44 — audit inverse membre -> premier, ON/OFF

Date : 2026-08-26

## Correction de portée

La grammaire première canonique est immuable. Une fenêtre de tour peut traverser un sous-ensemble différent de cette histoire, mais cela ne constitue jamais une modification de la grammaire première elle-même.

L'objectif de cette expérience est uniquement de tester si les deux fonctions E44, combinées à la lecture des cellules, produisent un véritable placement membre-zero -> premier pouvant être inversé.

## Protocole

Quinze hauteurs numériques, étage 1. Trois positions radiales sont comparées à chaque hauteur :

- OFF direct : beta = 0.6 ;
- contrôle ON : beta = 0.5 ;
- OFF réfléchi : beta = 0.4.

Deux contrôles sont séparés.

### A. Contrôle conditionné par le premier cible

Le premier canonique `p_n` est fourni uniquement pour calculer l'indice de branche contenant ce premier. On vérifie ensuite la cellule obtenue.

Ce contrôle teste la cohérence du tableau, mais ne constitue PAS une récupération zero -> premier puisque le premier est lu pour choisir la branche.

| n | gamma | p cible | k(.6) | k(.5) | k(.4) | cellule .6 | cellule .5 | cellule .4 |
|---:|---:|---:|---:|---:|---:|---|---|---|
| 1 | 14.134725141735 | 2 | 2 | 2 | 2 | {2} | {2} | {2} |
| 2 | 21.022039638772 | 3 | 6 | 6 | 6 | {3} | {3} | {3} |
| 3 | 25.010857580146 | 5 | 12 | 12 | 12 | {5} | {5} | {5} |
| 4 | 30.424876125860 | 7 | 18 | 18 | 18 | {7} | {7} | {7} |
| 5 | 32.935061587739 | 11 | 24 | 24 | 24 | {11} | {11} | {11} |
| 6 | 37.586178158826 | 13 | 30 | 30 | 30 | {13} | {13} | {13} |
| 7 | 40.918719012147 | 17 | 36 | 36 | 36 | {17} | {17} | {17} |
| 8 | 43.327073280915 | 19 | 40 | 40 | 40 | {19} | {19} | {19} |
| 9 | 48.005150881167 | 23 | 47 | 47 | 47 | {23} | {23} | {23} |
| 10 | 49.773832477672 | 29 | 52 | 52 | 52 | {29} | {29} | {29} |
| 11 | 52.970321477714 | 31 | 57 | 57 | 57 | {31} | {31} | {31} |
| 12 | 56.446247697063 | 37 | 64 | 64 | 64 | {37} | {37} | {37} |
| 13 | 59.347044002602 | 41 | 69 | 69 | 69 | {41} | {41} | {41} |
| 14 | 60.831778524610 | 43 | 72 | 72 | 72 | {43} | {43} | {43} |
| 15 | 65.112544048082 | 47 | 79 | 79 | 79 | {47} | {47} | {47} |

Résultat :

```text
TARGET_CONDITIONED_SAME_BRANCH = 15/15
TARGET_CONDITIONED_SAME_UNIQUE_PRIME = 15/15
```

Ainsi l'intervention radiale ne change pas le premier du tableau lorsqu'on impose la branche correspondant déjà à ce premier. Il n'y a aucune contradiction ici.

### B. Règle zero-only naturelle : première cellule contenant un premier

On retire maintenant tout premier cible. Une règle déterministe minimale est : parcourir les cellules E44 par ordre croissant et choisir la première qui contient un nombre premier.

Résultat sur les 15 hauteurs et les trois positions radiales :

```text
45/45 -> premier récupéré = 2
```

Cette règle est donc constante et ne récupère pas le tableau `2,3,5,...,47`.

Verdict :

```text
ZERO_ONLY_FIRST_PRIME_BRANCH_IS_MEMBERWISE_RECOVERY = false
```

## Audit de contradiction

Le dépôt prouve déjà une implication structurelle exacte : toute application sur les membres zéros qui est à la fois déterminée par la hauteur et injective est incompatible avec la présence d'un couple réfléchi distinct de même hauteur.

Le tableau conditionné possède la première propriété sur les contrôles OFF : les deux positions radiales de même hauteur aboutissent au même premier cible. Mais il ne fournit pas la seconde propriété, car le premier cible a servi à définir la branche.

Réciproquement, un placement par rang de membre serait injectif, mais un quartet OFF contient deux membres distincts de même hauteur et leur attribuerait deux rangs différents : ce placement n'est donc pas déterminé par la hauteur.

La contradiction exacte recherchée est donc maintenant réduite à un seul objet :

```text
construire, depuis les donnees ZERO + TOUR uniquement, un placement Phi vers les positions premieres
ET prouver sur le MEME Phi :
  HeightDetermined Phi
  Injective Phi
```

ou, de façon équivalente, construire un vrai inverse membre-par-membre du côté premier qui soit un inverse à gauche de ce même placement.

## Côté zéros : défaut interne exact déjà acquis

Un quartet OFF contient deux membres distincts à la même hauteur positive. Dans l'ordre canonique des zéros, cela produit un écart interne de hauteur exactement nul. Le support critique, lui, ne possède pas cette collision de support distinct.

Cette donnée appartient à la grammaire interne des hauteurs des zéros. Elle n'est pas un gap premier et aucun théorème actuel ne l'identifie à un gap premier.

## Côté tour : limite exacte actuelle

Le retour de tour `trueZeroReturnTransport` conserve exactement :

- le défaut radial dans son module ;
- la hauteur dans sa phase.

Mais les égalités connues ne choisissent aucun indice de branche ni aucune position première à partir du zéro seul. La loi de retour ne fournit donc pas encore le placement `Phi` recherché.

## Verdict

```text
PRIME_GRAMMAR_MUTATION_ROUTE = STOPPED
PRIME_GRAMMAR_CANONICAL_AND_IMMUTABLE = true
TARGET_CONDITIONED_TABLE_INVERSION = 15/15 SAME PRIME, BUT CIRCULAR_AS_RECOVERY
ZERO_ONLY_FIRST_PRIME_RULE = CONSTANT_2, REFUTED_AS_MEMBERWISE_RECOVERY
INTERNAL_ZERO_HEIGHT_COLLISION = ACTIVE_ZERO_SIDE_DEFECT
MEMBERWISE_ZERO_TO_PRIME_PLACEMENT = OPEN
HEIGHT_DETERMINED_PLUS_INJECTIVE_SAME_MAP = EXACT_CONTRADICTION_TARGET
RIEMANN_HYPOTHESIS_PROVED = false
```
