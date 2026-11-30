# E66 — 15 vrais zéros : régime trivial/non trivial, beta fixe observé et progression de T

Date : 2026-09-13

## Règle

TRUE-ZETA-ZERO-ONLY. Aucun OFF synthétique.

Cette note sépare strictement :
- les faits analytiques universels de zêta ;
- les faits finis établis par les 15 vrais zéros ;
- ce qui serait déjà équivalent à RH.

## 1. Deux régimes analytiques, pas une trajectoire continue

### Régime trivial

Les zéros triviaux sont `s=-2n` :

```text
T = Im(s) = 0
beta = Re(s) = -2n < 0
```

Ils sont des zéros réels produits par la structure de l'équation fonctionnelle (facteur trigonométrique/gamma). Le miroir fonctionnel `1-conj(s)` n'est pas interne à cette famille.

### Régime non trivial

Un zéro non trivial vérifie :

```text
zeta(beta+iT)=0
0 < beta < 1
T != 0
```

La conjugaison et le miroir fonctionnel sont internes au régime :

```text
(beta,T) -> (beta,-T)
(beta,T) -> (1-beta,T)
```

Le changement de régime est donc simultané : `T=0 -> T!=0`, beta quitte l'axe réel négatif et entre dans la bande `(0,1)`, le miroir devient interne et la géométrie finie à deux contacts devient définie.

La loi de cellule

```text
log(C_+/C_-) = pi/T
```

rend cette séparation géométriquement singulière : `T=0` n'est pas une valeur ordinaire du mécanisme à deux contacts.

## 2. Ce que montrent exactement les 15 vrais zéros

Pour les 15 membres gelés :

```text
beta_i = 1/2  pour i=1,...,15
```

Donc sur les 14 transitions observées :

```text
Delta beta_i = 0  (14/14)
```

Les hauteurs sont strictement croissantes :

| transition | Delta T |
|---:|---:|
| Z1->Z2 | 6.887314497037 |
| Z2->Z3 | 3.988817941374 |
| Z3->Z4 | 5.414018545714 |
| Z4->Z5 | 2.510185461880 |
| Z5->Z6 | 4.651116571086 |
| Z6->Z7 | 3.332540853322 |
| Z7->Z8 | 2.408354268768 |
| Z8->Z9 | 4.678077600252 |
| Z9->Z10 | 1.768681596505 |
| Z10->Z11 | 3.196489000042 |
| Z11->Z12 | 3.475926219349 |
| Z12->Z13 | 2.900796305539 |
| Z13->Z14 | 1.484734522007 |
| Z14->Z15 | 4.280765523472 |

Ainsi :

```text
DELTA_BETA_ZERO = 14/14
DELTA_T_POSITIVE = 14/14
```

C'est une propriété finie des 15 vrais zéros, pas une preuve universelle.

## 3. Quelle force de zêta est réellement en jeu ?

L'équation fonctionnelle impose la symétrie

```text
rho -> 1-conj(rho).
```

La ligne `beta=1/2` est exactement l'ensemble des points fixes de cette involution. Pour chacun des 15 zéros observés, être sur cette ligne signifie que le miroir de même hauteur ne crée pas un second membre : le membre est son propre miroir fonctionnel.

Ce fait explique pourquoi, dans l'échantillon ON, les membres successifs se distinguent par `T` et non par beta.

Mais l'équation fonctionnelle seule ne prouve pas que tout zéro non trivial est un point fixe. Affirmer universellement que beta ne varie jamais dans le régime non trivial est RH elle-même.

La formulation scientifique correcte est donc :

```text
OBSERVATION_FINIE:
  beta_1=...=beta_15=1/2 et T_1<...<T_15.

THEOREME_CLASSIQUE:
  si beta != 1/2 pour un vrai zéro, alors un second vrai zéro distinct existe à la même hauteur avec beta'=1-beta.

QUESTION_RH:
  cette seconde possibilité est-elle compatible avec toute la structure zêta + prime reconstruite ?
```

## 4. Lien avec E65/Chebyshev

E65 montre simultanément, pour chacun des 15 membres :

```text
p^- < C_- < p < C_+ < p^+
```

et le seul premier franchi entre `C_-` et `C_+` est le pivot canonique `p` (15/15). Donc lorsque `T` passe d'un vrai zéro ON au suivant tout en gardant beta=1/2, la cellule membre-sensible migre d'un événement premier canonique au suivant dans la série observée.

Cela ne prouve pas que `T` seul détermine universellement le pivot. Cela montre que, dans les 15 vrais événements validés, la progression réelle est portée par les hauteurs tandis que la coordonnée radiale reste exactement centrale.

## 5. Conséquence pour le TDD OFF

Un vrai OFF ne doit jamais être simulé par `T=T_i` et beta artificiel. Le seul objet légal est un vrai zéro `rho` satisfaisant zeta(rho)=0. Si beta != 1/2, zêta fournit elle-même le vrai miroir distinct `1-conj(rho)` à la même hauteur.

La contradiction recherchée doit donc comparer :

```text
ON observé : point fixe du miroir, un membre par hauteur observée, beta=1/2, T change ;
OFF hypothétique vrai : orbite miroir à deux membres distincts à T identique, beta et 1-beta.
```

et demander si la seconde structure peut être raccordée à l'événement premier canonique avec la même provenance analytique que la première.

## Verdict

```text
TRIVIAL_NONTRIVIAL_IS_REAL_REGIME_CHANGE = true
TRIVIAL_TO_NONTRIVIAL_IS_NOT_CONTINUOUS_BETA_EVOLUTION = true
BETA_FIXED_TO_HALF_ON_TRUE15 = 15/15
DELTA_BETA_ZERO_ON_TRUE15 = 14/14
DELTA_T_POSITIVE_ON_TRUE15 = 14/14
UNIVERSAL_BETA_FIXED_THEOREM = false (would be RH)
SYNTHETIC_OFF_ALLOWED_AS_RH_EVIDENCE = false
```
