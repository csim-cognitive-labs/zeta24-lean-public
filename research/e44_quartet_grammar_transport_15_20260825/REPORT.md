# X16 — E44 quartet complet × transport vers premiers × grammaire × Von Mangoldt

Date : 2026-08-25

## Objet

Comparer sur les quinze mêmes hauteurs numériques :

- le membre OFF direct `beta=0.6`,
- le contrôle ON `beta=0.5`,
- le membre OFF réfléchi `beta=0.4`,
- et leurs deux conjugués à hauteur négative,

sans aplatir le quartet et en conservant exactement les règles de comparaison de la campagne multi-étages précédente.

Les membres OFF sont des `COUNTERFACTUAL_NOT_ZETA_ZERO`; seules les hauteurs sont celles des quinze vrais zéros de référence.

## Règles gelées

Pour chaque hauteur, étage `m` et premier canonique `p_n` :

1. choisir la branche `k` uniquement depuis la cellule ON `beta=0.5` contenant `p_n` ;
2. geler ce même `k` pour `beta=0.6` et `beta=0.4` ;
3. utiliser l'intervalle `L < atom <= R` pour premiers et puissances premières ;
4. enregistrer séparément premiers, gaps internes, mot `Transform6`, `DeltaPi`, puissances premières et `DeltaPsi` ;
5. conserver les deux membres conjugués avec la branche `-k-1`, qui reproduit la même cellule géométrique avec orientation inversée ;
6. aucune somme des quatre membres n'est utilisée comme contrainte.

## Résultat à l'étage 1

Sur les quinze hauteurs :

```text
15/15 : signature discrète beta=.6 = beta=.5 = beta=.4
```

La signature comprend :

```text
primes in cell
prime powers in cell
internal gaps
Transform6 word
DeltaPi
DeltaPsi
```

Donc la déformation radiale, bien que visible dans les contacts et dans le défaut E44, ne modifie aucune de ces signatures au premier étage.

Les gaps canoniques autour du premier de rang correspondant sont néanmoins conservés dans chaque ligne comme contexte grammatical. Exemple :

```text
p=23
incoming gap=4
outgoing gap=6
outgoing transition=tau55
```

La ligne `p=31` contient également la puissance première `32=2^5`, de sorte que `DeltaPsi=log(31)+log(2)` pour les trois positions radiales.

Verdict :

```text
STAGE1_OFF_ON_DISCRETE_SIGNATURE_SEPARATION = NONE_15_OF_15_IDENTICAL
```

## Premier événement du côté beta=.6

Premier événement global :

```text
height row = 9
canonical prime = 23
stage = 7
branch = 6
```

ON :

```text
cell = (19.6117678848021599, 31.0075138788567733]
primes = {23,29,31}
gaps = {6,2}
word = {tau55,tau51}
prime powers = {23,25,27,29,31}
DeltaPsi = 12.64482745150298
```

OFF `beta=.6` :

```text
cell = (19.6058124154167715, 30.9980978843015023]
primes = {23,29}
gaps = {6}
word = {tau55}
prime powers = {23,25,27,29}
DeltaPsi = 9.21084024701783378
```

La différence pondérée est exactement la contribution de `31` :

```text
DeltaPsi_ON - DeltaPsi_OFF = log(31)
```

Le même événement est donc simultanément :

- un événement de comptage premier ;
- une perte d'arête grammaticale `29 -> 31` ;
- une perte de lettre `tau51` ;
- un saut Von Mangoldt de poids `log(31)`.

## Premier événement du côté beta=.4 dans Psi

Premier événement `Psi` :

```text
height row = 8
canonical prime = 19
stage = 13
branch = 2
```

ON et OFF contiennent les mêmes premiers :

```text
{11,13,17,19,23}
```

et donc le même mot grammatical :

```text
{tau51,tau15,tau51,tau15}
```

mais le côté OFF `.4` contient en plus :

```text
27 = 3^3
```

Ainsi :

```text
DeltaPsi_OFF - DeltaPsi_ON = log(3)
```

C'est une séparation pondérée sans séparation de la grammaire des seuls premiers.

## Premier événement grammatical du côté beta=.4

Premier événement grammatical global :

```text
height row = 15
canonical prime = 47
stage = 14
branch = 5
```

ON :

```text
primes = {41,43,47,53,59,61,67,71,73,79}
word = {tau51,tau15,tau55,tau55,tau51,tau11,tau15,tau51,tau11}
```

OFF `.4` :

```text
primes = {43,47,53,59,61,67,71,73,79}
word = {tau15,tau55,tau55,tau51,tau11,tau15,tau51,tau11}
```

Le déplacement du bord gauche fait perdre le premier `41`, donc l'arête `41 -> 43` et la lettre `tau51` disparaissent.

## Séparations par ligne avant m=35

```text
beta=.6 : Psi séparé sur 8/15 lignes
beta=.6 : grammaire séparée sur 8/15 lignes
beta=.4 : Psi séparé sur 10/15 lignes
beta=.4 : grammaire séparée sur 8/15 lignes
quartet, au moins un côté : Psi séparé sur 11/15 lignes
quartet, au moins un côté : grammaire séparée sur 10/15 lignes
```

Le fait que certaines lignes ne se séparent pas avant `m=35` n'est pas une absence universelle de séparation ; c'est seulement la borne de cette campagne.

## Quartet complet

Pour chaque cellule de hauteur positive, le membre conjugué de hauteur négative utilise la branche `-k-1` et donne exactement le même ensemble géométrique de points, avec les endpoints inversés.

Donc :

```text
negative height adds no third radial cell
negative height preserves member identity
negative height preserves the arithmetic event
negative height reverses orientation
```

Une perte de premier ou une traversée de puissance première observée dans la fibre positive est donc répliquée comme événement conjugué dans la fibre négative du même quartet.

## Comparaison avec la campagne précédente

La campagne précédente avait montré la séparation miroir `.4/.6` sur la grille multi-étages. X16 ajoute le contrôle central `.5` sur exactement les mêmes branches :

```text
.6 versus .5 : first grammar/Psi event at m=7, row p=23
.4 versus .5 : first Psi event at m=13, row p=19
.4 versus .5 : first grammar event at m=14, row p=47
```

Le contrôle critique n'est donc pas seulement situé géométriquement entre les deux cellules OFF : à étage croissant, chacun des deux côtés peut acquérir une histoire arithmétique différente de la cellule critique.

## Verdict scientifique

```text
STAGE1_OFF_ON_SIGNATURE_LOCK = REFUTED
MULTISTAGE_OFF_0_6_VS_ON = OBSERVED_SEPARATION
MULTISTAGE_OFF_0_4_VS_ON = OBSERVED_SEPARATION
PSI_CAN_SEPARATE_BEFORE_PRIME_GRAMMAR = CONFIRMED_IN_QUARTET_PROTOCOL
PRIME_CROSSING_CHANGES_GAP_WORD = CONFIRMED_BY_EXPLICIT_EVENTS
NEGATIVE_HEIGHT_CONJUGATE_REPLAYS_SAME_ARITHMETIC_EVENT = CONFIRMED
FULL_QUARTET_RETAINED = true
UNIVERSAL_FINITE_STAGE_STATEMENT = NOT_PROVED_BY_EXPERIMENT
CONTRADICTION_FOUND = false
RH_PROVED = false
```

## Verrou après X16

Le point à formaliser n'est plus l'existence d'une déformation mesurable. X16 montre concrètement comment cette déformation devient :

```text
radial displacement
-> boundary crossing
-> prime or prime-power event
-> gap/Transform6 word change or DeltaPsi change
```

Le verrou est désormais de déterminer quelle rigidité de l'assemblage quartet + grammaire canonique interdit, pour un vrai quartet de zéros, que les deux fibres conjuguées portent ces deux histoires radialement séparées tout en reconstruisant une seule histoire première canonique.
