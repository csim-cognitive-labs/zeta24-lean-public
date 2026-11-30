# EQ5 — FINITE CAPACITY BACKSOLVER — audit A

**Date : 2026-08-24**

```text
ROLE = STATIC BACKSOLVER / FORMAL ABlation
PROOF_OF_RH = false
```

## Question

Parmi les rigidités finies déjà compilées, existe-t-il déjà une notion de capacité qui rend impossible la coexistence OFF avant d'inventer un nouvel objet ?

## Objets audités

```text
SemanticMirrorPairPrimeWeld.lean
SemanticPairAssemblyWindow.lean
SemanticGrammarHierarchy.lean
Round26ASTerminalJunctionExhaustion.lean
Round27ITrueMirrorOrderedFiberBridge.lean
```

---

## A1 — capacité « une cellule = une réalisation »

**Verdict : RÉFUTÉ FORMELLEMENT.**

Le même `MirrorPairPrimeJunction` possède deux cellules de lignes distinctes telles que :

```text
same prime gap
same transition
same pattern block
same grammar weight
same family-class statement
BUT different source-sensitive refinement entries
```

Donc la grammaire actuelle autorise explicitement plusieurs réalisations source-sensitive distinctes sous les mêmes labels premiers.

Conséquence :

```text
CELL_LABEL_CAPACITY = 1
```

ne peut pas être le missing theorem.

---

## A2 — capacité par unicité du pivot

**Verdict : TROP FAIBLE.**

`SemanticPairAssemblyWindow` prouve :

```text
assemblyPivot is prime
left boundary < pivot < right boundary
pivot is the unique prime strictly between the boundaries
```

Cette unicité porte sur la valeur première au centre du bloc. Elle ne borne pas le nombre de lignes zéro, d'entrées source-sensitive ou de réalisations de paire que le bloc peut porter.

Conséquence :

```text
PRIME_PIVOT_UNIQUENESS
!=
PAIR_REALIZATION_CAPACITY
```

---

## A3 — capacité par pattern/famille/méta-pattern

**Verdict : TROP FAIBLE / ROW-BLIND.**

La hiérarchie grammaticale transporte exactement :

```text
pattern families
meta-pattern
primitive-family occupation profiles
pattern occupation profiles
```

mais ces objets sont fonctions de la reconstruction `(count, position, prime-gap)` et non des gaps verticaux/member-sensitive rows.

Ils peuvent donc être identiques alors que la paire OFF et le zero-gap existent.

Conséquence : une capacité construite uniquement depuis les comptages de patterns/familles ne voit pas le défaut recherché.

---

## A4 — capacité par gap premier strictement positif

**Verdict : MOTEUR D'EXCLUSION MAIS PAS BRIDGE.**

La colonne active possède un vrai `primeGap ≠ 0` alors que le segment miroir possède des gaps de hauteur `0`.

Ces deux faits coexistent déjà sans contradiction dans les types actuels.

Conséquence : le certificat H-P doit créer une relation d'admissibilité entre ces deux dimensions sans poser l'égalité numérique des gaps.

---

## A5 — capacité par ordre de la fibre

**Verdict : ZERO-SIDE FORT, PRIME-SIDE MANQUANT.**

`Round27I` prouve que toute position entre les deux vraies positions miroir reste à la même hauteur et que toutes les arêtes du segment sont nulles.

C'est plus fort qu'un seul témoin de zero-gap : OFF produit un **bloc dégénéré entier**.

Nouvelle formulation de coût possible :

```text
length of same-height block / number of distinct members carried
```

mais aucune borne prime-forced sur cette longueur n'existe actuellement.

---

# Conclusion du backsolver A

Les capacités déjà compilées se séparent en deux classes :

```text
PRIME-SIDE CAPACITY
  uniqueness/order of primes, positive prime gaps, grammar labels
  -> blind to number/value of zero realizations

ZERO-SIDE CAPACITY
  member distinction, same-height block, exact zero-gaps
  -> no prime-forced admissibility bound
```

Le missing theorem est donc réellement une **relation croisée de capacité**, pas une rigidité oubliée dans une seule colonne.

## Forme resserrée de H-P

Le certificat doit consommer au moins UNE quantité de chaque colonne :

```text
ZERO-SENSITIVE:
  number/identity of distinct realizations
  or exact zero-progression
  or source-sensitive refinement difference

PRIME-FORCED:
  genuine block/return
  plus a bound on value/charge/rank/capacity
```

et produire une inégalité jointe.

## Candidats EQ5-B

1. **source-entry rank/capacity** sur la fenêtre de deux transitions ;
2. **return charge conservation** entre entrée et sortie ;
3. **same-height block cost** combiné à la capacité du bloc premier ;
4. **two-base curvature budget** : coût de non-platitude sur les deux extrémités du retour ;
5. **mixed rectangle rank** : rang/déterminant d'un petit tableau `rows × prime endpoints` construit uniquement avec les data déjà existantes.

Le candidat 5 est le plus proche de la leçon E2-pairs : ne pas imposer l'égalité des quatre cases ; chercher une contrainte de rang/déterminant/capacité du rectangle entier.
