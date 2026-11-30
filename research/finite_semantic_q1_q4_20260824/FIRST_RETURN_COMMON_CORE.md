# FIRST-RETURN COMMON CORE — objet commun Q1/Q2/Q4

**Date : 2026-08-24**

Ce document isole le maximum de propriétés déjà réunies sur UN SEUL événement fini. Il ne crée aucune hypothèse terminale.

## Objet canonique

Point d'entrée :

```text
RhGap.SemanticTransportClosure20260821.FullyAlignedSameEventContext
```

Construit depuis un seul vrai zéro positif OFF.

## Propriétés simultanées du même événement

### Paire / fibre

```text
zero = rho
mirror = 1-conj(rho)
zero != mirror
same height
same analytic multiplicity
same common oriented singular datum
ordered rows exact
same-height segment between the two rows
all successive height gaps on that segment = 0
```

### Premier retour

Le contexte choisit :

```text
start = genuine change-family edge in the eventual defect tail
finish = FIRST later prime rank with the same primitive prime residue as start
last = finish-1
```

Minimalité du retour :

```text
all interior prime states are opposite the start state
first and last edges are opposite change orientations
all interior edges are family 0
```

Donc pour `grammarWeight` :

```text
weight(start) = +1 or -1
weight(last)  = -weight(start)
all interior weights = 0
```

### Deux défauts endpoint de la même paire

```text
RowContributionDefect zero mirror start 0
RowContributionDefect zero mirror last 0
```

Les deux sont lus losslessly par les vrais préfixes ordonnés H3.

### Même capture / même grammaire

Le partenariat du contexte capture la liste ordonnée positive complète au même cutoff :

```text
zero in capture
mirror in capture
capture.primeSide = M
capture.primeSide = M^Z
```

Le défaut membre-sensible n'est donc pas dû à une absence de reconstruction du bloc premier.

### Retour grammatical

```text
product (1 - 2*cross n) over [start,finish) = 1
```

Le retour des labels/états est exact.

### Non-retour spectral OFF

Sur le même bloc :

```text
||trueZeroCarrier zero finish|| != ||trueZeroCarrier zero start||
```

Le retour grammatical ne ferme donc pas automatiquement le lift radial.

### Readout métrique

Le même bloc porte :

```text
T_d = [[0, R^(-d)], [R^d, 0]]
M_d = T_d^* T_d - I
    = diag(R^(2d)-1, R^(-2d)-1)
```

Sous OFF, les deux coordonnées de `M_d` ont des signes opposés.

### Naturalité interne interdite

La relation :

```text
S*T_d = T_d*S
```

est déjà prouvée équivalente à `d=0` / criticité. Elle ne peut donc pas être le producteur.

La covariance réelle :

```text
S*T_d = T_-d*S
```

est vraie pour tout `d` et n'a aucune force terminale.

---

# Ce qui manque réellement

Q1, Q2 et Q4 ne demandent plus trois raccords séparés. Ils demandent une propriété supplémentaire DE CE MÊME OBJET.

Forme la plus resserrée :

> Trouver une quantité finie `C(X)` dont la valeur ou une borne est imposée indépendamment par le vrai premier retour `X`, qui consomme aussi une information membre-sensitive du même `X`, et telle que les deux défauts endpoint + le bloc zero-gap + l'hyperbolicité métrique OFF dépassent cette capacité.

Nom de travail :

```text
FIRST-RETURN JOINT CAPACITY INEQUALITY
```

C'est une spécialisation du schéma H-P.

## Données qu'une candidate peut consommer sans nouveau raccord

```text
start / last / finish
prime values at all block positions
prime gaps / families / transitions / pattern
entry and exit state
first-return minimality
weights ±1 at endpoints, 0 inside
both endpoint zeroPrimeStepContribution rows
both endpoint prefix readouts
full captured zero members
common singular datum
block ratio
carrier holonomy direct/reflected
radial metric defect
exact zero-gap segment
```

## Données insuffisantes déjà auditées

```text
labels alone
return word alone
pivot uniqueness alone
cell-label uniqueness
exact reversal naturality
J=0 for the two weighted endpoint defects
Frobenius/radial budget <=2 without an independent prime-side source
```

---

# Nouvelle priorité d'expérience

Au lieu de chercher de nouveaux ponts :

1. cataloguer les quantités du first-return block qui sont **fixées par les premiers** ;
2. exprimer les deux lignes miroir sur exactement ces mêmes quantités ;
3. construire des inégalités jointes à deux incidences / deux lignes ;
4. chercher le minimiseur OFF et le cas d'égalité ;
5. rejeter immédiatement toute candidate dont le minimiseur OFF atteint la borne prime-side ;
6. seulement si l'ensemble OFF devient vide, produire la preuve papier.

Ce `FIRST-RETURN COMMON CORE` est désormais le point de convergence principal de H-M, H-J, H-L, H-E et Q4. H-N/Q3 reste la deuxième route indépendante, hauteur-only.
