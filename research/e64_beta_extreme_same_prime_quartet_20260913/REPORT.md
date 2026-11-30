# E64 — enveloppe beta extrême, collision miroir sur le même premier, quartet complet

Date : 2026-09-13

## Statut

Cette note formalise mathématiquement une propriété géométrique de la Tour et rejoue les 15 événements E60 aux limites de la bande critique. Elle ne déclare aucun point OFF contrefactuel comme zéro de zêta et ne constitue pas une prémisse RH.

Le but est de distinguer trois faits :

1. deux cellules miroir de même hauteur se recouvrent nécessairement ;
2. un premier canonique donné peut appartenir aux deux cellules, et même à toutes les cellules obtenues quand beta parcourt `(0,1)` ;
3. ce deuxième fait dépend de la position interne de l'événement dans la cellule et n'est pas automatique pour tout événement à l'étage unitaire.

## 1. Cellule tangentielle à hauteur fixée

Pour `T>0`, `0<beta<1`, une occurrence `k` et une cellule unitaire :

```text
phi_T(beta) = atan(T/beta)
L_beta      = exp((phi_T(beta)+k*pi)/T)
R_beta      = exp((phi_T(beta)+(k+1)*pi)/T)
I_beta      = (L_beta,R_beta]
```

La largeur logarithmique est indépendante de beta :

```text
log R_beta - log L_beta = pi/T.
```

Sur `(0,1)`, `phi_T(beta)` est strictement décroissante et ses limites sont :

```text
beta -> 0+ : phi_T(beta) -> pi/2
beta -> 1- : phi_T(beta) -> atan(T).
```

Donc toute la cellule se translate monotoniquement vers la gauche quand beta augmente.

## 2. Déplacement miroir maximal

Pour le miroir fonctionnel `beta* = 1-beta`, les deux cellules ont la même largeur. Leur translation logarithmique relative vaut :

```text
Delta_log(beta,T)
  = (phi_T(1-beta)-phi_T(beta))/T.
```

La différence de phase peut être écrite :

```text
phi_T(1-beta)-phi_T(beta)
  = atan( T*(2*beta-1) / (T^2 + beta*(1-beta)) ).
```

Elle s'annule exactement à `beta=1/2` et change de signe avec `2*beta-1`.

Sur tout `0<beta<1` :

```text
|phi_T(1-beta)-phi_T(beta)| < pi/2 - atan(T) = atan(1/T) < pi/2.
```

Donc :

```text
|Delta_log(beta,T)| < atan(1/T)/T < 1/T^2.
```

Rapporté à la largeur unitaire `pi/T`, la translation maximale représente moins de :

```text
atan(1/T)/pi
```

de la largeur de cellule.

Pour les hauteurs zêta historiques, ce rapport est déjà très petit :

```text
T=14.134725... : déplacement maximal < 2.2483 % de la largeur
T=25.010857... : déplacement maximal < 1.2721 %
T=65.112544... : déplacement maximal < 0.4889 %
```

Par conséquent deux cellules miroir de même occurrence se recouvrent toujours très largement. Le fait qu'elles puissent contenir le même premier est donc géométriquement naturel, non paradoxal.

## 3. Intersection de TOUTES les cellules beta dans (0,1)

Comme les deux bords décroissent avec beta, l'intersection de toutes les cellules de la même occurrence `k` est exactement l'enveloppe extrême :

```text
I_all(T,k)
 = intersection_{0<beta<1} I_beta
 = ( exp((pi/2+k*pi)/T),
     exp((atan(T)+(k+1)*pi)/T) ].
```

Cette intersection est toujours non vide car :

```text
pi/2 - atan(T) < pi.
```

Sa largeur logarithmique est :

```text
(pi - (pi/2-atan(T)))/T
```

soit une fraction :

```text
1 - atan(1/T)/pi
```

de la cellule unitaire entière.

Ainsi, pour un premier canonique `p` associé à cette occurrence :

```text
p in I_all(T,k)
```

implique immédiatement :

```text
forall beta in (0,1), p in I_beta,
```

et donc en particulier :

```text
p in I_beta and p in I_(1-beta).
```

C'est le théorème géométrique exact derrière la collision « deux cellules distinctes, même premier ».

## 4. Forme en coordonnée interne

Fixons la cellule ON `beta=1/2` et posons :

```text
phi0  = atan(2*T)
lambda = T*log(p) - (phi0 + k*pi).
```

Lorsque `p` appartient à la cellule ON unitaire, `0 < lambda <= pi`.

Le premier appartient à toutes les cellules beta de `(0,1)` si et seulement si :

```text
pi/2 - phi0 < lambda
and
lambda <= pi + atan(T) - phi0.
```

Autrement dit le premier ne doit pas se trouver dans les deux très minces bandes de bord balayées par la translation beta.

## 5. Rejeu exact des 15 événements E60 aux deux limites beta

Les 15 tuples `(T,p,k)` sont ceux du script E60 ; le premier est seulement testé contre l'enveloppe géométrique, il ne sert pas à produire `k`.

À l'étage unitaire :

```text
EVENTS = 15
PIVOT_IN_ALL_BETA_CELLS = 14/15
```

Le seul cas qui n'est pas universel sur tout `(0,1)` est :

```text
Z3
T = 25.010857580145688...
p = 7
k = 14
```

Son intersection beta-extrême vaut numériquement environ :

```text
(6.180089344718205..., 6.996038931939844...]
```

et ne contient donc pas `7`.

L'égalité de bord est atteinte pour :

```text
beta_crit ~= 0.6455366845521.
```

Pour une paire miroir `beta,1-beta`, les DEUX cellules unitaires contiennent le premier 7 exactement dans la fenêtre symétrique correspondante :

```text
1-beta_crit <= beta <= beta_crit
```

c'est-à-dire approximativement :

```text
0.3544633154479 <= beta <= 0.6455366845521.
```

Cela explique exactement les deux exceptions E60 :

```text
beta=.25 / mirror=.75
beta=.10 / mirror=.90
```

alors que `.40/.60`, `.45/.55`, `.49/.51` restent dans la zone commune.

Donc E60 n'était pas un artefact : ses 73/75 collisions unitaires suivent exactement la géométrie tangentielle aux limites.

## 6. Stage 2 : présence du même pivot versus unicité

Si on élargit à deux largeurs tangentielles (`m=2`) en gardant la même occurrence de départ, les 15 pivots historiques appartiennent à l'intersection beta-extrême :

```text
PIVOT_IN_ALL_BETA_STAGE2 = 15/15.
```

Mais l'intersection commune n'est plus singleton dans 3 cas :

```text
Z6  : intersection contient 17 et 19
Z9  : intersection contient 29 et 31
Z12 : intersection contient 41 et 43
```

Conclusion : « même pivot présent » et « unique premier dans la cellule » sont deux propriétés différentes. L'élargissement artificiel ne doit pas être utilisé pour créer une fausse unicité.

## 7. Quartet complet — correction de typage

Pour un vrai zéro OFF hypothétique :

```text
rho       = beta + i*T
rho_star  = (1-beta) + i*T
conj_rho  = beta - i*T
one-rho   = (1-beta) - i*T.
```

Si `0<beta<1`, le miroir a aussi une partie réelle dans `(0,1)`. Le signe négatif apparaît sur la HAUTEUR sous conjugaison, pas sur beta.

Sur la ligne critique, les deux membres de chaque hauteur se confondent :

```text
beta=1/2 => rho_star=rho
```

et le système se réduit aux deux supports conjugués `1/2 +/- iT`.

Hors ligne, les quatre membres sont distincts : deux à `+T`, deux à `-T`.

Le replay E44 a déjà vérifié que sous conjugaison la même cellule géométrique est retrouvée avec orientation inverse (`k -> -k-1`). Ainsi l'information nouvelle de OFF n'est pas « quatre premiers indépendants », mais :

```text
à +T : deux membres radialement distincts sur deux cellules très proches ;
à -T : les deux mêmes supports géométriques avec orientation conjuguée.
```

Le quartet DOUBLE donc la multiplicité membre-sensible par hauteur signée par rapport au cas critique. Cette scission 1->2 doit être conservée dans tout test de compatibilité avec M^Z=M.

## 8. Conséquence pour la route collision

La géométrie permet maintenant d'énoncer proprement deux niveaux.

### Niveau A — collision géométrique, prouvable par enveloppe

Pour un événement `(T,k,p)` satisfaisant `p in I_all(T,k)` :

```text
forall beta in (0,1):
  p appartient aux cellules de beta et de 1-beta.
```

Si la cellule est singleton pour chacune de ces lectures, alors les deux membres ont nécessairement le même premier central.

### Niveau B — contradiction membre-sensible, NON encore dérivée

Même premier central ne suffit pas seul à RH. Il faut encore une loi indépendante interdisant que deux membres distincts de la fibre miroir soient portés par le même événement premier canonique, ou une observable fibrée injective conservée par l'événement.

Le comparator RHV3 signale actuellement que l'injectivité de `nCarrierCentralPrime` n'est pas produite inconditionnellement ; l'ancien théorème historique dépendait de `PCanonicalPlaceIsMemberIndex`.

La piste OrbitStep / Perron pair-first reste donc active en parallèle : elle peut fournir une observable plus riche que la seule valeur première et potentiellement distinguer/reconstruire la paire `{beta,1-beta}` sur le même événement.

## 9. Cibles Lean exactes proposées

A formaliser dans le corpus actif, sans prémisse RH :

```text
thm_phase_monotone_in_beta
thm_sameHeight_betaCell_logWidth
thm_mirrorPhaseGap_abs_lt_atan_inv_height
thm_sameOccurrence_mirrorCells_overlap
thm_allBetaCell_intersection_extremes
thm_prime_mem_allBetaCells_of_extremeMargins
thm_mirror_pair_samePrime_of_extremeMargins_and_singleton
```

Le dernier théorème doit être CONDITIONNEL uniquement aux données locales réellement nécessaires : appartenance du premier à l'enveloppe extrême et singleton des deux vraies cellules. Il ne doit pas recevoir `PMirrorCollision`, RH, une égalité de contacts ou une injectivité du premier comme prémisse.

## 10. Verdict

```text
MIRROR_CELLS_OVERLAP_FOR_ALL_BETA = EXACT_GEOMETRY
ALL_BETA_COMMON_INTERSECTION = EXACT_GEOMETRY
E60_UNIT_COLLISION_EXPLAINED_BY_BETA_ENVELOPE = TRUE
E60_UNIT_COLLISION_UNIVERSAL_ALL_15_EVENTS = FALSE (14/15)
Z3_PAIR_SAFE_BETA_WINDOW ~= [0.3544633154,0.6455366846]
FULL_QUARTET_REQUIRED = TRUE
QUARTET_CREATES_TWO_UPPER_AND_TWO_LOWER_MEMBERS = TRUE
QUARTET_CREATES_FOUR_INDEPENDENT_PRIME_EVENTS = FALSE
SAME_PRIME_ALONE_CLOSES_RH = FALSE
PAIR_FIRST_ORBITSTEP_ROUTE = STILL_ACTIVE
LEAN_FINAL_RH_CERTIFIED = FALSE
```
