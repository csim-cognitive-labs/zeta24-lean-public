# Hypothèses actives — XI × E44 constraint round

Date : 2026-08-26

## Fondation prouvée sur papier

Poser `x = beta - 1/2`, `y=x^2` et

```text
F(x,t) = xi(1/2 + x + i t) = A(y,t) + i x G(y,t).
```

Les symétries exactes de `xi` donnent `F(-x,t)=conj(F(x,t))`. Les équations de Cauchy–Riemann donnent

```text
2 A_y = G_t
A_t = -(G + 2 y G_y).
```

Un zéro OFF doit satisfaire `x != 0`, `A=0`, `G=0`. À un zéro OFF commun,

```text
J(A,G) = 2 A_y^2 + 2 y G_y^2 = |xi'|^2/(2y)
```

pour un zéro simple ; le degré local holomorphe reste positif avec la multiplicité dans le cas multiple.

Cette réduction est `PAPER_PROVED`. Elle ne prouve pas encore l'absence de zéro commun.

---

## H1 — Degré de bord nul sur l'exhaustion OFF

### Énoncé

Pour tout rectangle compact du demi-domaine OFF `0<y<1/4`, choisi sans zéro sur son bord, le degré de la carte `(A,G)` sur le bord est nul.

### Pourquoi cela fermerait

Tous les zéros communs intérieurs ont un degré local positif. Un degré global nul impose donc l'absence de zéro commun OFF.

### Statut

`OPEN / PRIORITY_1`.

### Expérience

15/15 boîtes couvrant les quinze premières hauteurs ont winding numérique nul ; six perturbations des frontières donnent encore zéro.

### Risque

Prouver le degré nul sur une exhaustion globale peut être de force RH si on ne le dérive pas de données de bord indépendantes.

---

## H2 — Interlacement préservé de A et G

### Énoncé

Pour chaque déplacement radial admissible fixé, les zéros en hauteur de `A(y,t)` et de `G(y,t)` s'interlacent strictement et ne coïncident jamais.

### Pourquoi cela fermerait

Un zéro OFF exige une coïncidence `A=G=0` au même `(y,t)`.

### Statut

`OPEN / PRIORITY_1`.

### Expérience

Sur `x=.005..495` et `t=10..70`, 30 sections radiales testées présentent une alternance stricte des zéros A/G ; aucune intersection des contours n'est trouvée. L'écart minimal observé est environ `0.561` en hauteur.

### Route de preuve recherchée

Dériver la préservation d'interlacement depuis les PDE de Cauchy–Riemann, une propriété de variation totale, ou une représentation à noyau déjà présente dans le dépôt.

---

## H3 — Ancrage des courbes A=0 au bord central

### Énoncé

Toute composante de niveau `A=0` dans `0<y<1/4` est une courbe ouverte issue du voisinage de `y=0` et ne forme aucune boucle fermée intérieure.

### Complément nécessaire

Le signe de `G` est transporté sans annulation le long de cette composante.

### Statut

`OPEN / PRIORITY_2`.

### Expérience

Dans le scan `x=.005..495`, `t=10..70`, les 17 composantes A détectées traversent tout le domaine radial et aucune boucle intérieure n'est observée.

---

## H4 — TDD : certificat par jet central

### Type

`TDD / DATA-DRIVEN CONJECTURE / PRIORITY_1`.

### Énoncé

Il existe un ordre fini `N` et des inégalités vérifiables sur les dérivées de

```text
h(t)=xi(1/2+i t)
```

telles que le développement

```text
G_N(y,t)=sum_{n=0}^N (-1)^(n+1) h^(2n+1)(t) y^n/(2n+1)!
```

possède un reste borné assez fortement pour certifier le signe de `G` sur `0<=y<1/4` dans les cellules pertinentes.

### TDD actuel

Entraînement : zéros 1..15. Holdout : zéros 16..30.

- N=0 : 0 erreur de signe train, 0 holdout ; erreur relative max holdout 0.1266.
- N=1 : 0 erreur de signe ; erreur relative max holdout 0.00465.
- N=2 : 0 erreur de signe ; erreur relative max holdout 3.37e-5.

### Condition de passage de TDD à preuve

Il faut prouver une borne analytique du reste indépendante des données d'entraînement et suffisamment uniforme pour exclure `G=0` là où `A=0`.

---

## H5 — Transport du degré par les coordonnées E44

### Énoncé

Le changement de variables `(L,q) -> (x,t)` d'E44 transporte le degré topologique sans créer de zéro ou singularité dans le domaine intérieur admissible. Les contributions du bord peuvent alors être évaluées dans les variables de contacts.

### But

Relier directement la preuve H1 au système de contacts, y compris la frontière compacte `q=0` des zéros triviaux et les frontières intérieures finies.

### Statut

`OPEN / PRIORITY_2`.

### Kill-test

Toute singularité ou changement d'orientation non contrôlé dans le changement de variables doit être isolé explicitement.

---

## H6 — LIBRE : barrière d'interlacement globale

### Type

`FREE_EXPLORATORY / FALSIFIABLE`.

### Idée

Les courbes `A=0` et `G=0` ne sont pas seulement non sécantes sur les données testées : elles formeraient deux foliations alternées du demi-strip, avec ordre vertical invariant lorsque `x` varie de `0` à `1/2`.

### Signature prédite

Aucune permutation de l'ordre des courbes n'est possible sans tangence ou intersection. Les PDE et le Jacobien positif pourraient interdire précisément l'événement de permutation.

### Expérience actuelle

17 composantes A et 16 composantes G dans `10<=t<=70`, aucune intersection ; alternance stricte sur 30 sections radiales.

### Statut

`OPEN / HIGH_VALUE_FREE_HYPOTHESIS`.

---

## H7 — LIBRE : transfert de degré depuis la frontière triviale vers le canal fixe

### Type

`FREE_EXPLORATORY / HIGH_RISK`.

### Idée

Dans les coordonnées compactifiées E44, les zéros triviaux sont sur `q=0`, tandis que le premier zéro intérieur observé est le neuvième point visible et apparaît sur le canal de symétrie `x=0`. Il peut exister un invariant de degré/indice de la fonction de contact qui permet l'entrée d'un zéro intérieur uniquement par ce canal fixe, et non par `x!=0`.

### Pourquoi c'est intéressant

Cette hypothèse utiliserait réellement le changement de régime chiffré du tableau compactifié au lieu de traiter les zéros triviaux et non triviaux comme deux listes sans raccord.

### Kill-test

Si les indices locaux des zéros triviaux et intérieurs ne portent aucune information de raccord, ou si le degré peut entrer par le bord OFF, l'hypothèse est abandonnée.

### Statut

`OPEN / FREE / NOT_USED_AS_PREMISE`.

---

## Classement actuel

```text
P1 H1 boundary degree
P1 H2 preserved interlacing
P1 H4 TDD central-jet certificate
P2 H3 A-curve anchoring + G sign transport
P2 H5 E44 degree transport
FREE H6 global interlacing foliation
FREE H7 compactified boundary degree transfer
```

Aucune hypothèse n'est autorisée comme prémisse terminale avant preuve indépendante.

```text
RIEMANN_HYPOTHESIS_PROVED = false
```
