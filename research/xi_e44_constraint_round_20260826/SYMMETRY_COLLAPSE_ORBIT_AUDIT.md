# Audit — théorie de collapse par symétrie de l'orbite

Date : 2026-08-26

## 1. Théorie utilisateur

Intuition testée : un zéro hors ligne, soumis à l'annulation de zêta et à ses symétries, pourrait être transformé en un objet de coordonnées nulles/centrales, éventuellement interprétable comme un état sans énergie.

## 2. Distinction fondamentale

`zeta(rho)=0` signifie : la valeur de la fonction au point `rho` est zéro.

Cela ne signifie jamais que l'entrée `rho` devient le point `0` ni qu'elle est déplacée par zêta.

La symétrie agit sur les POINTS de l'orbite ; zêta s'annule séparément en chacun de ces points.

Un OFF véritable aurait, en coordonnées centrées `w=s-1/2`, quatre membres :

```text
 x + i gamma
-x + i gamma
 x - i gamma
-x - i gamma
```

avec `x = beta-1/2`.

## 3. Ce qui collapse réellement

### Même hauteur

La moyenne des deux membres à même hauteur est :

```text
( x+i gamma + (-x+i gamma) ) / 2 = i gamma.
```

Donc la symétrie annule exactement le déplacement RADIAL moyen, mais conserve la hauteur.

En coordonnées originales, leur milieu est :

```text
1/2 + i gamma.
```

### Quartet complet

La somme des quatre coordonnées centrées vaut exactement zéro :

```text
(x+i gamma)+(-x+i gamma)+(x-i gamma)+(-x-i gamma)=0.
```

Le barycentre original du quartet est donc exactement `1/2`.

Ceci est vrai pour tout quartet OFF. Le barycentre ne distingue donc pas RH.

Statut :

```text
FIRST_MOMENT_COLLAPSE = EXACT_ALGEBRA
FIRST_MOMENT_AS_RH_DETECTOR = REFUTED
```

## 4. Ce qui NE collapse PAS : dispersion radiale

La somme des carrés des déplacements radiaux des quatre membres vaut :

```text
4*x^2.
```

Elle est :

```text
0  iff x=0 iff beta=1/2,
>0 iff beta != 1/2.
```

Ainsi la symétrie détruit le SIGNE de la déviation mais conserve son MODULE au second ordre.

Ceci rejoint exactement le changement de variable actif du programme :

```text
y = x^2.
```

Le quotient naturel par le miroir ne transforme donc pas un OFF en `y=0` ; il transforme `+x` et `-x` en la même coordonnée POSITIVE `y=x^2`.

## 5. Énergie totale centrée

Si l'on appelle énergie géométrique totale la somme des carrés des distances des quatre membres au centre, on obtient :

```text
4*(x^2 + gamma^2).
```

Pour un zéro non trivial, `gamma != 0`, déjà prouvé dans le dépôt.

Cette énergie ne peut donc jamais être nulle, même sur la ligne critique.

Statut :

```text
FULL_COORDINATE_BLACK_HOLE_ZERO_ENERGY = REFUTED
```

En revanche l'énergie RADIALE seule `4*x^2` est nulle exactement sur la ligne. Elle est un détecteur exact, mais son annulation universelle est RH-strength tant qu'une raison indépendante ne la force pas.

## 6. Polynôme canonique du quartet centré

Le quartet centré possède le facteur polynomial pair :

```text
P(z)
 = (z-(x+i gamma))(z+(x+i gamma))
   (z-(x-i gamma))(z+(x-i gamma))
 = z^4 + 2*(gamma^2-x^2)*z^2 + (x^2+gamma^2)^2.
```

En posant `u=z^2`, le discriminant du facteur quadratique est :

```text
Delta = -16*x^2*gamma^2.
```

Pour `gamma != 0` :

```text
Delta = 0  iff x=0,
Delta < 0  iff x!=0.
```

Interprétation :

- sur la ligne, les deux racines en `u` se confondent sur l'axe réel négatif ;
- hors ligne, elles se séparent en une paire complexe conjuguée.

Cette reformulation est exacte mais n'est pas encore une preuve : imposer `Delta>=0` à chaque facteur de l'orbite serait déjà une propriété de type RH.

## 7. Kill-test exact : symétrie + zerohood ne forcent pas le centre

Considérer, dans les coordonnées centrées, le polynôme entier

```text
F(z)=((z-i*gamma)^2-x^2)*((z+i*gamma)^2-x^2)
```

avec `x != 0`, `gamma != 0`.

Il possède exactement les quatre zéros

```text
x+i gamma, -x+i gamma, x-i gamma, -x-i gamma.
```

Il est pair et à coefficients réels : il possède donc exactement les mêmes symétries géométriques de réflexion centrale et de conjugaison que l'orbite xi centrée.

Pourtant :

```text
F(i*gamma)=x^2*(x^2+4*gamma^2) != 0.
```

Donc les deux zéros de même hauteur `+/-x+i gamma` ne forcent PAS un zéro au centre `i gamma`.

Conclusion :

```text
SYMMETRY + ENTIRENESS + QUARTET ZEROHOOD -> CENTER ZERO
```

est faux génériquement.

Toute fermeture doit exploiter une propriété SPECIFIQUE de xi/zêta au-delà de la seule symétrie analytique.

## 8. Hadamard : ce que le dépôt apporte réellement

Le dépôt possède déjà la factorisation exacte de Hadamard de `riemannXi`, ainsi que l'identité de cancellation de la paire genus-one `alpha,-alpha` :

```text
hadamardFactor(w/alpha) * hadamardFactor(w/(-alpha))
 = 1 - w^2/alpha^2.
```

Ceci est parfaitement adapté au quartet centré : les quatre membres se regroupent en deux paires `+/-alpha` et `+/-conj(alpha)`.

Mais cette factorisation, seule, accepte aussi bien `Re(alpha)=0` que `Re(alpha)!=0`. Elle encode les zéros existants ; elle ne les force pas sur l'axe imaginaire.

Ainsi :

```text
HADAMARD_FACTORIZATION_ALONE_EXCLUDES_OFF = false
```

Pour fermer H22, il faudrait une propriété indépendante supplémentaire des facteurs ou des coefficients globaux qui force chaque paire carrée à avoir une racine réelle négative. Cette propriété doit être auditée car elle risque fortement d'être une reformulation de RH/Laguerre-Pólya.

## 9. Hypothèses nouvelles

### H20 — collapse du premier moment

Le miroir annule tous les moments impairs radiaux de l'orbite.

Statut : `PAPER_PROVED_ALGEBRA / NOT_A_DISCRIMINANT`.

### H21 — énergie radiale résiduelle

Le premier invariant miroir non trivial est `x^2`; tout OFF laisse donc une énergie radiale strictement positive après le collapse du premier moment.

Statut : `PAPER_PROVED_ALGEBRA / DETECTOR_ONLY`.

### H22 — rigidité du facteur d'orbite dans la variable carrée

Hypothèse libre : une propriété indépendante des coefficients globaux de xi, de son produit de Hadamard ou d'un noyau E44/XI pourrait interdire les facteurs d'orbite dont le discriminant en `u` est négatif.

Statut : `OPEN_FREE_HIGH_VALUE`, avec risque élevé de reformulation RH/Laguerre-Pólya. Toute route doit passer un audit de force avant usage.

### H23 — collapse total sans énergie

Statut : `REFUTED` si l'énergie inclut la hauteur, car tout zéro non trivial a hauteur non nulle.

### H24 — quotient miroir comme origine radiale

Statut : `REFUTED_AS_STATED`.

Le quotient par le miroir identifie `x` et `-x`, mais leur classe est `x^2`; elle n'est l'origine que lorsque `x=0`.

### H25 — zéro central forcé par paire OFF à même hauteur

Statut : `REFUTED_GENERICALLY` par le polynôme entier symétrique ci-dessus.

Une version spécifique à xi reste logiquement possible mais doit reposer sur une propriété supplémentaire identifiée et indépendante.

## 10. Expérience numérique illustrative au premier gamma

Pour `gamma=14.134725141734693` :

```text
beta=0.50  radial energy = 0
beta=0.51  radial energy = 0.0004
beta=0.60  radial energy = 0.04
beta=0.90  radial energy = 0.64
```

L'énergie totale centrée reste environ `799` dans tous les cas car elle est dominée par la hauteur ; elle n'est jamais nulle.

Le discriminant de l'orbite en `u` vaut :

```text
beta=0.50 : 0
beta=0.51 : ~ -0.319665
beta=0.60 : ~ -31.96647
beta=0.90 : ~ -511.46356
```

## 11. Conséquence pour le verrou A/G

Cette théorie explique pourquoi la variable correcte est `y=x^2` : la symétrie élimine le signe radial mais pas la distance radiale.

Un OFF ne disparaît donc pas dans le quotient ; il devient un point `y>0` où les deux canaux XI devraient s'annuler simultanément.

La fermeture reste : dériver une raison indépendante interdisant cette annulation commune pour `y>0`.

```text
RIEMANN_HYPOTHESIS_PROVED = false
```
