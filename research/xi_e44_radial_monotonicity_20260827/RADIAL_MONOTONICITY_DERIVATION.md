# Xi/A-G — réduction unique par monotonie radiale

Date : 2026-08-27

## 1. Objet unique

Écrire

```text
F(x,t) = xi(1/2 + x + i t)
y = x^2
F = A(y,t) + i*x*G(y,t)
```

et définir

```text
M(y,t) = |F(x,t)|^2 = A(y,t)^2 + y*G(y,t)^2.
```

`M` est une quantité scalaire non négative. Elle ne compte pas les zéros, ne suppose pas RH et ne dépend d'aucun point synthétique.

## 2. Identité exacte avec le phase-speed A/G

Les PDE déjà dérivées sont

```text
2*A_y = G_t
A_t = -(G + 2*y*G_y).
```

Donc

```text
M_y
 = 2*A*A_y + G^2 + 2*y*G*G_y
 = A*G_t - G*A_t.
```

Ainsi la quantité appelée `phase_speed_t` dans la campagne unifiée est exactement `M_y`.

Lorsque `F != 0`, si `theta=arg(F)`, alors

```text
theta_t = x * M_y / M.
```

Pour `x>0`, le signe de la rotation de phase est donc exactement le signe de la pente radiale du module carré.

## 3. Valeur sur le bord central

Avec

```text
h(t)=xi(1/2+i t),
```

on a au centre

```text
A(0,t)=h(t)
G(0,t)=-h'(t)
G_t(0,t)=-h''(t)
A_t(0,t)=h'(t).
```

Par conséquent

```text
M_y(0,t)=h'(t)^2-h(t)*h''(t).
```

C'est le premier discriminant de Laguerre de la fonction centrale. Ceci est une identité, pas une hypothèse de signe.

## 4. Signature locale obligatoire d'un zéro OFF

Soit un vrai zéro non trivial strictement à droite du centre

```text
s0 = 1/2 + a + i*gamma,
a>0,
```

de multiplicité analytique `m>=1`.

Par factorisation locale holomorphe, sur la droite de hauteur `gamma`, il existe une fonction analytique `g`, non nulle au zéro, telle que

```text
xi(1/2+x+i*gamma) = (x-a)^m * g(x)
```

pour `x` proche de `a`.

Donc

```text
|xi(1/2+x+i*gamma)|^2
 = (x-a)^(2m) * |g(x)|^2.
```

En dérivant par rapport à `x`, on factorise

```text
M_x = (x-a)^(2m-1) * [2m*|g(x)|^2 + (x-a)*Q(x)]
```

avec le crochet strictement positif dans un voisinage suffisamment petit de `a`, car `g(a) != 0`.

Pour `x<a` suffisamment proche de `a`, la puissance `2m-1` est impaire et négative. Ainsi

```text
M_x < 0.
```

Comme `y=x^2` et `x>0`,

```text
M_y = M_x/(2x) < 0.
```

### Conséquence exacte

Tout vrai zéro OFF droit, de multiplicité quelconque, force l'existence d'une zone immédiatement à sa gauche où `M_y<0`.

Par symétrie, tout OFF gauche possède un partenaire droit à la même hauteur. Il suffit donc d'exclure `M_y<0` sur le demi-strip droit.

## 5. Critère terminal unique

Le statement

```text
forall y in [0,1/4), forall t>0, M_y(y,t) >= 0
```

implique l'absence de tout zéro non trivial OFF.

Preuve sémantique : un OFF exigerait, par la factorisation locale précédente, une région de pente radiale négative. Cela contredit la non-négativité globale.

Cette route traite automatiquement :

- les deux côtés par réflexion ;
- les multiplicités ;
- les tangences ;
- les collisions A/G ;
- le suivi des branches ;
- le comptage de contour.

Elle remplace donc comme cible de recherche les nombreuses variantes séparées H2/H3/H6/H7/H36.

## 6. Ce qui n'est PAS démontré

La non-négativité universelle de `M_y` n'est pas prouvée dans ce document.

Elle est une cible forte. Elle ne doit pas être insérée comme prémisse dans une preuve RH puis réutilisée comme conclusion.

Le rôle des expériences est uniquement de déterminer si cette cible mérite une tentative analytique directe spécifique à xi.

`RIEMANN_HYPOTHESIS_PROVED = false`
