# No-go exact — la positivité brute du noyau ne peut pas prouver la monotonie radiale

Date : 2026-08-27

## 1. Forme intégrale

Pour la représentation de Fourier-cosinus centrée

```text
Xi(z) = integral_0^infinity Phi(u) cos(z u) du
```

avec `z=t-i x`, écrire `M(x,t)=|Xi(t-i x)|^2`.

Après symétrisation du double intégral,

```text
M(x,t)
 = 1/2 integral integral Phi(u)Phi(v)
   [ cos(t(u-v))*cosh(x(u+v))
     + cos(t(u+v))*cosh(x(u-v)) ] du dv.
```

Pour `x>0`,

```text
M_y = M_x/(2x)
```

est donc la forme quadratique de noyau

```text
K_x,t(u,v)
 = 1/(4x) * [
     (u+v)*sinh(x(u+v))*cos(t(u-v))
     + (u-v)*sinh(x(u-v))*cos(t(u+v))
   ].
```

## 2. Le noyau n'est pas pointwise positif

À `u=0`, `v>0` :

```text
K_x,t(0,v)
 = v*sinh(x v)*cos(t v)/(2x).
```

Le facteur `v*sinh(xv)/(2x)` est strictement positif. Le signe est donc exactement celui de `cos(tv)`.

Pour des `t,v` tels que `cos(tv)<0`, le noyau est strictement négatif.

Conclusion :

```text
POINTWISE_KERNEL_POSITIVITY = REFUTED_EXACT
```

## 3. Le noyau n'est pas positif-semidefini en tant que noyau universel

On a

```text
K_x,t(0,0)=0.
```

Un noyau positif-semidefini réel doit satisfaire, pour chaque paire de points, la positivité de la matrice principale 2x2, donc

```text
|K(0,v)|^2 <= K(0,0)*K(v,v)=0.
```

Cela forcerait `K(0,v)=0` pour tout `v`.

Mais la formule précédente donne `K(0,v) != 0` dès que `v>0` et `cos(tv)!=0`.

Donc

```text
UNIVERSAL_PSD_KERNEL = REFUTED_EXACT.
```

## 4. Conséquence scientifique

La positivité numérique observée de

```text
M_y = integral integral Phi(u)Phi(v) K_x,t(u,v) du dv
```

ne peut pas être obtenue en oubliant la forme précise de `Phi`.

Une preuve éventuelle doit utiliser une propriété spécifique du noyau de Riemann `Phi` : relation modulaire, identité différentielle, transformée spéciale, ou une autre rigidité exacte. La simple positivité `Phi>=0` est insuffisante.

Ce no-go élimine un faux raccourci sans réfuter la route de monotonie radiale elle-même.

`RIEMANN_HYPOTHESIS_PROVED = false`
