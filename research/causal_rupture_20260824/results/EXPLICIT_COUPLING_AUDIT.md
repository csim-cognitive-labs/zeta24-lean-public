# Audit CR-3 — opération réelle entre `q^-m` et `q^m`

## Les deux lectures

Au point `x=p^m`, la ligne zéro centrée est

```text
centeredTrueZeroRow rho (p^m) = C_rho * q(p,rho)^(-m),
C_rho = -mult(rho)/(rho(rho+1)).
```

Le coefficient Von-Mangoldt centré évalué formellement en `rho` est

```text
Lambda(p^m)*(p^m)^(-rho) = log(p)*p^(-m/2)*q(p,rho)^m.
```

Leur produit pointwise annulerait `q`, mais aucun théorème de formule explicite ne prend ce
produit.

## Opération certifiée

La route réelle du dépôt est globale et linéaire :

```text
{Lambda(n)}
  -- Dirichlet series, Re(s)>1 -->
L(s)=sum Lambda(n)n^(-s)=-zeta'/zeta(s)
  -- multiplication by Perron.f x s=x^s/(s(s+1)) -->
zetaPerronIntegrand x s
  -- contour shift / residue theorem -->
sum_rho -mult(rho)*x^rho/(rho(rho+1)) + trivial/special/boundary terms.
```

Le Mellin bridge `integral psi(x)x^(-s-1) dx=L(s)/s` est l'autre présentation du même
canal global. Aucune évaluation terme-à-terme de la série de Dirichlet à `s=rho` n'est
certifiée dans la bande critique.

## Champs avant/après

| Champ | coefficients prime-side | intégrande global | résidu zéro individuel | route end-to-end prime-power ↔ branche |
|---|---|---|---|---|
| `C_rho` | absent | absent avant contour | présent | non recoverable depuis un coefficient fini |
| zerohood | absent coefficientiel | portée par la singularité de zeta | présente | seulement globale |
| signed `d` | apparaît si l'on évalue formellement en `rho` | encodé dans la position du pôle | préservé dans `x^rho` | pas de pairing `(p,m,branch)` |
| `gamma` | idem | position du pôle | préservée dans la phase | pas de pairing fini |
| branche | aucune sur un coefficient `Lambda(n)` | tous les zéros agrégés | index individuel avant le `tsum` | non |
| `p,m,Lambda` | exacts avant somme | sommés dans `L(s)` | seul `x` subsiste | perdus comme indices séparés |
| `q^m` | factorisation formelle de `n^-rho` | non conservé comme champ | absent | non |
| `q^-m` | absent | produit par `x^s` | apparaît si `x=p^m` | non couplé au `q^m` correspondant |

Ainsi la transformation de Perron conserve `d`, `gamma` et l'identité du zéro dans chaque
terme de résidu avant sommation, mais elle ne conserve pas une identité commune entre ce terme
et un atome prime-power particulier. Les indices `p,m` sont consommés dans la série globale
avant l'extraction du résidu.

```text
GENUINE_Q_COUPLING_OPERATION=GLOBAL_DIRICHLET_MELLIN_THEN_PERRON_CONTOUR_RESIDUE
Q_COUPLING_PRESERVES_SIGNED_D=ZERO_RESIDUE_TERM_ONLY_NOT_END_TO_END
Q_COUPLING_PRESERVES_BRANCH_IDENTITY=ZERO_SIDE_BEFORE_TSUM_ONLY_NOT_PRIME_POWER_PAIRING
```
