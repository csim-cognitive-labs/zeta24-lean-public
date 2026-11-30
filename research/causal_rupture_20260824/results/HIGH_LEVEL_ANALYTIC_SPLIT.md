# Split analytique des étages élevés

## Verdict

```text
HIGH_LEVELS_ANALYTICALLY_REGULAR_AT_RIGHT_HALF_ZERO=true
M1_SIMPLE_PRIME_CHANNEL_IS_SINGULAR_REMAINDER=only_global_statement
```

## Ledger coefficient/domaine

| Composant | Étages | Objet brut | Convergence | Analyticité | Pôle à un zéro droit | Source |
|---|---:|---|---|---|---|---|
| `theta` | `m=1` | somme `log p`, `p<=x` | Mellin si `Re(s)>1` | continuation définie globalement par soustraction | oui, globalement | CT/CU/CP |
| `psi-theta` | exactement `m>=2` | `sum_{m>=2} theta(x^(1/m))` | Mellin si `Re(s)>1/2` | `AnalyticAt` si `Re(s)>1/2` | non | Mathlib `psi_eq_theta_add_sum_theta`, CO |
| `psi` | `m>=1` | somme de `Lambda(n)` | Dirichlet/Mellin si `Re(s)>1` | `-zeta'/zeta` méromorphe | oui aux zéros | ZetaLogDerivVonMangoldt, CT |
| canal simple continué | reste après correction `m>=2` | `-zeta'/zeta-s*primePowerCorrectionMellin` | égale la somme des premiers simples si `Re(s)>1` | méromorphe si `Re(s)>1/2` | ordre `-1` à un vrai zéro droit | CP/CU |

L'identification des niveaux élevés n'est pas inférée du nom de la correction. Elle compose :

1. la définition `thetaPsiPrimePowerCorrection=psi-theta`;
2. `Chebyshev.psi_eq_theta_add_sum_theta`, qui sépare le terme `m=1` et les dilatations
   `m>=2` avec coefficient `log p`;
3. `primePowerCorrectionMellin_eq_integral`;
4. `primePowerCorrectionMellin_analyticOn_right_half_plane`.

## Conséquence causale

À `Re(rho)>1/2`, la correction entière `m>=2` est analytique. Ainsi
`(s-rho)*s*primePowerCorrectionMellin(s) -> 0`; elle ne crée ni n'annule la partie
principale `-mult(rho)/(s-rho)`. Une amplification de `q^m` à `m=10^6` ne change pas ce
fait : le caractère centré seul peut croître, mais l'atome complet a les modules

```text
log(p)*p^(-m(1/2+d)) et log(p)*p^(-m(1/2-d)),
```

qui décroissent tous deux pour `|d|<1/2`. L'étage élevé appartient déjà à la correction
analytique, indépendamment de sa séparation radiale relative.

Le statut `m=1` reste global : le dépôt prouve que le canal simple-prime continué porte le
pôle, pas qu'un premier individuel ou un coefficient fini particulier est singulier.

## Replay exploratoire

Le fichier `raw/VM_PAIR_EXCESS_BY_LEVEL.csv` compare, pour `m=1,2,3,5,10,100,10^6`,
l'excès complet à l'échelle naturelle `2 log(p)p^(-m/2)`. Le ratio exact est
`cosh(m d log p)-1`. Les deux atomes complets décroissent dans la bande, même quand ce ratio
croît. Cette vérification est exploratoire et n'est pas une prémisse.
