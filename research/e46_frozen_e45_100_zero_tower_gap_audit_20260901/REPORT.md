# E46 — extension figée de E45 aux 100 zéros

Date : 2026-09-01

## Protocole

Aucune règle de E45 n'est changée.

- source des hauteurs : `validation/riemann_zeta_alignment_p4/ZETA_ZERO_MANIFEST.json` ;
- `beta = 1/2` ;
- localisation expérimentale E41 prolongée par la règle déjà utilisée : `Z_i -> p_(i+1)` avec `p_1=2` ;
- contact gauche fixé ;
- transport corrigé : `R_m = tangentContact(beta,gamma,k+m)` ;
- intervalle premier : `(L,R_m]` ;
- on cherche le premier étage entier `m >= 1` qui contient au moins trois nombres premiers ;
- le succès E45 strict exige que cet étage en contienne exactement trois.

Le `k` interne reste un paramètre de reproduction et n'est pas un objet sémantique public.

## Résultat principal

```text
ZERO_COUNT                         = 100
EXACT_THREE_PRIME_STAGE            = 79
OVERSHOOT_NO_EXACT_THREE_STAGE     = 21
EXACT3_STARTS_AT_PIVOT             = 64
EXACT3_STARTS_AT_PREDECESSOR       = 15
EXACT3_STARTS_ELSEWHERE            = 0

STRICT_DIRECTION_COMPARISONS       = 73
OPPOSITE_DIRECTION                 = 39
SAME_DIRECTION                     = 34
CONTACT_GAP_TIES                   = 4
PEARSON_DIRECTIONAL_DIFFERENCE     = -0.05891308365816552
```

Les 21 lignes sans état à exactement trois premiers sont :

`26, 30, 32, 33, 40, 43, 46, 48, 54, 62, 67, 72, 75, 80, 81, 83, 85, 87, 90, 92, 93`.

La première est `Z26`. À son premier étage atteignant trois premiers ou plus, la Tour passe directement à quatre premiers :

```text
Z26
pivot = 103
first stage >= 3 primes = 3
primes = [101, 103, 107, 109]
```

Comme `L` reste fixe et `R_m` croît avec `m`, le nombre de premiers dans `(L,R_m]` ne peut ensuite que croître. Il n'existe donc aucun étage ultérieur avec exactement trois premiers.

## Réfutation de l'observation 12/12

Le motif E45 sur quinze zéros était :

```text
sign(gap_prime_2-gap_prime_1)
=
-sign(DeltaGamma_next-DeltaGamma_previous)
```

sur les douze lignes alors comparables.

Dès que `Z16` est ajouté, `Z15` devient comparable des deux côtés et fournit le premier contre-exemple :

```text
Z15
DeltaGamma_previous = 4.2807655234718...
DeltaGamma_next     = 1.96726648141257...
zero direction      = negative

prime triple        = [53, 59, 61]
prime gaps          = [6, 2]
prime direction     = negative
```

Les directions sont donc identiques, non opposées.

Sur les 73 lignes strictement comparables de l'extension 100 zéros :

```text
opposite = 39/73
same     = 34/73
```

La corrélation linéaire entre
`(DeltaGamma_next-DeltaGamma_previous)` et `(g2-g1)` vaut environ `-0.0589`.

Conclusion : le `12/12` de E45 était un motif fini de bord d'échantillon, pas une rigidité grammaticale universelle.

## Robustesse aux erreurs d'arrondi

La conclusion précédente n'est pas causée par la précision finie des zéros.

La signature discrète complète `(k, premier étage >=3, liste des premiers franchis)` ne change sur aucune des 100 lignes lorsque :

- les hauteurs sont arrondies à 20 chiffres significatifs ;
- toutes les hauteurs sont déplacées de `+/- 10^-20` ;
- `+/- 10^-18` ;
- `+/- 10^-16` ;
- `+/- 10^-15` ;
- `+/- 10^-14` ;
- `+/- 10^-12`.

Ainsi les erreurs d'arrondi usuelles du manifeste sont négligeables pour cette conclusion.

## Loi exacte qui survit et doit être formalisée

La géométrie tangentielle corrigée donne, pour un vrai contact gauche `L` et une hauteur `gamma` :

```math
R_m = L exp(m pi / gamma).
```

Définissons la coordonnée continue de Tour d'un réel positif `x > L` :

```math
tau_rho(x) = (gamma/pi) log(x/L).
```

Alors :

```math
x <= R_m  <=>  tau_rho(x) <= m.
```

Le premier étage entier d'entrée d'un premier `p` est donc exactement :

```math
s_rho(p) = ceil((gamma/pi) log(p/L)).
```

Cette formule explique les 21 overshoots : plusieurs premiers peuvent avoir le même étage entier d'entrée, donc la cardinalité peut sauter de moins de trois à quatre ou cinq sans jamais prendre la valeur trois.

Pour deux premiers consécutifs `p_n`, `p_(n+1)` et leur gap canonique

```math
g_n = p_(n+1)-p_n,
```

la largeur continue du gap dans la Tour est exactement

```math
D_rho(n)
 = tau_rho(p_(n+1)) - tau_rho(p_n)
 = (gamma/pi) log(p_(n+1)/p_n)
 = (gamma/pi) log(1 + g_n/p_n).
```

Donc, pour deux hauteurs successives `gamma_i`, `gamma_(i+1)` et
`DeltaGamma_i = gamma_(i+1)-gamma_i`, sur la MEME arête première canonique `n` :

```math
D_(i+1)(n)-D_i(n)
 = (DeltaGamma_i/pi) log(1 + g_n/p_n).
```

C'est une liaison exacte zéro-gap / prime-gap, sans identification numérique fausse `DeltaGamma = g_n`.

Elle est inversible :

```math
g_n = p_n (exp(pi D_rho(n)/gamma)-1).
```

et

```math
DeltaGamma_i
 = pi (D_(i+1)(n)-D_i(n)) / log(1+g_n/p_n).
```

## Rôle de von Mangoldt

La formule précédente vient de la géométrie de Tour. La rigidité von Mangoldt/Chebyshev intervient ensuite en fixant l'histoire canonique :

```text
p_n^Z = p_n
g_n^Z = g_n
EncZ = M.
```

Ainsi, une fois la place première canonique `n` localisée, `D_rho(n)` ne peut pas être calculé sur une histoire première alternative.

Ce qui est scientifiquement établi ici est donc :

```text
zero height / zero-height gaps
        -> exact tower logarithmic scale
        -> exact continuous reading of canonical prime gaps
        + von Mangoldt fixes those canonical prime gaps.
```

Ce qui n'est PAS établi est :

```text
un zero gap nul -> un prime gap numeriquement nul.
```

En effet, si `DeltaGamma_i=0`, la formule donne
`D_(i+1)(n)=D_i(n)` même lorsque `g_n>0`.
La nouvelle identité renforce donc la provenance et la liaison quantitative du même événement, mais ne justifie pas à elle seule l'ancienne implication abstraite `ZeroEntryIsNull -> PrimeEntryIsNull`.

## Cibles Lean naturelles

La formalisation devrait désormais viser des théorèmes algébriques indépendants de RH :

```text
TowerRight_eq_left_mul_exp
TowerCoordinate_rightContact
PrimeEntryStage_characterization
TowerPrimeGapSpan
TowerPrimeGapSpan_eq_log_one_add
AdjacentZeroGapScalesSamePrimeGapSpan
TowerPrimeGapRecover
```

Le théorème central attendu est mathématiquement :

```math
TowerPrimeGapSpan(rho,n)
 = GammaForZero(rho)/pi * log(1 + GapForPrime(n)/PrimeAtIndex(n)).
```

Puis, pour deux membres `rho`,`sigma` lisant la même place première `n` :

```math
TowerPrimeGapSpan(sigma,n)-TowerPrimeGapSpan(rho,n)
 =
(Gamma(sigma)-Gamma(rho))/pi
* log(1 + GapForPrime(n)/PrimeAtIndex(n)).
```

Cette loi peut renforcer le TDD de `SamePassageGrammar` comme invariant quantitatif de la place canonique. Elle ne doit pas être remplacée par une égalité brute entre gap de hauteur et gap premier.
