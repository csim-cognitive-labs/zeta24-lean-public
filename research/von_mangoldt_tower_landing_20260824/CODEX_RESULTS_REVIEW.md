# Revue scientifique du retour Codex — Von Mangoldt × Tour × zerohood

Date : 2026-08-24
Base auditée : `9f26a69aa1193cb0405bc7320cc2d4cc56ee42b9`

## 1. Verdict général

La campagne est méthodologiquement solide sur les points suivants :

- aucune contradiction n'est revendiquée ;
- aucun socket de force cible n'est promu en producteur ;
- les branches `rho/rho*`, `p` et `m` sont conservées avant la phase d'agrégation ;
- les pertes sous sommation sont explicitement classées ;
- les domaines de convergence / continuation sont séparés ;
- `PrimeHeightCrossFiber` n'est pas rebaptisé continuation analytique dans la bande ;
- `zeta-23-lean` est correctement classé `METHOD_ONLY_NO_DIRECT_CLOSURE` ;
- les expériences numériques utilisent des `d` synthétiques uniquement comme contrôles de stress et ne prétendent pas produire de vrais zéros OFF ;
- le build racine est vert et aucun fichier Lean terminal n'a été ajouté.

Les identités algébriques principales de la campagne sont correctes :

```text
A(p,m,rho)=Lambda(p^m)*(p^m)^(-rho)
          =log(p)*p^(-m/2)*q(p,rho)^m

|A_rho|=log(p)*p^(-m Re(rho))
|A_rho*|=log(p)*p^(-m(1-Re(rho)))

A_OFF/A_doubleON = cosh(m d log p)
q_reflected^m/q_direct^m = p^(2md)
```

Aucune de ces identités n'est une exclusion.

## 2. Corrections de statut obligatoires

### 2.1 `FINITE_ZEROHOOD_EXTRACTION_FOUND=true` est trop fort comme formulation

Les théorèmes utilisés prennent déjà en entrée :

```text
h_rho : riemannZeta rho = 0
```

ou

```text
rho : {z : C // IsNontrivialZetaZero z}
```

Ils prouvent qu'à un vrai zéro fourni, le canal continué possède une donnée locale canonique : ordre, résidu, partie régulière, premier jet.

La classification correcte est donc :

```text
FINITE_ZEROHOOD_CONDITIONED_LOCALIZATION = true
PRIME_SIDE_RECOVERY_OF_ZEROHOOD          = false
```

Ce n'est pas une inversion du canal premier permettant de retrouver un zéro sans le fournir.

La "position du pôle" n'est pas un output extrait par ces théorèmes : c'est le point `rho` auquel le théorème est appliqué.

### 2.2 `ZEROHOOD_FIRST_LOSS=trueZeroReturnTransport_eq` doit être précisé

Dans la valeur numérique du quotient, `reflectedRowCoeff rho` s'annule exactement et il reste un `towerCharacter` rejouable sur un complexe arbitraire.

Mais le terme `trueZeroReturnTransport` reste typé par un vrai zéro dans son domaine, et la provenance peut être conservée en parallèle.

La classification correcte est :

```text
FIRST_LOSS_OF_INTRINSIC_NUMERIC_ZERO_SPECIFIC_COEFFICIENT = trueZeroReturnTransport_eq
LOGICAL_ZEROHOOD_PROVENANCE_IF_CARRIED_IN_PARALLEL         = not lost
```

### 2.3 `PAIR_OFF_VS_DOUBLE_ON_SEPARATED_BY_EXTRACTION=true` mélange deux domaines

Pour un couple miroir OFF, si `Re(rho)>1/2`, alors `Re(rho*)<1/2`.

Les théorèmes de `primeGrammarChannelContinuation` auditables ici sont certifiés au membre droit sous `Re(rho)>1/2`. Le membre réfléchi est relié au résidu GLOBAL de `-zeta'/zeta`, pas à une seconde extraction du même canal premier continué dans le demi-plan gauche.

La version correcte est :

```text
GLOBAL_MEROMORPHIC_POLE_CONFIGURATION_SEPARATES_OFF_PAIR_FROM_DOUBLE_ON = true
SAME_PRIME_CHANNEL_TWO_MEMBER_EXTRACTION_CERTIFIED                      = false
```

En outre cette séparation utilise les positions exactes des pôles et ne constitue pas une nouvelle contrainte : deux positions distinctes sont déjà le discriminant OFF.

## 3. Point méthodologique sur la récupération terme par terme

Le flag :

```text
termwise prime-power recovery from local Laurent data
```

ne doit pas devenir une hypothèse primaire telle quelle.

Un nombre fini de coefficients de Laurent / jets ne peut pas, sans structure supplémentaire, déterminer une infinité de coefficients indexés par `(p,m)`. Demander une récupération terme par terme depuis un datum local fini est donc génériquement sous-déterminé.

La cible méthodologiquement correcte est plus faible :

```text
find a FINITE FUNCTIONAL F of the raw prime-power tensor
such that
1. F is computable from a zero-conditioned local analytic datum;
2. F preserves the active OFF discriminant (signed d / ordered branch / pair identity);
3. F is independently constrained by the prime side;
4. the constraint is incompatible with OFF.
```

Une récupération complète du tenseur n'est pas nécessaire à une contradiction et ne doit pas être exigée par défaut.

## 4. Statut de `IsConnectedAdjacentCorrelationContinuation Corr`

Construire un habitant canonique serait une avancée de routage analytique : cela permettrait de séparer canoniquement les secteurs orientés dans `Re(s)>1/2`.

Mais ce n'est pas en soi une exclusion. Même avec `Corr` canonique, il resterait à montrer une loi prime-side indépendante sur les résidus / données orientées obtenues.

Classification :

```text
CANONICAL_CORR = ENABLING_ROUTING_GAP
CANONICAL_CORR = NOT_TERMINAL_EXCLUSION
```

## 5. Ce que la campagne a réellement changé

Le résultat important n'est pas qu'une contradiction a été approchée, mais que la fracture exacte est maintenant mieux typée :

```text
TRUE ZERO + global analytic channel
    -> finite local Laurent data at a supplied true zero

complex value rho + p + m
    -> exact Tower/Von-Mangoldt atom

MISSING:
    a finite same-object map between a zero-conditioned local analytic datum
    and an ordered pair-sensitive Tower/Von-Mangoldt functional,
    followed by an independent prime-side exclusion.
```

Le premier côté porte la zerohood mais perd `(branch,p,m)`.
Le second conserve `(branch,p,m,d,gamma)` mais son identité algébrique est rejouable sur un complexe arbitraire.

La contradiction doit joindre ces deux côtés sans somme membre-symétrique et sans égalité terminale imposée.

## 6. Questions fermées par cette campagne

```text
CLOSED:
- q^m alone does not recover zerohood.
- million-floor amplification alone is not an exclusion.
- full Von-Mangoldt atom does not explode absolutely inside 0<Re(rho)<1.
- branch sum loses member identity and signed d.
- raw grammar-sector tsum in the strip is not a certified analytic continuation.
- no canonical Corr is currently built.
- current zeta23 rank/trace/Frobenius/positive-index compression is too coarse for pair OFF vs double ON tightness.
- finite local Laurent data exists at a supplied right-half true zero.
```

## 7. Questions réellement ouvertes après correction

```text
OPEN-1
Can one construct a finite pair-sensitive functional of the Von-Mangoldt/Tower tensor
that is computable from the local germ/principal data of the global prime channel,
without recovering every (p,m) term?

OPEN-2
Can the reflected left member be incorporated into the SAME certified prime-side object,
rather than mixing right-half prime-channel continuation with the global log-derivative on the left?

OPEN-3
Can a canonical oriented sector continuation be derived, and if so does it preserve
member identity / signed d rather than only an aggregated correlation?

OPEN-4
Is there an independently proved prime-side law on one of these finite functionals
that excludes the OFF value while remaining true in all hostile controls?

OPEN-5
Does the exact relation between the zero-side row `C_rho*q^{-m}` and the full
Von-Mangoldt atom `log(p)*p^{-m/2}*q^m` produce a meaningful same-object invariant,
or does their reciprocal q-dependence simply cancel the radial transport?
This must be tested without assuming that their product is a mathematically justified coupling.
```

## 8. Contradiction status

```text
CONTRADICTION_FOUND=false
CONTRADICTION_COUNT=0
RH_PROVED=false
```

No active historical hypothesis is abandoned solely because of this campaign. The active doctrine remains: same pair, zerohood provenance, raw Tower/radial/oriented transport, Von-Mangoldt full atom, anti-smoothing, and an independently proved exclusion on the same finite datum.
