# E44 × reconstruction première × grammaire × Von Mangoldt — rapport

Date : 2026-08-25

## Statut scientifique

```text
15 true positive zero heights
E44 inverse/defect used exactly
prime/gap comparator = exact zero-channel reconstruction theorem
beta grid = intervention control
stage1 local lock = refuted
multistage mirror separation = observed 49/49 before m=35
universal finite-stage theorem = not yet Lean-proved
RH proved = false
```

## Identités E44 utilisées

Avec `delta=log(R/L)` :

```text
gamma = m*pi/delta
beta = m*pi/(delta*tan(pi*log(L)/delta))
D_m = delta*tan(pi*log(L)/delta)-2*m*pi
D_m = m*pi*(1/beta-2)
D_m/m = pi*(1/beta-2)
```

## Reconstruction certifiée utilisée

Le théorème Lean canonique donne :

```text
psiRecoveredFromZeros = Chebyshev.psi
PiMangoldtFromZeros = PiMangoldt
zerosPrimeCountReal = piReal
zerosPrimePosition n = p n
zerosPrimeGap n = gnat n
```

La table 15 lignes utilise les quinze premiers rangs de cette reconstruction complète.

## Tableau étage 1

| n | gamma | p | gap- | gap+ | tau+ | k | L | R | DeltaPi | DeltaPsi |
|---:|---:|---:|---:|---:|---|---:|---:|---:|---:|---:|
|1|14.134725141735|2|—|1|initial|2|1.738721286|2.171483471|1|log 2|
|2|21.022039638772|3|1|2|initial|6|2.638596272|3.063903846|1|log 3|
|3|25.010857580146|5|2|2|tau51|12|4.803357833|5.446234082|1|log 5|
|4|30.424876125860|7|2|4|tau15|18|6.751206456|7.485580664|1|log 7|
|5|32.935061587739|11|4|2|tau51|24|10.345301334|11.380711208|1|log 11|
|6|37.586178158826|13|2|4|tau15|30|12.793658323|13.908961245|1|log 13|
|7|40.918719012147|17|4|2|tau51|36|16.478238440|17.793212164|1|log 17|
|8|43.327073280915|19|2|4|tau15|40|18.846716711|20.264031877|1|log 19|
|9|48.005150881167|23|4|6|tau55|47|22.383345856|23.897169430|1|log 23|
|10|49.773832477672|29|6|2|tau51|52|27.480023484|29.270397379|1|log 29|
|11|52.970321477714|31|2|6|tau11|57|30.267154027|32.116555448|1|log 31 + log 2 (32=2^5)|
|12|56.446247697063|37|6|4|tau15|64|36.222419970|38.295585284|1|log 37|
|13|59.347044002602|41|4|2|tau51|69|39.603090239|41.755998180|1|log 41|
|14|60.831778524610|43|2|4|tau15|72|42.268852063|44.509132634|1|log 43|
|15|65.112544048082|47|4|6|tau55|79|46.323533529|48.613378471|1|log 47|

## No-go mono-étage

Sur `beta=.01,...,.99`, même branche par ligne :

```text
stage1_signature_changes = 0/15 rows
```

La signature discrète `(primes, prime powers, gaps, Transform6, DeltaPi, DeltaPsi)` est donc insuffisante à `m=1` pour déterminer `D_1`.

## Séparation miroir multi-étages

Pour `beta=.01,...,.49`, miroir `1-beta` :

```text
m<=5  survivors = .19 ... .49
m<=10 survivors = .43 ... .49
m<=15 survivors = .48,.49
m<=25 survivors = .49
m<=35 survivors = none
```

Les 49 valeurs OFF testées sont toutes séparées par une signature arithmétique/grammaticale avant `m=35`.

Distribution du premier étage de séparation grammaticale :

```text
18 values -> m=5  at row p=23
24 values -> m=7  at row p=23
4 values  -> m=11 at row p=7
1 value   -> m=14 at row p=47
1 value   -> m=21 at row p=29
1 value   -> m=31 at row p=2
```

## Exemple p=23, m=7

```text
beta=.4 : [19.6177254217,31.0169331424]
            primes 23,29,31
            prime powers 23,25,27,29,31
            D_7=7*pi/2

beta=.5 : [19.6117678848,31.0075138789]
            primes 23,29,31
            prime powers 23,25,27,29,31
            D_7=0

beta=.6 : [19.6058124154,30.9980978843]
            primes 23,29
            prime powers 23,25,27,29
            D_7=-7*pi/3
```

La différence de `DeltaPsi` vaut exactement `log 31`.

Grammaire :

```text
23 -> 29 : gap 6, tau55
29 -> 31 : gap 2, tau51
```

## Séparation Psi avant séparation grammaticale

Pour `beta=.47/.53` :

```text
first Psi separation     : m=13 via 27=3^3
first prime-grammar split: m=14
```

Donc `psi` et la grammaire première sont deux contraintes complémentaires.

## Proposition analytique suivante

À même `gamma,m,k` :

```text
I_m(beta)=lambda_m I_m(1-beta)
lambda_m=exp(m*(phi(beta)-phi(1-beta))/gamma)
```

Pour `beta<1/2`, `lambda_m -> infinity`.

Route papier : choisir `m` tel que `lambda_m>=2`, puis utiliser une borne de présence de premier dans `(x,2x)` pour obtenir un premier présent dans une cellule miroir et absent de l'autre.

## Verrou exact

La séparation est un détecteur. Il reste à prouver une loi indépendante de compatibilité prime/grammaire/assemblage qui interdit cette séparation sur le même vrai couple miroir.

Candidat de raccord :

```text
zeroPrimeStepContribution
sourceRowDifference
mixedRowColumnCurl
SemanticScientificBoundary.scientificBoundary
```
