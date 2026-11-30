# EXPÉRIENCE — jauge, persistance du trouble OFF et anti-lissage

Date : 2026-08-24  
Statut : expérience finie / audit algébrique ; aucune observation numérique n'est une prémisse de preuve.

## 1. Question testée

Le défaut OFF du couple miroir est-il réellement éliminé par les structures étudiées, ou seulement caché parce que nos observables quotientent une renormalisation des deux orientations ?

Pour un bloc premier de rapport `R > 1` et

```text
d = Re(rho) - 1/2,
```

le dépôt possède déjà la forme exacte

```text
T_d(R) = [[0, R^(-d)],
          [R^( d), 0]].
```

On teste la repondération orientée

```text
G_lambda = diag(lambda, lambda^(-1)).
```

Alors, exactement,

```text
G_lambda T_d(R) G_lambda^(-1)
  = [[0, lambda^2 R^(-d)],
     [lambda^(-2) R^d, 0]].
```

Le rapport orienté devient

```text
q_R(d;lambda) = lambda^4 R^(-2d).
```

## 2. Prédiction exacte A — un bloc isolé peut toujours être aplati

Pour un bloc fixé `R`, choisir

```text
lambda_R = R^(d/2)
```

donne

```text
q_R(d;lambda_R) = 1
```

pour toute valeur de `d`.

Donc un observable qui autorise une calibration indépendante par bloc peut rendre tout OFF local indiscernable de ON.

Cette observation n'est pas numérique : c'est une identité algébrique.

## 3. Prédiction exacte B — une jauge globale ne peut pas aplatir deux rapports distincts

Pour deux blocs `R1 != R2`, une même jauge `lambda` imposerait

```text
lambda^4 R1^(-2d) = 1
lambda^4 R2^(-2d) = 1.
```

En divisant :

```text
(R1/R2)^(-2d) = 1.
```

Comme `R1/R2 > 0` et `R1 != R2`, cela force

```text
d = 0.
```

Ainsi le cross-ratio

```text
C(R1,R2;d)
  = (T_01(R1)/T_10(R1)) / (T_01(R2)/T_10(R2))
  = (R1/R2)^(-2d)
```

est invariant sous UNE jauge globale et conserve le trouble OFF.

Attention : si une jauge différente est autorisée pour chaque bloc, ce cross-ratio peut de nouveau être aplati. Le point scientifique est donc la **cohérence globale de la calibration orientée entre blocs**.

## 4. Replay numérique fini

Le script `run_gauge_audit.py` teste 23 blocs construits sur

```text
5,7,11,13,17,19,23,29,31,37,41,43,47
```

et les défauts

```text
1e-6, 1e-3, 0.01, 0.05, 0.1, 0.25, 0.49.
```

### 4.1 Jauge indépendante par bloc

Pour chaque `d != 0` testé :

```text
23 / 23 blocs aplatis.
```

Verdict :

```text
BLOCK_DEPENDENT_GAUGE_HIDES_OFF = true
```

### 4.2 Une seule jauge globale, calibrée sur 5 -> 11

Pour chaque `d != 0` testé :

```text
bloc 5 -> 11 aplati
22 / 23 autres blocs gardent un résidu orienté non nul.
```

Même pour

```text
d = 1e-6
```

le résultat est

```text
22 / 23 résidus non nuls
max |log residual| ~= 1.48e-6.
```

Pour `d = 0.1`, exemples :

```text
5 -> 7   : ratio après jauge ~= 1.094608784
7 -> 11  : ratio après jauge ~= 1.069610376
5 -> 11  : ratio après jauge ~= 1
11 -> 13 : ratio après jauge ~= 1.132333622
```

Verdict :

```text
ONE_GLOBAL_GAUGE_HIDES_ALL_DISTINCT_BLOCKS_OFF = false
```

## 5. Classification anti-lissage des observables d'un bloc

Avec

```text
a = R^(-d)
b = R^d
ab = 1,
```

on obtient :

| Observable | Information conservée | Classification |
|---|---|---|
| `(a,b)` ordonné | `d`, signe, orientation | LOSSLESS |
| `a/b = R^(-2d)` | `d`, signe | LOSSLESS si la jauge est fixée |
| diagonale de `T* T` dans la base orientée fixée | `d`, signe par position des deux diagonales | LOSSLESS si la base est fixée |
| `{singular values}` non ordonnées | `|d|` | PARTIAL — signe/orientation perdu |
| `a+b = 2 cosh(d log R)` | `|d|` | PARTIAL |
| norme de Frobenius | `|d|` | PARTIAL |
| `ab` | rien : toujours `1` | TOTAL_SMOOTHING |
| `T^2` | rien : toujours `I` | TOTAL_SMOOTHING |
| trace | rien : toujours `0` | TOTAL_SMOOTHING |
| déterminant | rien : toujours `-1` | TOTAL_SMOOTHING |
| valeurs propres | rien : toujours `{+1,-1}` | TOTAL_SMOOTHING |
| classe de similarité | rien : `T_d` est conjugué à `T_0` | TOTAL_SMOOTHING |

Donc l'échec de nombreux détecteurs antérieurs est structurel : ils consomment des invariants précisément constants sur toute l'orbite de jauge OFF.

## 6. Recroisement avec le lissage grammatical

Il existe deux mécanismes de perte distincts :

### L1 — perte de provenance membre/arête

```text
pair-specific zero data
-> somme/source collective
-> aucun index de membre ou d'arête nul
```

Puis `zerosPrimePosition = p` et `zerosPrimeGap = gnat` rendent l'histoire reconstruite grammaticalement insensible à toute hypothèse OFF.

### L2 — perte de calibration orientée

```text
(a,b)
-> produit / carré / spectre / classe de similarité
-> OFF identique à ON.
```

Les deux lissages sont indépendants et cumulatifs.

## 7. Nouvelle propriété à préserver

La signature minimale du trouble OFF doit désormais être transportée comme un paquet indivisible :

```text
TroubleOFF =
  exact member rho
  + exact mirror rho*
  + ordered distinction rho != rho*
  + same exact height
  + exact zero-gap witness / same-height segment
  + signed radial defect d
  + ordered oriented pair (R^(-d), R^d)
  + source-sensitive row distinction
  + same prime block provenance
  + SAME orientation calibration across every block compared.
```

Aucune étape terminale ne doit remplacer ce paquet par une projection non injective sur les cas OFF avant que la contradiction soit obtenue.

## 8. Nouvelle question Q0

```text
Q0 — GLOBAL ORIENTATION GAUGE FIXING
```

Question :

> Quelle donnée première finie, indépendante du zéro, impose une calibration orientée commune aux lectures `tau15/tau51` ou aux deux branches du carrier sur tous les blocs comparés, de sorte qu'une renormalisation différente par bloc soit interdite ?

Cette question est strictement antérieure au socket terminal. Il ne faut pas poser directement l'égalité des deux orientations.

## 9. Verdict

```text
GAUGE_HYPOTHESIS_CONFIRMED_ALGEBRAICALLY = true
SINGLE_BLOCK_CAN_HIDE_OFF = true
BLOCK_DEPENDENT_GAUGE_CAN_HIDE_ALL_TESTED_BLOCKS = true
ONE_GLOBAL_GAUGE_CAN_HIDE_TWO_DISTINCT_RATIOS_OFF = false
TWO_BLOCK_GLOBAL_GAUGE_CROSS_RATIO_PRESERVES_D = true
PRIME_FORCED_GLOBAL_GAUGE_FIXING_FOUND = false
RH_PROVED = false
```

Le gain scientifique n'est pas une contradiction nouvelle. Le gain est l'identification d'un mécanisme exact de disparition : **OFF se cache lorsque la preuve autorise implicitement une renormalisation indépendante des deux orientations ou remplace le couple orienté par un invariant de cette renormalisation.**
