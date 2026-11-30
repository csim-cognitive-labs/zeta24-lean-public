# EQ5-B — first-return two-incidence / capacity candidates

**Date : 2026-08-24**

```text
ROLE = EXPERIMENTAL BACKSOLVER / FALSIFICATION
PROOF_PREMISE = false
```

## 1. Motivation

`FullyAlignedSameEventContext` montre que Q1, Q2 et Q4 sont déjà alignées sur le même événement :

```text
same mirror pair
same ordered rows
same first-return prime block
first and last edges = opposite change orientations
both endpoint RowContributionDefect present
H3 reads both endpoint defects losslessly
full zero capture contains zero + mirror
grammatical return = 1
spectral/member return fails under OFF
```

Sur un premier retour, les états intérieurs restent dans l'état opposé à l'état initial. Donc :

```text
first edge  weight = ±1
interior    weight = 0
last edge   weight = ∓1
```

La fonctionnelle finie `grammarVoiceRow` ne voit ainsi que les deux incidences terminales.

## 2. Candidat C1 — annulation jointe des deux incidences

Pour un couple synthétique réfléchi `rho = beta+i*gamma`, `rho* = 1-beta+i*gamma`, définir sur le premier retour `[start,finish)` :

```text
delta_start = zeroPrimeStepContribution(rho,start)
            - zeroPrimeStepContribution(rho*,start)

delta_last  = zeroPrimeStepContribution(rho,last)
            - zeroPrimeStepContribution(rho*,last)

J = weight_start*delta_start + weight_last*delta_last.
```

C'est exactement la différence de la partie terminale de la ligne grammaire-voix entre les deux lignes lorsque les poids intérieurs sont nuls.

### Jeu

```text
100 000 premiers
58 056 premiers retours détectés
50 000 premiers retours testés
gamma = 14.134725141734693
beta = .50, .49, .40, .25
```

### Résultats

| beta | J≈0 (<1e-14) | median |J| | min cancellation | median cancellation | max cancellation |
|---:|---:|---:|---:|---:|---:|
| .50 | 50 000/50 000 | 0 | 0 | 0 | 0 |
| .49 | 0/50 000 | 2.262e-4 | .02221 | .33351 | ~1 |
| .40 | 0/50 000 | 2.937e-3 | .02222 | .33350 | ~1 |
| .25 | 0/50 000 | 2.254e-2 | .02222 | .33347 | ~1 |

Ici

```text
cancellation = |A+B|/(|A|+|B|)
A = weight_start*delta_start
B = weight_last*delta_last.
```

Le candidat distingue parfaitement le contrôle `d=0` des contrôles OFF du jeu testé.

### Contrôles destructifs

Pour `beta=.4` :

```text
true gamma + real primes : J_zero = 0/50000, median cancellation=.3335042
gamma + .123456789       : J_zero = 0/50000, median cancellation=.3335049
all prime values * 1.137 : J_zero = 0/50000, median cancellation=.3335045
```

La propriété discriminante survit donc à une destruction explicite de la primalité des valeurs de support et à un décalage de la hauteur.

### Verdict C1

```text
TWO_INCIDENCE_J_IS_OFF_DETECTOR = CONFIRMED_ON_TEST
TWO_INCIDENCE_J_IS_PRIME_SPECIFIC = REFUTED_FOR_TESTED_CONTROLS
J_EQUALS_ZERO_AS_PRIME_PRODUCER = REJECT
```

La condition `J=0` ne doit pas devenir une hypothèse : elle se comporte comme un nouveau readout du défaut radial.

---

## 3. Candidat C2 — budget quadratique du lift radial

Sur le même premier retour de ratio `R>1`, les deux incidences du lift radial ont tailles :

```text
R^d, R^-d.
```

Le budget quadratique vaut :

```text
E(d,R) = R^(2d) + R^(-2d) >= 2
```

avec égalité exacte seulement pour `d=0`.

Le côté grammatical du premier retour possède exactement deux poids non nuls `±1`, donc son budget carré abstrait est :

```text
1^2 + (-1)^2 = 2.
```

### Statut scientifique

Cette ressemblance est intéressante mais ne constitue PAS encore une contrainte :

```text
E(d,R) <= 2
```

serait déjà terminale, puisque combinée à `E>=2` elle force `d=0`.

Aucun théorème prime-side du dépôt audité ne borne actuellement la norme/énergie du lift radial par le budget carré des deux changements grammaticaux.

Le dépôt possède en revanche le readout exact :

```text
T_d^* T_d - I = diag(R^(2d)-1, R^(-2d)-1)
```

et OFF donne les deux signes opposés. Cela confirme le défaut, pas son inadmissibilité.

### Verdict C2

```text
QUADRATIC_BUDGET_LOWER_BOUND = IDENTITY / DETECTOR
PRIME_FORCED_UPPER_BOUND_2 = NOT_FOUND
USE_AS_PREMISE = FORBIDDEN
```

---

## 4. Conséquence pour H-P

Deux copies trop directes de la méthode E2-pairs sont éliminées :

```text
1. demander une annulation exacte des deux incidences ;
2. déclarer une borne de norme <= 2 sans source indépendante.
```

Le certificat H-P doit utiliser une **quantité totale réellement fixée ou bornée par l'histoire première**, puis montrer que la coexistence :

```text
zero-gap segment
+ two endpoint row defects
+ radial metric hyperbolicity
+ first return
```

dépasse cette quantité.

Le prochain audit doit donc chercher les quantités finies qui sont déjà prime-computables / prime-determined dans le même first-return event :

```text
entry/exit values
block counts
boundary states
exact reconstructed prime block
finite row telescope
finite source-sensitive prefix increments
integer/multiplicity counts
```

et tester une inégalité jointe avant tout nouveau socket Lean.
