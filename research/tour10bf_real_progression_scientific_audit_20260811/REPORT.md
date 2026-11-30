# Tour 10BF — résolution scientifique du verrou de progression réelle

## 1. Statut

```text
STARTING_MAIN_SHA = 29058dedff42771e23b3e2be659f9f44a4147990
EXPERIMENT_TYPE = exploratory falsification / formulation selection
EXPERIMENT_IS_PROOF = false
RH_PROVED = false
```

Ce tour corrige d'abord la formulation du verrou avant de tenter de le fermer.

Le résultat central de l'audit est que la **fidélité de la progression réelle n'est pas ouverte** : le corpus prouve déjà que l'histoire première détermine exactement la source canonique des zéros, la vue ordonnée réelle, les hauteurs et les écarts internes réels de cette vue.

Le problème restant n'est donc pas :

```text
les premiers connaissent-ils les vrais écarts zéro ?
```

mais :

```text
quelle loi indépendante, produite du côté premier,
contraint un observable sensible à la source exacte
et interdit effectivement la paire réfléchie distincte à même hauteur ?
```

---

## 2. Hypothèses classées avant la nouvelle attaque

### H0 — la fidélité des vrais écarts reste à construire

**RÉFUTÉE PAR THÉORÈME EXISTANT.**

Le corpus contient déjà :

```lean
prime_determined_zero_complete_grammar_eq_canonical
prime_determined_zero_gaps_eq_canonical
prime_determined_zero_ordered_members_eq
```

Ces théorèmes portent sur `ZeroConstellationGrammarBlock`, donc sur les vrais membres ordonnés et les vrais écarts de hauteur, pas sur `zerosPrimeGap`.

```text
H0_STATUS = CLOSED_ALREADY
```

### H1 — transporter l'écart zéro nul en écart premier nul

**REJETÉE COMME VERROU INTERMÉDIAIRE.**

Le corpus définit déjà `CapturePreservesIntruderDefect` et prouve :

```lean
capture_defect_preservation_iff_critical_line
```

Donc cette propriété est exactement la conclusion tronquée ; la prouver directement ne constituerait pas un maillon indépendant.

```text
H1_STATUS = TARGET_STRENGTH / FORBIDDEN_AS_PREMISE
```

### H2 — `M^Z = M` doit lui-même porter le défaut intrinsèque

**RÉFUTÉE FORMELLEMENT.**

`Round26B4GrammaticalInsensitivityClosure.lean` prouve, universellement sur tout objet dérivé de `(zerosPrimePosition, zerosPrimeGap)`, que toute implication `OFF → défaut grammatical interdit dans M` est exactement RH-strength.

```text
H2_STATUS = CLOSED_NEGATIVELY
```

### H3 — l'alternance exacte des changements `2/4` doit annuler ou borner fortement le défaut réfléchi

**ATTAQUÉE NUMÉRIQUEMENT CE TOUR.**

Le porteur testé est exactement :

```text
G_K(ρ;n)
 = Σ_{k<K} grammarWeight(n,k)
     [Dρ(p(n+k+1)) - Dρ(p(n+k))]
```

avec `Dρ` la différence réfléchie exacte de Tour 10AV et `grammarWeight` le changement signé canonique de l'histoire première.

Ce porteur est formalisé dans :

```lean
reflectedGrammarCovariation
```

et le Lean proposé démontre qu'il est exactement la différence de deux `grammarVoiceRow` déjà compilées.

---

## 3. Expérience BF-E1 — un million de premiers

### 3.1 Protocole exécuté

Le calcul a été effectué sur les `1 000 000` premiers, jusqu'à :

```text
15 485 863
```

Checkpoints :

```text
10 000
50 000
100 000
200 000
500 000
1 000 000 premiers
```

Cas principaux, à hauteur fixe `gamma = 14.134725141734693` :

```text
beta = 0.51
beta = 0.60
beta = 0.75
beta = 0.90
```

Contrôle séparé exécuté à 200 000 premiers :

```text
beta = 0.50  → Dρ identiquement nul attendu
beta = 0.60, gamma = 1
beta = 0.60, gamma = 100
```

Le calcul est une expérience exploratoire de falsification. Il n'était pas préenregistré avant le premier run ; aucune affirmation de preuve ou de confirmation définitive n'est donc autorisée.

### 3.2 Résultat final à un million de premiers

| beta | `|G|` | `|G|/sqrt(X)` | `|G|/X^max(beta,1-beta)` |
|---:|---:|---:|---:|
| 0.51 | 2.5717e-1 | 6.5351e-5 | 5.5380e-5 |
| 0.60 | 3.7926 | 9.6377e-4 | 1.8407e-4 |
| 0.75 | 4.4236e1 | 1.1241e-2 | 1.7920e-4 |
| 0.90 | 5.0902e2 | 1.2935e-1 | 1.7211e-4 |

Le fichier complet est :

```text
OBSERVED_RESULTS_1M.csv
```

### 3.3 Lecture scientifique

Le résultat **ne soutient pas** une annulation produite par la seule alternance `2/4`.

Pour `beta = 0.60, 0.75, 0.90`, la normalisation par la puissance dominante reste de l'ordre de `10^-4` sur les grands rungs, alors que la normalisation par `sqrt(X)` augmente fortement quand `beta` s'éloigne de `1/2`.

Ce comportement est compatible avec :

```text
la grammaire signée modifie le coefficient / les oscillations,
mais ne supprime pas l'exposant dominant hors ligne.
```

C'est une lecture expérimentale, pas un théorème asymptotique.

Le contrôle `beta=1/2` donne exactement `G=0`, conformément à l'identité de la paire réfléchie sur la ligne.

```text
H3_STATUS = NOT_SUPPORTED_AS_A_BOUNDED_OR_VANISHING_LAW
```

---

## 4. Nouveau Lean

Fichier :

```text
formalization/rh_gap_criterion/RhGapCriterion/Round26BFRealProgressionScientificAudit.lean
```

Il vise exactement les certificats suivants :

```text
BF-A  fidélité des vrais écarts = déjà fermée
BF-B1 transport direct du défaut = target-strength
BF-B2 défaut dans M^Z interdit par M = target-strength
BF-C  définition du porteur source-sensitive `reflectedGrammarCovariation`
BF-C2 porteur = différence exacte de `grammarVoiceRow`
BF-C3 OFF → porteur non nul sur une vraie colonne de changement
BF-D  annulation universelle du porteur = target-strength
```

Le fichier est **écrit et poussé mais non certifié par Lean dans ce tour**. Le prochain agent doit le compiler sans changer sa portée.

---

## 5. Ce que l'expérience élimine et ce qu'elle ne peut pas éliminer

Éliminé comme prochain verrou :

```text
1. reconstruire encore les vrais gaps zéro ;
2. identifier gap zéro et gap premier ;
3. utiliser seulement M^Z=M pour créer un défaut ;
4. imposer l'égalité des deux lignes sur une colonne ;
5. imposer l'annulation exacte du nouveau porteur ;
6. attendre de la seule alternance 2/4 une suppression automatique du terme hors ligne.
```

Non éliminé :

```text
A. une borne prime-forcée plus faible que l'annulation exacte ;
B. une loi de signe/positivité sur un porteur non linéaire ;
C. une non-compensation réellement dérivée de l'histoire première ;
D. une loi asymptotique prime-side appliquée au même porteur source-sensitive ;
E. une fonctionnelle qui exploite simultanément l'ordre premier et la forme close 10AV,
   sans se réduire à une loi row-blind.
```

---

## 6. Verrou scientifique après BF

Le verrou est désormais plus précis :

> **trouver et démontrer une loi indépendante produite par l'histoire première sur un observable sensible à la source exacte, strictement plus faible que l'exclusion directe de l'intrus, mais incompatible avec la croissance forcée de la paire réfléchie hors ligne.**

La condition `prime-determined` seule ne suffit pas : elle garantit l'identité de la source réelle, pas une propriété qui exclut l'une des sources possibles.

La candidate la plus immédiate à **tester**, sans la supposer, est une loi de croissance supérieure sous-linéaire ou de cancellation sur `reflectedGrammarCovariation`. BF-E1 indique qu'une borne de type `sqrt(X)` discriminerait fortement les grands écarts à la ligne ; cela ne dit absolument pas qu'une telle borne est vraie du côté premier ni qu'elle est plus faible que RH.

Elle doit donc subir en premier :

```text
ANTI-CIRCULARITY
PRIME-SIDE DERIVABILITY
KNOWN-BOUND AUDIT
COUNTEREXAMPLE SEARCH
```

avant tout essai terminal.

---

## 7. Décision

```text
REAL_ZERO_GAP_FIDELITY_LOCK              = CLOSED_ALREADY
DIRECT_GAP_DEFECT_CAPTURE                = TARGET_STRENGTH
RECONSTRUCTED_GRAMMAR_DEFECT_ROUTE       = CLOSED_NEGATIVELY
SIGNED_2_4_LINEAR_CANCELLATION            = NOT_SUPPORTED BY BF-E1
NEW_SOURCE_SENSITIVE_CARRIER              = WRITTEN IN LEAN
NEW_CARRIER_UNIVERSAL_VANISHING           = TARGET_STRENGTH
INDEPENDENT_PRIME_SIDE_GROWTH_BOUND       = OPEN / MUST BE AUDITED
TERMINAL_CONTRADICTION                    = NOT PROVED
RIEMANN_HYPOTHESIS_PROVED                 = false
```
