# E68 — TDD de la seconde évaluation prime-side de l'observable pré-`tsum`

Date : 2026-09-13

## Objet

Tester sans déplacement de but la route active :

```text
vrai OFF
-> sourceRowDifference / firstReturnTotalCurl
-> même événement premier canonique
-> seconde contrainte indépendante venant du côté premier
-> incompatibilité éventuelle.
```

Aucun OFF synthétique. Aucun socket équivalent à RH.

## TDD-0 — datum cible

Le datum analytique n'est plus à construire :

```text
sourceRowDifference rho (reflectConjZero rho) n k
```

est une valeur complexe orientée avant `tsum`, et

```text
firstReturnTotalCurl
 = sourceRowDifference(first edge)
   - sourceRowDifference(last edge)
```

est déjà exposé sur le même premier retour. Sa forme Perron à quatre points est également prouvée.

Verdict :

```text
PRE_TSUM_DATUM = PRODUCED
FIRST_RETURN_DATUM = PRODUCED
```

## TDD-1 — Perron -> carrier

`centeredPerronResidueSignature_ratio_eq_carrier_holonomy` prouve sur tout bloc que le quotient des résidus Perron centrés est exactement l'holonomie du `canonicalCarrier`.

La normalisation par `sqrt(P)` est commune et prime-only au niveau d'une échelle `P`.

Verdict :

```text
PERRON_TO_CARRIER_WELD = PRODUCED
COMMON_PRIME_SCALE_CENTERING = PRODUCED
THIS_IS_NOT_THE_MISSING_LINK = true
```

## TDD-2 — égalité directe/mirror interdite comme loi indépendante

`orientedFidelitySurface_iff_rh` est déjà prouvé. De même, les formes d'égalité directe/mirror, commutation interne ou naturalité critique listées dans les audits sont des sockets de force RH.

Verdict :

```text
DIRECT_MIRROR_EQUALITY_AS_INDEPENDENT_LAW = REJECTED_TARGET_STRENGTH
```

## TDD-3 — incidence ordonnée miroir ↔ orientations `tau15/tau51`

Le même `FullyAlignedSameEventContext` possède simultanément :

- la même paire vraie `rho / reflectConjZero rho` ;
- des défauts de ligne aux deux extrémités ;
- les lectures lossless par préfixes ordonnés ;
- un premier retour réel ;
- `oppositeEndpointOrientations`, qui donne `tau15/tau51` dans un ordre opposé aux deux bords.

Mais la recherche dans l'arbre courant et dans l'historique n'a trouvé aucun type :

```text
OrderedMirrorPrimeOrientationIncidence
```

ni aucun morphisme `rho/rho* <-> tau15/tau51` qui conserve la valeur complexe orientée.

`canonical_tau51_tau15_reflected_blockHolonomy_relation` ne remplit pas ce rôle : il exprime une covariance par conjugaison réciproque du carrier, valable aussi OFF, sans router les deux lignes vers les deux orientations premières.

Verdict :

```text
ORDERED_MIRROR_PRIME_ORIENTATION_INCIDENCE = ABSENT
H1_CURRENT_PRODUCER = NONE
H1_REFUTED_MATHEMATICALLY = false
```

## TDD-4 — grammaire première seule

`offline_member_leaves_complete_grammar_unchanged` prouve que le `CompleteGrammarBlock` complet — positions, gaps, transitions, patterns, familles, ordres, entrée/sortie, densités, assemblage — est identique même sous la présence d'un vrai membre OFF.

Plus fort : `offline_member_leaves_any_count_position_gap_object_unchanged` montre que toute fonction déterministe du triplet reconstruit `(count, position, gap)` est OFF-blind.

Donc aucune seconde évaluation de `sourceRowDifference`, qui dépend du membre et de `d = beta-1/2`, ne peut provenir du seul objet grammatical actuel.

Verdict :

```text
SECOND_EVALUATION_FROM_COMPLETE_GRAMMAR_ONLY = REFUTED
MZ_EQ_M_ALONE_CAN_CLOSE_OFF = false
MEMBER_SENSITIVE_PROVENANCE_IS_MANDATORY = true
```

## TDD-5 — reconstruction globale de zêta depuis les premiers

`PrimeDeterminesZetaAndZeros.lean` prouve :

```text
primes -> Euler product on Re(s)>1
       -> analytic continuation uniqueness
       -> same riemannZeta off s=1
       -> same nontrivial zero multiset and multiplicities.
```

Cette reconstruction est exacte, mais elle reconstruit également un éventuel vrai OFF. Elle permet donc de recalculer la même observable zéro depuis la fonction reconstruite, sans produire une deuxième contrainte incompatible.

Verdict :

```text
GLOBAL_PRIME_DETERMINATION_OF_ZERO_SOURCE = PRODUCED
AS_SECOND_INDEPENDENT_EVALUATION = SAME_INFORMATION
RH_DISCRIMINANT = false
```

## TDD-6 — calibration d'orientation

Le centrage analytique commun `P^(1/2)` existe déjà. Ce qui manque est plus strict : une calibration **d'orientation** déterminée par l'événement premier, indépendante de `rho`, de `d`, et non équivalente à l'égalité des deux entrées orientées.

Aucun producteur de ce type n'a été trouvé.

Verdict :

```text
COMMON_SCALE_CALIBRATION = PRODUCED
PRIME_FORCED_ORIENTATION_CALIBRATION = ABSENT
```

## TDD-7 — comparaison aux extrémités du premier retour

Les relations actuellement prouvées donnent :

- labels opposés aux extrémités ;
- ratios de premiers distincts ;
- covariance miroir par conjugaison réciproque ;
- forme exacte de `firstReturnTotalCurl` ;
- holonomies locales Perron/carrier.

L'égalité ou l'annulation inverse des actions terminales forcerait `d=0`, mais cette loi est déjà classée `TARGET_STRENGTH_SOCKET` et ne possède aucun producteur premier indépendant.

Aucune relation plus faible, prime-spécifique et discriminante n'est actuellement prouvée.

Verdict :

```text
FIRST_RETURN_ENDPOINT_ACTION_COMPARISON = ABSENT
EXACT_INVERSE_CANCELLATION = REJECTED_TARGET_STRENGTH
WEAKER_PRIME_SPECIFIC_CONSTRAINT = OPEN
```

## Objet réellement manquant après TDD

La forme encore scientifiquement admissible n'est pas un nouveau `primeSide` grammatical. Elle doit être un objet fibré, membre-sensible, mais dont la **valeur de comparaison** n'est pas simplement recalculée depuis `rho`.

Spécification minimale :

```text
FiberedPrimeOrientationEvent
  - canonical prime event / first-return block
  - true-zero provenance tag preserving rho vs mirror identity
  - ordered endpoint orientations tau15/tau51
  - common prime-forced orientation calibration
  - NO Perron value as an input field
  - NO beta/T as an input to the prime-derived comparison law
  - NO sourceRowDifference as an input to that comparison law
```

Puis un producteur séparé doit établir que le datum analytique `sourceRowDifference` est incident à cet objet. Seulement ensuite une loi prime-side indépendante peut être comparée au datum analytique.

Si la loi prime-side lit directement `beta`, `T`, `Perron`, `towerCharacter`, `canonicalCarrier` ou `sourceRowDifference`, elle est classée `SAME_INFORMATION`, pas seconde évaluation.

## Verdict E68

```text
PRE_TSUM_OBSERVABLE_EXISTS = true
PERRON_CARRIER_WELD_EXISTS = true
COMPLETE_GRAMMAR_SECOND_EVALUATION = REFUTED
GLOBAL_PRIME_RECONSTRUCTION_SECOND_EVALUATION = SAME_INFORMATION
ORDERED_MIRROR_PRIME_ORIENTATION_INCIDENCE = ABSENT
PRIME_FORCED_ORIENTATION_CALIBRATION = ABSENT
WEAKER_FIRST_RETURN_ENDPOINT_COMPARISON = ABSENT
CURRENT_ROUTE_CLOSED = false
CURRENT_ROUTE_AVAILABLE_SOLUTION = false
NEXT_VALID_TDD_TARGET = FiberedPrimeOrientationEvent / H1
```

## Estimation après TDD

L'ancienne impression qu'il manquait seulement « un petit raccord » est incorrecte. Le raccord analytique est déjà produit ; ce qui manque est une loi d'incidence/orientation réellement indépendante. La probabilité de fermeture de cette route avec les seuls objets actuels est donc faible. Une réussite exige un nouvel objet mathématique membre-sensible sur le côté premier, mais pas une nouvelle hypothèse terminale.