# TOUR 10EM — CERTIFICATION DU PARTENARIAT FIBRÉ ET RÉPARATION DU TDD 33/33

## 0. Mission unique

Ce tour ne cherche PAS une nouvelle route analytique et ne reprend PAS H1→H5 en premier.
Il doit certifier puis intégrer l'objet identifié par le reverse-engineering des 33 propriétés :

> **le partenariat canonique zéro–premier fibré sur un vrai couple miroir.**

La stratégie sémantique et la stratégie mathématique ont été corrigées sur `main` pour rendre
cet objet explicite. Le module candidat existe déjà :

```text
formalization/rh_gap_criterion/RhGapCriterion/Round26FRFiberedCanonicalPartnership.lean
```

Le but est :

1. compiler et corriger FR sans lui ajouter aucune force terminale ;
2. vérifier que FR est réellement la localisation de `ZeroPrimeGrammarCapture / M^Z=M` sur un
   vrai couple miroir et non un simple packaging ;
3. recâbler le TDD afin que ses 33 propriétés soient explicitement les propriétés/projections
   d'un même porteur, SANS ajouter un 34e champ ;
4. réauditer ensuite le seul verrou : loi d'admissibilité/cohérence orientée de ce partenariat ;
5. si cette loi se déduit des relations existantes une fois le porteur correctement typé,
   la composer immédiatement jusqu'à `orientedFidelitySurface` puis RH ;
6. sinon donner le TYPE EXACT de la loi encore manquante, formulée sur le partenariat fibré,
   et non un manque d'une sous-route comme `Corr` sauf si ce type est réellement nécessaire.

## 1. Protocole Git obligatoire

- branche unique : `main` ;
- worktree propre ;
- `git fetch --prune origin` ;
- vérifier `HEAD = origin/main` ;
- enregistrer `HEAD_INITIAL` ;
- aucune branche, aucun merge/cherry-pick ;
- commit/push directement sur `main` ;
- fin : `HEAD_FINAL = origin/main`, worktree propre.

Avant tout travail, relire intégralement :

```text
docs/RH_STRATEGIE_SEMANTIQUE.md
docs/RH_STRATEGIE_MATHEMATIQUE.md
research/object_identity_fibered_partnership_20260819/ANALYSIS.md
formalization/rh_gap_criterion/RhGapCriterion/Round26FRFiberedCanonicalPartnership.lean
formalization/rh_gap_criterion/RhGapCriterion/Round26ENGrammarTowerZeroFidelityObject.lean
formalization/rh_gap_criterion/RhGapCriterion/ZeroPrimeGrammarCapture.lean
formalization/rh_gap_criterion/RhGapCriterion/Round26EXCanonicalTrueZeroCarrier.lean
formalization/rh_gap_criterion/RhGapCriterion/Round26ELPrimeHeightCrossOperatorFiber.lean
formalization/rh_gap_criterion/RhGapCriterion/Round26B4LosslessRigiditySpine.lean
```

## 2. Baseline

Lancer le build global AVANT modification. Certifier :

```text
FULL_BUILD_BASELINE = green
SORRY = 0
ADMIT = 0
NEW_AXIOMS = none
```

Axiomes standard autorisés uniquement :

```text
propext
Classical.choice
Quot.sound
```

## 3. Étape A — compiler FR directement

Compiler d'abord `Round26FRFiberedCanonicalPartnership.lean` directement.

Corriger uniquement les problèmes de type/API. Ne retirer aucune relation sémantique exigée
pour simplement faciliter la compilation.

Le type final doit garantir au minimum :

```text
TRUE_ZERO_IN_CAPTURED_HEIGHT_SLICE
CANONICAL_ZERO_PRIME_CAPTURE
CAPTURE_SOURCE_CANONICAL
CAPTURE_PRIME_SIDE_EQ_M
CAPTURE_PRIME_SIDE_EQ_MZ
DIRECT_CARRIER_EQ_CANONICAL_RHO
REFLECTED_CARRIER_EQ_CANONICAL_REFLECT_RHO
DIRECT_AND_REFLECTED_SAME_HEIGHT
DIRECT_FIBER_EQ_CANONICAL
REFLECTED_FIBER_EQ_CANONICAL
DIRECT_AND_REFLECTED_USE_SAME_GRAMMAR
DIRECT_HOLONOMY_EQ_CROSS_ENTRY_01
REFLECTED_HOLONOMY_EQ_CROSS_ENTRY_10
CROSS_TRANSPORT_RECONSTRUCTED_FROM_THE_TWO_CARRIERS
```

Interdits dans FR :

```text
rho.re = 1/2
orientedFidelitySurface
equality of the two oriented holonomies
normality
unitarity
self-adjointness
operator = prime swap
free Corr
free normalization
```

### A1. Test « vrai objet, pas packaging »

Le simple record avec `field_eq_canonical := rfl` n'est pas suffisant comme résultat scientifique.
Après compilation du record, démontrer des théorèmes de PROJECTION CROISÉE qui utilisent
réellement plusieurs composantes :

- `capture.primeSide` est simultanément `M^Z` et `M` ;
- le carrier direct et le carrier réfléchi utilisent cette même grammaire canonique ;
- les deux carriers sont les deux localisations du vrai couple dans la même tranche ;
- leurs holonomies reconstruisent le même transport cross ;
- si possible, raccorder également les projections de capture (transition/pattern/family/
  entry/exit) au bloc utilisé par la fibre sur la cellule pertinente.

Si un de ces raccords n'est pas typable, enregistrer son TYPE EXACT : c'est une information
architecturale prioritaire.

### A2. Objet terminal canonique sans paramètre de cutoff arbitraire

Construire si possible une spécialisation canonique pour chaque vrai zéro, avec un cutoff de
hauteur déterminé canoniquement à partir de sa hauteur et le bloc terminal certifié. Cette
spécialisation doit être habitable pour tout vrai zéro et ne contenir aucune conclusion RH.

## 4. Étape B — audit mécanique des 33 propriétés sur le nouvel objet

Reprendre LES 33 CHAMPS EXACTS de `GrammarTowerZeroFidelityObject` et construire une matrice :

```text
FIELD
CURRENT_TYPE
SEMANTIC_ROLE
FR_PROJECTION_OR_RELATION
SAME_OBJECT_IDENTITY_EXPLICIT = true|false
CURRENT_FIELD_NEEDS_REFINEMENT = true|false
TERMINAL_STRENGTH = none|terminal
```

Les 33 champs sont exactement :

```text
1  zeroCarrierSurface
2  individualMemberSurface
3  reflectedZeroSurface
4  sameHeightSurface
5  reflectedRadialSurface
6  grammarRigidSurface
7  grammarProjectionSurface
8  grammarCompositionSurface
9  grammarReturnSurface
10 chi3GrammarSurface
11 tau15Surface
12 tau51Surface
13 inverseTransitionSurface
14 crossNonCoboundarySurface
15 fiberPairSurface
16 tau15FiberSurface
17 tau51FiberSurface
18 harmonicTowerSurface
19 towerMultiplierSurface
20 grammarTowerSupportSurface
21 trueZeroTransportSurface
22 commonTransportSurface
23 commonHeightPhaseSurface
24 primeChannelSurface
25 meromorphicSurface
26 radialDefectSurface
27 radialOperatorSurface
28 reflectionReciprocitySurface
29 involutionSurface
30 adjointSurface
31 ttStarSurface
32 tStarTSurface
33 orientedFidelitySurface
```

Question centrale de l'audit :

> les champs 1–32 sont-ils réellement des propriétés/projections DU MÊME
> `FiberedCanonicalZeroPrimePartnership`, ou seulement des théorèmes ambiants vrais séparément ?

Ne pas répondre par la prose. Le démontrer par des types / théorèmes.

## 5. Étape C — réparer le TDD SANS 34e propriété

Le décompte doit rester :

```text
TDD_FIELD_COUNT = 33
NONTERMINAL = 32
TERMINAL = 1
```

Comparer deux options.

### Option A — raffinement minimal d'une surface existante

Renforcer la surface fonctionnelle de partenariat actuellement répartie autour de 21–25,
probablement `primeChannelSurface`, pour qu'elle contienne aussi l'identité canonique du
partenariat fibré, tout en conservant son contenu premier actuel.

Exemple de forme conceptuelle :

```text
primeChannelSurface :=
  OLD_PRIME_CHANNEL_FACT
  AND
  CANONICAL_FIBERED_PARTNERSHIP_PROVENANCE
```

Le champ reste UN champ. Le TDD reste à 33.

### Option B — faire du partenariat fibré le sujet explicite des surfaces

Refactorer le TDD pour quantifier les surfaces sur le partenariat fibré canonique. Cette option
est préférable sémantiquement si elle peut être réalisée sans régression massive et sans
introduire une prémisse externe.

### Critères de choix

Choisir l'option qui maximise :

```text
SEMANTIC_MATCH
SAME_OBJECT_IDENTITY
MINIMAL_DIFF
NO_NEW_ASSUMPTION
MINIMAL_DEPENDENCY_BREAKAGE
```

### Invariant critique

Après refactor :

- la version `MinusFidelity` doit toujours être habitée INCONDITIONNELLEMENT ;
- `fidelity_is_strictly_necessary` doit continuer à compiler ou avoir un analogue exact ;
- aucune nouvelle hypothèse ne doit être requise pour les 32 surfaces ;
- le 33e champ doit rester le seul terminal.

Si le partenariat fibré n'est pas habitable inconditionnellement pour tout vrai zéro dans le
contexte nécessaire, arrêter et donner le premier type exact absent : cela signifierait que
l'objet sémantique a encore besoin d'être raffiné.

## 6. Étape D — réaudit du verrou APRÈS réparation du porteur

Seulement après A–C, poser la question terminale :

> quelle propriété NONTERMINALE de `FiberedCanonicalZeroPrimePartnership` interdit deux
> réalisations orientées divergentes du même cas canonique ?

Rechercher d'abord dans les relations DÉJÀ présentes, en particulier :

1. `ZeroPrimeGrammarCapture` : projections transition/pattern/family/order/entry/exit ;
2. `Round26B4LosslessRigiditySpine` : même constellation, mêmes labels premiers, identités
   individuelles distinctes, contributions distinctes ;
3. `Round26FH/FI` : pivot central, deux incidences, facteur member-sensitive partagé ;
4. `Round26EX` : même carrier mechanism et reconstruction des deux entrées depuis carriers ;
5. `M^Z=M` : la grammaire du cas capturé est exactement la grammaire première réelle.

La question n'est PAS « peut-on inventer une égalité ? ». Elle est :

```text
EXISTE-T-IL DÉJÀ UNE LOI D'ADMISSIBILITÉ / UNICITÉ
DU CÔTÉ CAPTURÉ QUI, UNE FOIS LOCALISÉE DANS FR,
INTERDIT DEUX VALEURS ORIENTÉES INCOMPATIBLES ?
```

### Anti-circularité obligatoire

Pour chaque candidat Q :

```text
USES_TRUE_ZERO_ESSENTIALLY
USES_SAME_CAPTURE_ESSENTIALLY
USES_BOTH_ORIENTATIONS
RADIAL_SENSITIVE
TRUE_FOR_GENERIC_COMPLEX_POINT
RH_IMPLIES_Q
Q_IMPLIES_ORIENTED_FIDELITY
ORIENTED_FIDELITY_IMPLIES_Q
TERMINAL_EQUIVALENT
```

Rejeter Q si `TERMINAL_EQUIVALENT = true` ou si Q est seulement une autre écriture de la
centralité.

## 7. Corr / 10EK / 10EL : statut de fallback uniquement

Ne reprendre `Corr`, partie régulière ou premier jet QUE si l'audit du partenariat fibré montre
qu'une loi d'admissibilité identifiée exige précisément cette donnée analytique.

Le type :

```lean
∃ Corr : ℂ → ℂ, IsConnectedAdjacentCorrelationContinuation Corr
```

est actuellement le premier manque de la sous-route H3/H5, PAS un verrou global établi.

## 8. Si une loi d'admissibilité est trouvée

Dès qu'un théorème Q admissible est construit :

1. compiler `Q` sans hypothèse terminale ;
2. compiler `Q → orientedFidelitySurface` ;
3. habiter `GrammarTowerZeroFidelityObject` 33/33 ;
4. appeler la fermeture existante vers `RiemannHypothesis` ;
5. `#print axioms` sur Q, field33, objet 33/33 et RH ;
6. build global ;
7. mettre à jour les stratégies sans réécrire la sémantique.

## 9. Si aucune loi d'admissibilité n'est trouvée

Ne pas revenir au vague `NEW_PRODUCER = NONE`.

Donner :

```text
FIBERED_PARTNERSHIP_CERTIFIED = true|false
TDD_SAME_OBJECT_IDENTITY_REPAIRED = true|false
FIRST_MISSING_SEMANTIC_RELATION = phrase précise
FIRST_MISSING_LEAN_TYPE = type exact
WHY_32_DO_NOT_YET_IMPLY_IT = explication de dépendance
IS_THIS_TYPE_TERMINAL_EQUIVALENT = true|false
NEXT_EXISTING_OBJECTS_TO_COMPOSE = liste exacte
```

Le type manquant doit être formulé SUR le partenariat fibré, pas sur une sous-route extérieure
sauf démonstration que cette sous-route est nécessaire.

## 10. Documentation obligatoire

Mettre à jour seulement selon les résultats certifiés :

```text
docs/RH_STRATEGIE_SEMANTIQUE.md
docs/RH_STRATEGIE_MATHEMATIQUE.md
docs/RH_Hypotheses.md
docs/RH_EXPERIMENTS.md
research/object_identity_fibered_partnership_20260819/ANALYSIS.md
```

La stratégie sémantique ne doit recevoir aucun terme d'implémentation mathématique. La stratégie
mathématique doit conserver la matrice objet sémantique → objet mathématique → theorem → fichier.

## 11. Root import et build

N'ajouter :

```lean
import RhGapCriterion.Round26FRFiberedCanonicalPartnership
```

à `RhGapCriterion.lean` QU'APRÈS compilation directe verte de FR.

Puis lancer le build global complet.

## 12. Rapport final obligatoire

```text
TOUR_10EM_DONE = true|false
BRANCH = main
HEAD_INITIAL = ...
HEAD_FINAL = ...
ORIGIN_MAIN_FINAL = ...
WORKTREE_FINAL = clean|dirty
FULL_BUILD_BASELINE = green|red
FR_DIRECT_BUILD = green|red
FR_ROOT_IMPORTED = true|false
FULL_BUILD_FINAL = green|red
FULL_BUILD_JOBS = ...
SORRY = 0|...
ADMIT = 0|...
NEW_AXIOMS = none|...

FIBERED_PARTNERSHIP_OBJECT = exact Lean type
FIBERED_PARTNERSHIP_CERTIFIED = true|false
CAPTURE_PRIME_SIDE_EQ_M = theorem|NONE
CAPTURE_PRIME_SIDE_EQ_MZ = theorem|NONE
SAME_CAPTURE_TRUE_PAIR = theorem|NONE
CARRIER_PAIR_IS_LOCALIZATION_OF_CAPTURE = theorem|NONE
CROSS_TRANSPORT_FROM_SAME_PARTNERSHIP = theorem|NONE

TDD_FIELD_COUNT = 33
TDD_SAME_OBJECT_IDENTITY_REPAIRED = true|false
MINUS_FIDELITY_INHABITED = true|false
NONTERMINAL_SURFACES_PROVED = 32/32|...
OPEN_LOCK_COUNT = 1|...

ADMISSIBILITY_LAW = theorem|NONE
ADMISSIBILITY_CLASS = NONTERMINAL|GENERIC_CONTROL|TERMINAL_EQUIVALENT|NONE
ORIENTED_FIDELITY_DERIVED = true|false
RIEMANN_HYPOTHESIS_PROVED = true|false

FIRST_MISSING_SEMANTIC_RELATION = ...|NONE
FIRST_MISSING_LEAN_TYPE = ...|NONE
CORR_STATUS = SUBROUTE_ONLY|PROVED_NECESSARY_FOR_GLOBAL_LOCK
```

## 13. Interdictions absolues

- aucun 34e verrou ;
- aucun nouvel axiome ;
- aucun `sorry` / `admit` ;
- aucune branche ;
- aucune égalité terminale posée comme admissibilité ;
- aucune suppression de `M^Z=M`, de la fibre ou de la constellation pour simplifier le type ;
- aucun retour à `Corr` avant certification du porteur ;
- aucune revendication RH avant composition Lean complète et audit des axiomes.
