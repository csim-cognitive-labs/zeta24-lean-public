# CERTIFICATION — RÉALIGNEMENT TOTAL RH SUR LES DEUX MAÎTRES (2026-08-31)

```text
HEAD_INITIAL=24552f1c11c64ad7c8d75b9a52c1ca73527a7255
HEAD_FINAL=<commit de cette mission>

SEMANTIC_MASTER_SHA_INITIAL=b3c3bdb9cf1faeca729c80dfd4c9775ed60f7a2f
SEMANTIC_MASTER_SHA_FINAL=b3c3bdb9cf1faeca729c80dfd4c9775ed60f7a2f
SEMANTIC_MASTER_CHANGED=false

ACTIVE_SECOND_ONTOLOGY_NAMES=0
DUPLICATE_SEMANTIC_OBJECTS=0
SECOND_CONTACT_SYSTEM_PRESENT=false
INVENTED_CLOSURE_CONDITIONS_PRESENT=false

SORRY_COUNT=0
ADMIT_COUNT=0
NEW_AXIOMS=0
AXIOMS=[propext, Classical.choice, Quot.sound]
FULL_BUILD=GREEN (RhGapCriterion + RiemannHypothesisProof)

ROUTE_1_DIRECT_SEMANTIC_CHAIN_STATUS=PARTIAL — tous les maillons hors §18 démontrés ;
  bloqué sur ZeroPrimeGrammarCorrespondenceExact (§18), qui dépend de §17
  PrimeHistoryFromZeros, non défini fidèlement.
ROUTE_2_DIRECT_SEMANTIC_CHAIN_STATUS=PARTIAL — persistance de la déformation démontrée à
  tout étage ; visibilité arithmétique finie et non-compensation reconstruite non démontrées.
FIRST_RETURN_STATUS=PROVED (bloc premier, état grammatical, même membre aux deux bords)
RIEMANN_HYPOTHESIS_STATUS=NOT_PROVED
```

## 1. État initial constaté

`main` @ `24552f1c` était **ROUGE** : `RiemannHypothesisProofProposal` ne compilait pas
(`ContactGrammaticalPosition.lean:192` dependent elimination,
`CanonicalPrimeEvent.lean:150` type mismatch). `RhGapCriterion` et `RiemannHypothesisProof`
étaient verts. `lake build` sans arguments ne compile pas les trois bibliothèques.

Le maître mathématique et le prompt de mission ont été réécrits sur `origin/main` pendant la
session (commits `d45dc190`..`4e7d455c`). La fusion a **conservé intégralement** leurs versions ;
la racine Lean a ensuite été réalignée sur cette version-là.

## 2. Dé-duplication

| SEMANTIC_OBJECT | CANONICAL_MATH_OBJECT | CURRENT_LEAN_REPRESENTATIONS | ACTION |
|---|---|---|---|
| vrai zéro non trivial | `ZeroNonTrivial` | `IsNontrivialZetaZero` | RENAME |
| zéro trivial | `ZeroTrivial` | `IsTrivialZetaZero` | RENAME |
| position radiale / hauteur / multiplicité | `BetaForZero` / `GammaForZero` / `MultiplicityForZero` | `zeroBeta` / `zeroGamma` / `zeroMultiplicity` | RENAME |
| miroir / conjugué / quartet | `FunctionalMirrorForZero` / `ConjugateForZero` / `FunctionalQuartetForZero` | `functionalMirror` / `conjugateZero` / — | RENAME + ajout |
| paire de contacts | `ContactPairForZero rho stage` | `trueZeroLeftContact` + `trueZeroRightContact` + `harmonicTowerContactPair` (**DEUX systèmes**) | INLINE en UN système |
| cellule du zéro | `CellForZero` | absente (seule la cellule première existait) | AJOUT |
| centre | `CenterForZero` | absent | AJOUT |
| premier central | `CentralPrimeForZero` | `trueZeroContactCenter` (médiane), `cellMidpoint` ((L+R)/2), `contactCenterPrimeEvent` | REMOVE_FROM_ACTIVE_GRAPH + redéfinition canonique |
| Tour | `HarmonicTower` | `harmonicTowerContactPair` | INLINE |
| grammaire des zéros | `ZeroGrammar*` | `membersAtHeight`, `zeroHeightRelationIsNull` | RENAME |
| — | — | `CenterPrimeEvent`, `MirrorPointsToSameCenterPrime`, `CenterPrimeSeparatesSameHeightMembers`, `ContactsDetermineDistinctCenterPrimes`, `GrammaticalNullityIsTransported`, `ContactCenterPoint`, `CenterPointIsOccupiedByCanonicalPrime`, `DeterminedByPrimeReading` | ARCHIVE |
| — | — | arbre `RiemannHypothesisProofProposal/` (`TrueZeroGrammarEvent`, `CanonicalPrimeEvent`, `MasterCentreLaw`, `PrimeEventContactBranch`, `SemanticStructuralRaccord`, …) | ARCHIVE |
| — | — | `RhGapCriterion/` (532 fichiers) | REMOVE_FROM_ACTIVE_GRAPH — conservé comme provenance, compile vert ; seul `ZetaTrivialZeroSimplicityP4_5` est réutilisé, réexposé une seule fois |

Archives : `archive/rh_lean_provenance_20260831/`.
Bibliothèque Lake `RiemannHypothesisProofProposal` retirée de `lakefile.toml`.

## 3. Racine active réalignée

`formalization/rh_gap_criterion/RiemannHypothesisProof/` — 17 modules, ordre des maîtres.
Tous les objets publics portent un nom du maître mathématique, à trois exceptions
explicitement autorisées : `Internal.contactPhase`, `Internal.mirrorContactDilation`
(primitives sous le capot) et `NoRealZetaZeroInOpenUnitSegment` (fait classique orthogonal
Mathlib, exposé une seule fois, et **démontré** dans `RealSegmentNonvanishing.lean`).

**Un seul système de contacts** : `ContactPairForZero rho stage`, dont `HarmonicTower rho stage`
est la lecture par définition. L'indice périodique tangent n'apparaît dans aucune signature.

**Cellule / centre / premier central** (correction du 2026-08-31, maître §8) :

```text
CellForZero rho stage      : Set ℝ  -- cellule GÉOMÉTRIQUE du zéro, bornée par ses contacts
CenterForZero rho stage    : ℕ      -- centre unique, position de PrimeHistory
CentralPrimeForZero        : ℕ      -- = PrimeAtIndex (CenterForZero rho stage)
PrimeReadingOfCellForZero  : Set ℕ  -- lecture première DÉRIVÉE de la cellule du zéro
```

Ni moyenne, ni médiane d'échantillon, ni nearest prime, ni rang de zéro, ni puissance première.

**Géométrie propre du régime trivial** (maître §3.1) : nouveau module
`TrivialZeroGeometry.lean`. Hauteur nulle ⇒ AUCUNE paire de contacts, aucune cellule, aucun
centre, aucun premier central ; multiplicité exactement `1` ; aucun quartet non trivial ne
modifie la famille triviale.

## 4. Théorèmes réellement démontrés (extrait, tous inconditionnels)

```text
§2–§5   ZeroTrivialIsZeroZeta, ZeroNonTrivial*, FunctionalMirrorForZeroIsZeroNonTrivial,
        FunctionalMirrorPreservesGamma/ComplementsBeta/PreservesMultiplicity/IsInvolutive,
        FunctionalMirrorEqualsZeroIffCentral, ConjugateForZero*,
        NonCentralFunctionalQuartetHasFourDistinctZeros
§3.1    ZeroTrivialMultiplicityIsOne, ZeroTrivialHasNoContactGeometry,
        FunctionalQuartetDoesNotModifyZeroTrivialFamily
§6      NonCentralFunctionalMirrorCreatesZeroHeightGap,
        ZeroHeightCollisionDoesNotMergeFunctionalMirrorMembers
§7      ContactsRecoverGammaForZero / BetaForZero / ZeroIdentity,
        SameContactsSameStageGiveSameZero, NonCentralFunctionalMirrorHasDifferentContacts
§8      ContactsDetermineCellForZero, ContactsDetermineCenterForZero, CenterForZeroIsUnique,
        CenterForZeroIsOccupiedByCentralPrimeForZero, CentralPrimeForZeroIsPrime
§9      ContactsPreserveZeroGrammarPosition / Neighborhood / Gap / Transition / Pattern /
        Family / Order
§10     CentralPrimeDeterminesWholePrimeEnvironment,
        SameContactsSameStageDetermineSamePrimeEnvironment
§11–§12 HarmonicTower* (11 théorèmes), NonCentralZeroHasNonZeroRadialDeformation,
        FunctionalMirrorContactDeformationPersistsInHarmonicTower
§13–§14 CompleteNonTrivialZeroSource*, ZeroGrammarIsMemberSensitive,
        DistinctZerosAtSameHeightRemainDistinctInZeroCount
§15–§16 PrimeAtIndexStrictlyIncreasing, PrimeHistoryIsImmutable,
        VonMangoldtRelationRigidifiesPrimeHistory, VonMangoldtRelationDeterminesPrimeCount
§19     PrimeHistoryDistinctEventsCannotCarryNullCorrespondingRelation
§20     CollectiveCompensationDoesNotEraseIndividualZero (niveau contacts + ZeroGrammar)
§24–§25 TwoTransitionPrimeBlockHasUniqueCentralPrime, FirstReturnForPrime*,
        NonCentralFirstReturnCannotEraseRadialDeformation
§32     ZeroNonTrivialIsCentral_iff_riemannHypothesis (pont Mathlib, sans prémisse ajoutée)
```

31 déclarations passées au `#print axioms` : toutes sur `[propext, Classical.choice, Quot.sound]`.

## 5. Le seul blocage restant, localisé et démontré

Le maillon manquant est le §17 : `PrimeHistoryFromZeros` n'est pas définissable fidèlement
sous Mathlib v4.31.0 (il exige la formule explicite sommée sur toute la source des zéros).
Le définir comme `PrimeHistory` serait une identité de façade ; le définir par le rang d'un
zéro serait `rang zéro = rang premier`, interdit. Sans lui, §18
(`ZeroPrimeGrammarCorrespondenceExact`) et les deux terminaux §19 / §21 restent non démontrés.

Le verrou arithmétique sous-jacent est **localisé et démontré** :

```lean
theorem CentralPrimeSeparatesIffPrimeCountSeparates
theorem CentralPrimeDoesNotSeparate_of_noPrimeInSliver
theorem PrimeCount_eq_of_no_prime_in_Ioc
```

Sur l'attachement canonique, séparer membre et miroir équivaut exactement à l'existence d'un
premier canonique dans la fente multiplicative entre les deux contacts gauches. Mathlib
s'arrête à Bertrand ; la fente peut être arbitrairement mince.

## 6. Audit — proposition « route 1 interne à ZeroGrammar » (2026-08-31)

Proposition reçue en cours de session : refermer la première contradiction entièrement dans
`ZeroGrammar` par un théorème unique « deux membres distincts portent un écart de hauteur non
nul ».

Le maître mathématique §19, réécrit sur `origin/main` pendant la session, **interdit
explicitement** ce théorème : « NE PAS inventer un théorème du type “distinct zero members imply
non-null zero gap” : ce n'est pas la contradiction du maître. »

La proposition a donc été implémentée **en audit**, confinée au namespace
`RiemannHypothesisProof.Audit`, hors de toute chaîne active, et sa force exacte est **certifiée
par compilation** :

```lean
theorem Audit.zeroGrammarShortcut_iff_riemannHypothesis :
    Audit.ZeroGrammarDistinctnessForcesNonNullGap ↔ RiemannHypothesis
```

Le raccourci est donc exactement de la force de RH : il déplace la dette au lieu de l'acquitter.
C'est la raison mathématique compilée de l'interdiction du §19. `ZeroGrammarIsMemberSensitive`,
déjà démontré, ne le donne pas : deux membres distincts peuvent différer par `BetaForZero`
seul, à `GammaForZero` égal.

Un second audit, `Audit.strength_of_C1_and_C2`, établit la même équivalence pour **tous** les
attachements `c : ℂ → ℕ` : une erreur d'encodage ne peut pas expliquer la non-clôture.
