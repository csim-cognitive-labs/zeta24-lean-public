# Audit critique — réimplémentation sémantique → mathématique → Lean complète

Date : 2026-08-19
Base auditée : `3c96cd5180d7dc3a239578f4ca0980a0da436426`
Statut : **SOURCE ARCHITECTURALE POUR LA RÉIMPLÉMENTATION COMPLÈTE**

## 1. Verdict sur le Tour 10EM

Le Tour 10EM n'est pas nul : il certifie `Round26FRFiberedCanonicalPartnership.lean`, root-importe FR, conserve 33 champs TDD, raffine le champ 24 avec `CanonicalFiberedPartnershipProvenance`, et prouve que l'égalité directe des deux holonomies est terminale (`CanonicalFiberedPartnershipOrientedCoherence ↔ RiemannHypothesis`). Ces résultats doivent être conservés comme contrôles et composants candidats.

Mais le verdict `TDD_SAME_OBJECT_IDENTITY_REPAIRED = true` est **trop fort sémantiquement**. L'audit complet descend depuis `RH_STRATEGIE_SEMANTIQUE.md` vers les types Lean et révèle plusieurs soudures non implémentées ou insuffisamment typées. Le problème n'est plus réparable par un simple ajout de conjonction au champ 24 : il faut reconstruire une colonne vertébrale Lean dont les types imposent réellement la correspondance sémantique.

Le compteur logique reste un verrou terminal, mais plusieurs dettes d'implémentation doivent être fermées avant de pouvoir affirmer que les 32 propriétés sont les propriétés du même objet.

## 2. Faille principale : la capture locale n'est pas réellement localisée sur le vrai couple

Dans `ZeroPrimeGrammarCapture n k` :

- `zeroSide = zeroConstellationGrammarBlockOf source height n k` ;
- `primeSide = encodeZeroGrammar source n k`.

Le même couple d'indices `n,k` est utilisé des deux côtés, alors que la sémantique interdit de définir le partenariat comme un matching de rang zéro ↔ rang premier. Tant qu'aucun théorème ne justifie une relation entre ces indices, ils doivent être séparés.

De plus, `encodeZeroGrammar source n k` dépend de la **source zéro globale** via `sourceZeroChannel`; il ne dépend pas de la fenêtre locale `zeroSide`. Le record place donc une fenêtre de zéros et un bloc premier dans la même structure sans prouver que le second est le bloc partenaire de cette fenêtre.

Dans FR, `carrier_pair_localizes_captured_true_pair` prouve seulement que `rho` et son miroir appartiennent à `zeroHeightFinset P.capture.source T`. Il ne prouve pas qu'ils appartiennent à `P.capture.zeroSide.members`, donc à la fenêtre locale effectivement capturée.

La spécialisation `canonicalFiberedPartnershipAtZero rho` utilise `n=2,k=2` pour tout zéro arbitraire. Il n'existe aucun théorème disant qu'un zéro arbitraire et son miroir appartiennent à la fenêtre zéro de rang 2 et longueur 2. Le nom « localizes captured true pair » est donc sémantiquement plus fort que son type réel.

## 3. Faille bloc / ancrages

`FiberedCanonicalZeroPrimePartnership T n k` est générique en `n,k`, mais ses théorèmes de carrier utilisent toujours :

```lean
P.directCarrier.toBlockHolonomy 2 4
P.reflectedCarrier.toBlockHolonomy 2 4
```

La capture porte le bloc premier `n,k`, alors que les carriers utilisent le bloc fixe `[2,4)`. La spécialisation TDD `n=2,k=2` rend ces indices compatibles pour le cas terminal choisi, mais elle ne prouve pas que ce bloc fixe est **le bloc partenaire sélectionné par le partenariat d'un zéro arbitraire**. Deux options seulement sont sémantiquement valides :

1. démontrer une vraie loi de sélection qui associe à chaque couple zéro ce bloc fixe ; ou
2. généraliser le carrier/tour au bloc réellement sélectionné.

Le type ne doit jamais faire croire qu'un bloc arbitraire `n,k` est déjà celui du carrier si le théorème utilise `2,4`.

## 4. Faille capture.primeSide ↔ grammaire effectivement utilisée par le carrier

FR prouve :

```text
capture.primeSide = M = M^Z
carrier.toGrammarState m = grammarPrimeStateChi3 m
```

mais ne prouve pas que l'état, les transitions ou le retour du carrier sont **les projections du `primeSide` de cette capture précise**. Les deux objets coïncident séparément avec des objets canoniques globaux. Une réimplémentation fidèle doit construire les carriers à partir du bloc partenaire sélectionné, ou fournir des théorèmes explicites de projection `capture.primeSide -> carrier/tower` avec cohérence des indices.

## 5. Faille trouble collectif ↔ différence radiale

Deux chaînes sont compilées séparément :

```text
rho hors ligne
 -> miroir distinct
 -> même hauteur
 -> collision / gap interne nul dans la constellation
```

et

```text
rho / miroir
 -> fibre / carrier / tour
 -> transport orienté
 -> défaut radial signé
```

Aucun théorème ne montre actuellement que ces deux manifestations sont les projections d'un **même objet de défaut du couple miroir**. Il ne faut surtout pas affirmer une égalité numérique entre gap vertical nul et défaut radial : ce sont deux projections différentes. Il faut un objet commun, par exemple `MirrorPairDefect`, dont on déduit séparément :

- la collision de hauteur / le trouble de constellation ;
- la séparation latérale signée ;
- sa représentation dans la fibre/carrier/tour.

C'est la manière correcte d'implémenter la « différence propre » sémantique.

## 6. Faille de persistance

La stratégie sémantique exige la persistance : la différence propre doit rester identifiable quand on change de niveau de description. Le dépôt possède des détecteurs de trouble dans la constellation et des détecteurs radiaux dans l'opérateur, mais pas une chaîne typée :

```text
MirrorPairDefect
 -> constellation manifestation
 -> localized partnership
 -> selected prime block
 -> harmonic tower
 -> direct/reflected carriers
 -> oriented transport
 -> radial manifestation
```

Cette chaîne de provenance doit être un théorème ou une famille de projections du même objet, pas une lecture documentaire a posteriori.

## 7. Faille TDD : la conjonction du champ 24 ne rend pas les 33 champs dépendants du même objet

Le TDD reste :

```lean
structure GrammarTowerZeroFidelityObject : Prop where
  field1 : forall ...
  ...
  primeChannelSurface : OLD_FACT ∧ CanonicalFiberedPartnershipProvenance
  ...
  field33 : ...
```

Ajouter `CanonicalFiberedPartnershipProvenance` dans le champ 24 prouve qu'un partenariat fibré canonique existe pour chaque vrai zéro. Cela ne transforme pas les autres champs en propriétés **d'un paramètre commun `P`**. Ils restent des propositions ambiantes universelles.

La prochaine formalisation doit préférer un type dépendant du porteur réel, par exemple conceptuellement :

```lean
structure FiberedPartnershipTDD (P : CanonicalLocalizedZeroPrimePartnership ...) : Prop where
  ... 33 propriétés de P ...
```

ou une architecture équivalente prouvant mécaniquement que chaque surface est une projection du même objet. Le nombre de propriétés reste exactement 33 ; l'identité du sujet n'est pas une 34e propriété.

## 8. Hiérarchie grammaticale : couverture à revérifier

La sémantique distingue : membre, gap, transition, pattern, occurrence, famille de patterns, succession, entrée/sortie, assemblage, méta-pattern, organisation globale. `CompleteGrammarBlock` couvre une grande partie de cette hiérarchie, mais la notion sémantique de **famille de patterns** comme regroupement de plusieurs patterns remplissant le même rôle n'est pas clairement représentée par un type distinct. `family` est actuellement surtout une famille primitive de gap/transition et `familyOrder` son ordre.

Opus doit auditer cette correspondance au lieu de présumer qu'un nom similaire suffit. Si la notion sémantique n'est pas réellement nécessaire à la preuve, le document sémantique doit être raffiné explicitement ; sinon le Lean doit l'implémenter.

## 9. Multiplicité, méta-pattern, densité globale, trouble : présents mais hors porteur terminal

La grammaire complète des zéros contient réellement multiplicités, symétries, ordres, patterns, familles et comptage global. Le méta-pattern possède aussi des modules historiques. Cependant ces éléments ne sont pas actuellement des projections explicites du partenariat fibré/TDD terminal.

La réimplémentation doit décider, selon la sémantique maîtresse, lesquels sont nécessaires au porteur terminal et les relier explicitement. Elle ne doit ni les perdre ni prétendre qu'ils sont utilisés s'ils ne le sont pas.

La « densité globale » Lean doit rester décrite pour ce qu'elle est réellement (comptage/valeur en un point, champs theta) et ne jamais être surinterprétée comme densité asymptotique.

## 10. Objets Lean sans rôle sémantique actif

Plusieurs objets techniques restent valides comme ressources low-level : partie régulière, jets, `Corr`, identités génériques de cellule, normalité, etc. Ils ne doivent entrer dans la nouvelle preuve que si une étape sémantique précise les exige.

Un théorème qui compile sans correspondant sémantique doit être marqué `LOW_LEVEL_RESOURCE`, `GENERIC_CONTROL` ou `HISTORICAL_ROUTE`, pas intégré automatiquement à la colonne vertébrale.

## 11. Candidats historiques à auditer, sans obligation de réutilisation

Opus doit examiner au minimum comme candidats, jamais comme autorités :

- `ZeroPrimeGrammarCapture` / `canonicalCapture` ;
- `CompleteGrammarBlock` ;
- `ZeroConstellationGrammarBlock` ;
- `ConstellationPrimePatternCrosswalkCell` ;
- `SemanticStructuralRaccord` et la chaîne BA ;
- les objets de lossless rigidity spine 10AJ/10AL ;
- `PrimeHeightCrossPairFiber` ;
- `CanonicalTrueZeroTransformedGrammarCarrier` ;
- `FiberedCanonicalZeroPrimePartnership` FR ;
- cellules premières génériques `Round26FLGenericPrimeCell` ;
- pivot central FH/FI ;
- TDD EN/FS.

Pour chaque candidat : conserver seulement s'il satisfait le type sémantique exact. Sinon proposer et implémenter un nouvel objet mieux typé.

## 12. Architecture cible à tester

La nouvelle colonne vertébrale doit séparer les niveaux suivants :

```text
PRIME HISTORY + COMPLETE GRAMMAR

ZERO HISTORY + COMPLETE CONSTELLATION

GLOBAL ZERO<->PRIME PARTNERSHIP
  - source complete
  - M^Z = M
  - no rank matching by definition

LOCAL ZERO CONTEXT
  - true member
  - mirror member
  - exact constellation/window membership
  - multiplicity / height / symmetry / order
  - MirrorPairDefect

PARTNERSHIP LOCALIZATION
  - zero local indices distinct from prime-block indices
  - explicit theorem/relation selecting the partner prime block
  - exact anchors
  - primeSide actually used by the local tower/carrier

HARMONIC TOWER OF THAT LOCALIZED PARTNERSHIP
  - same block
  - same anchors
  - same height
  - two orientations preserved

DIRECT / REFLECTED CARRIERS AS PROJECTIONS OF SAME P

PERSISTENCE THEOREMS
  - constellation manifestation of defect
  - radial/tower manifestation of same defect

TDD(P)
  - exactly 33 properties of the same P
  - fields 1..32 nonterminal and inhabited
  - field 33 oriented fidelity

NONTERMINAL ADMISSIBILITY THEOREM
  -> field 33
  -> critical line
  -> RH
```

## 13. Statut exact après cet audit

```text
TOUR_10EM_COMPILE_RESULT = VALID
FR_CERTIFIED = true
TDD_FIELD_COUNT = 33
FIELD24_PROVENANCE_REPAIR = REAL_BUT_INSUFFICIENT_FOR_PERFECT_SEMANTIC_ALIGNMENT
TDD_SAME_OBJECT_IDENTITY_REPAIRED = NOT_YET_JUSTIFIED_AT_FULL_SEMANTIC_LEVEL
EXACT_PAIR_IN_CAPTURE_ZERO_WINDOW = NOT_PROVED
ZERO_WINDOW_TO_SELECTED_PRIME_BLOCK_RELATION = NOT_PROVED
RANK_DECOUPLING = NOT_IMPLEMENTED
CAPTURE_PRIMESIDE_TO_CARRIER_GRAMMAR_WELD = INCOMPLETE
CAPTURE_BLOCK_TO_CARRIER_BLOCK_WELD = ONLY_SPECIALIZED/NOT_SEMANTICALLY_SELECTED
MIRROR_DEFECT_COMMON_OBJECT = NOT_IMPLEMENTED
CONSTELLATION_DEFECT_TO_RADIAL_DEFECT_PERSISTENCE = NOT_IMPLEMENTED
TDD_DEPENDENT_ON_ONE_P = NOT_IMPLEMENTED
ORIENTED_ADMISSIBILITY_LAW = NOT_PROVED
ORIENTED_FIDELITY_DERIVED = false
RIEMANN_HYPOTHESIS_PROVED = false
```

## 14. Règle scientifique pour la réimplémentation

La stratégie sémantique est l'autorité. La nouvelle implémentation doit aller **de la sémantique vers les types**, jamais reconstruire la sémantique depuis les noms de modules existants.

Chaque relation déclarée acquise doit avoir un théorème exact. Chaque objet Lean utilisé dans la preuve doit avoir une ligne sémantique. Toute hypothèse/conjecture ne peut servir qu'à prioriser des expériences ; elle doit disparaître complètement de la preuve finale.

Le but du prochain chantier Opus est de construire cette correspondance parfaite avant de prétendre à nouveau que le seul manque effectif est la propriété 33.