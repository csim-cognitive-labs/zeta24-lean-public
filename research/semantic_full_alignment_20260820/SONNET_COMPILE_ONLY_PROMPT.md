# SONNET — COMPILE ONLY — FULL NONTERMINAL SEMANTIC ALIGNMENT

```text
EXPECTED_HEAD_INITIAL = PROVIDED_BY_CALLER
MODE = COMPILE_ONLY
NO_NEW_SCIENCE = true
NO_NEW_HYPOTHESIS = true
NO_NEW_PRODUCER_SEARCH = true
NO_SEMANTIC_EDIT = true
NO_MATHEMATICAL_WEAKENING = true
```

## Mission unique

Compiler et certifier, dans cet ordre exact :

```text
RhGapCriterion.SemanticGrammarHierarchy
RhGapCriterion.SemanticPairAssemblyWindow
RhGapCriterion.SemanticFullAlignment
```

Les fichiers ont déjà été écrits. Tu ne recherches aucune nouvelle loi mathématique.

Le socle suivant est déjà certifié et ne doit pas être réimplémenté :

```text
SemanticMirrorPairPrimeWeld.lean
SemanticProofSpine.lean
SemanticScientificBoundary.lean
```

## Préflight

Le message d'exécution fournit `EXPECTED_HEAD_INITIAL`.

```bash
git switch main
git fetch --prune origin
git status --porcelain
git pull --ff-only origin main
git rev-parse HEAD
git rev-parse origin/main
git ls-remote origin refs/heads/main
```

Exiger :

```text
HEAD = origin/main = remote main = EXPECTED_HEAD_INITIAL
WORKTREE = clean
```

Sinon STOP. Aucun reset/rebase destructif.

## Autorité de sens

Lire uniquement afin de préserver le sens :

```text
docs/RH_STRATEGIE_SEMANTIQUE.md
docs/RH_STRATEGIE_SEMANTIQUE_ADDENDUM_20260820.md
docs/RH_STRATEGIE_MATHEMATIQUE.md
docs/RH_STRATEGIE_MATHEMATIQUE_ALIGNEMENT_20260820.md
docs/RH_SCIENTIFIC_BOUNDARY.md
CLAUDE.md
```

Le maître sémantique ne doit recevoir AUCUNE modification.

## Compilation directe — hiérarchie grammaticale

Compiler :

```text
RhGapCriterion.SemanticGrammarHierarchy
```

Préserver exactement les objets :

```text
RhGap.PatternFamilySignature
RhGap.PatternFamily
RhGap.patternFamilyAt
RhGap.MetaPatternView
RhGap.patternOccupationProfile
RhGap.primitiveFamilyOccupationProfile
RhGap.PrimeZeroSemanticHierarchyCoverage
```

et les théorèmes :

```text
RhGap.zero_prime_patternFamilyAt_eq
RhGap.zero_prime_metaPatternView_eq
RhGap.zero_prime_patternOccupationProfile_eq
RhGap.zero_prime_primitiveFamilyOccupationProfile_eq
RhGap.prime_history_determines_zero_multiplicity
RhGap.primeZeroSemanticHierarchyCoverage_holds
```

### Sens obligatoire

```text
PRIMITIVE_FAMILY = one gap/transition grammatical class
PATTERN_FAMILY = patterns sharing the same ORDERED primitive-family signature
PATTERN_FAMILY_IS_DISTINCT_SEMANTIC_LEVEL = true

META_PATTERN_CONTAINS =
  transition order
  + pattern order
  + pattern-family order
  + primitive-family order
  + block entry
  + block exit

GLOBAL_OCCUPATION_PROFILE = exact count on every initial segment [0,N)
ASYMPTOTIC_DENSITY_CLAIMED = false

ZERO_MULTIPLICITY_IS_DETERMINED_BY_PRIME_HISTORY = true
TERMINAL_CRITICALITY_USED = false
```

Si `PatternFamily` ou `MetaPatternView` demande une correction syntaxique/API, conserve exactement ce niveau d'information. Ne remplace pas `PatternFamily` par la primitive `family` historique.

## Compilation directe — fenêtre d'assemblage et pivot

Compiler :

```text
RhGapCriterion.SemanticPairAssemblyWindow
```

Préserver :

```text
LocalizedMirrorPairPrimeWeldCase.assemblyBlock
LocalizedMirrorPairPrimeWeldCase.assemblyGrammar
LocalizedMirrorPairPrimeWeldCase.assemblyPivotIndex
LocalizedMirrorPairPrimeWeldCase.assemblyPivot
LocalizedMirrorPairPrimeWeldCase.assemblyPivot_prime
LocalizedMirrorPairPrimeWeldCase.assemblyPivot_between
LocalizedMirrorPairPrimeWeldCase.assemblyPivot_unique
LocalizedMirrorPairPrimeWeldCase.alternatingAssembly_edges_iff_pivotSignWord
LocalizedMirrorPairPrimeWeldCase.alternatingAssembly_has_oddFloorPivot
LocalizedMirrorPairPrimeWeldCase.PairAssemblyWindowCoverage
LocalizedMirrorPairPrimeWeldCase.pairAssemblyWindowCoverage_holds
```

### Sens obligatoire

Deux objets différents doivent rester différents :

```text
MINIMAL_PAIR_DEFECT_CELL
    pStart = pair-sensitive prime column
    pLen = 1

ASSEMBLY_WINDOW
    same pStart
    pLen = 2
    central prime = p (pStart + 1)
```

Le pivot géométrique est inconditionnel :

```text
pivot is prime
left boundary < pivot < right boundary
pivot is unique prime strictly between those boundaries
```

Le pivot GRAMMATICAL/HARMONIQUE est conditionnel :

```text
IF edge n = tau51 AND edge n+1 = tau15
THEN sign word = [-1,+1,-1]
AND odd-floor support = [0,1,0]
```

Il est absolument interdit de transformer cette implication en :

```text
EVERY_PAIR_DEFECT_COLUMN_HAS_ALTERNATING_RETURN = true
```

Donc :

```text
UNIVERSAL_ALTERNATION_ASSUMED = false
ALTERNATING_PIVOT_IS_CONDITIONAL = true
```

## Compilation directe — alignement complet nonterminal

Compiler :

```text
RhGapCriterion.SemanticFullAlignment
```

Préserver exactement :

```text
RhGap.FullNonterminalSemanticAlignment
RhGap.fullNonterminalSemanticAlignment_holds
RhGap.fullNonterminalSemanticAlignment_exists
RhGap.FullNonterminalSemanticAlignment.orderedZeroTroubleIndex
RhGap.FullNonterminalSemanticAlignment.pairCouplingPrimeColumn
```

La structure doit conserver pour le MÊME `LocalizedMirrorPairPrimeWeldCase` :

```text
exact mirror rows + exact height collision
ordered zero-side collective trouble
pair-sensitive zero-prime RowContributionDefect
pair-specific capture.primeSide weld
collective prime-column bridge on the same column
LocalizedPartnershipCoverage
PrimeZeroSemanticHierarchyCoverage
PairAssemblyWindowCoverage
nonzero radial separation
```

Aucun de ces éléments ne peut être retiré pour faire compiler.

### Absences obligatoires

`FullNonterminalSemanticAlignment` NE DOIT PAS contenir :

```text
MirrorBranchCoincidence
¬ MirrorBranchCoincidence
Re rho = 1/2
RiemannHypothesis
```

Il NE DOIT PAS affirmer :

```text
trouble.gapIndex = pair prime column
trouble.gapIndex = left mirror row index
trouble.gapIndex = right mirror row index
the zero-gap witness is literally the adjacent edge between chosen mirror rows
```

Ces relations ne sont pas prouvées.

## Corrections autorisées

Tu peux corriger uniquement :

```text
syntax
namespace qualification
missing import
coercion
notation
implicit arguments
rewrite direction
arithmetic normalization of dependent indices
cast / HEq required by propositionally equal dependent indices
exact existing API theorem name/signature mismatch
```

Toute correction doit préserver le type mathématique et son sens.

Si compiler nécessite :

```text
new hypothesis
weaker theorem
removed field
changed definition of pattern family
changed meta-pattern content
universal alternation assumption
zero↔prime rank matching
terminal criticality premise
new axiom
```

alors STOP et rapporte l'erreur exacte.

## Interdictions absolues

```text
NO sorry
NO admit
NO axiom
NO conjecture in proof
NO new scientific lock
NO new terminal producer
NO work on MirrorBranchCoincidence
NO proof attempt of RH
NO modification of semantic documents
NO modification of mathematical documents
NO modification of CLAUDE.md
```

## Root import

`SemanticScientificBoundary` est déjà root-importé.

Seulement lorsque les TROIS nouveaux builds directs sont verts, ajoute au root :

```lean
import RhGapCriterion.SemanticFullAlignment
```

Ne root-importe pas séparément `SemanticGrammarHierarchy` ou `SemanticPairAssemblyWindow`, car `SemanticFullAlignment` les importe déjà.

Puis :

```bash
cd formalization/rh_gap_criterion
lake build
```

Ne pas utiliser `lake -j 8 build`.

## Audit axiomes

Obligatoire :

```text
SORRY = 0
ADMIT = 0
NEW_AXIOMS = none
ALLOWED_AXIOMS = propext, Classical.choice, Quot.sound
```

Audite au minimum :

```text
zero_prime_patternFamilyAt_eq
zero_prime_metaPatternView_eq
zero_prime_patternOccupationProfile_eq
prime_history_determines_zero_multiplicity
primeZeroSemanticHierarchyCoverage_holds

LocalizedMirrorPairPrimeWeldCase.assemblyPivot_unique
LocalizedMirrorPairPrimeWeldCase.alternatingAssembly_edges_iff_pivotSignWord
LocalizedMirrorPairPrimeWeldCase.alternatingAssembly_has_oddFloorPivot
LocalizedMirrorPairPrimeWeldCase.pairAssemblyWindowCoverage_holds

fullNonterminalSemanticAlignment_holds
fullNonterminalSemanticAlignment_exists
```

## Git

Si tout est vert :

```text
commit direct sur main
push origin main
HEAD = origin/main = remote main
WORKTREE = clean
```

Ne modifie aucun autre fichier hormis les trois modules ci-dessus et le root import, et seulement en cas de correction de compilation autorisée.

## Rapport final exact

```text
FULL_SEMANTIC_ALIGNMENT_COMPILE_ONLY_DONE = true|false
BRANCH = main
HEAD_INITIAL = <caller supplied sha>
HEAD_FINAL = <sha>
ORIGIN_MAIN_FINAL = <sha>
WORKTREE_FINAL = clean|dirty

SEMANTIC_GRAMMAR_HIERARCHY_DIRECT_BUILD = green|red
SEMANTIC_PAIR_ASSEMBLY_WINDOW_DIRECT_BUILD = green|red
SEMANTIC_FULL_ALIGNMENT_DIRECT_BUILD = green|red
ROOT_IMPORTED = true|false
FULL_BUILD = green|red
FULL_BUILD_JOBS = <actual>

SORRY = 0
ADMIT = 0
NEW_AXIOMS = none|<exact list>
ALLOWED_AXIOMS_ONLY = true|false

PATTERN_FAMILY_LEVEL = certified|failed
META_PATTERN_LEVEL = certified|failed
GLOBAL_OCCUPATION_PROFILES = certified|failed
ZERO_MULTIPLICITY_DETERMINATION = certified|failed
PAIR_ASSEMBLY_WINDOW = certified|failed
ASSEMBLY_PIVOT_GEOMETRY = certified|failed
ALTERNATING_PIVOT_IS_CONDITIONAL = true|false
FULL_NONTERMINAL_SEMANTIC_ALIGNMENT = certified|failed

PAIR_PRIME_GRAMMAR_WELD_PRESERVED = true|false
COLLECTIVE_PRIME_BRIDGE_PRESERVED = true|false
ZERO_PRIME_RANK_MATCHING_INTRODUCED = false
EXACT_ZERO_GAP_BETWEEN_CHOSEN_MIRROR_ROWS_PRODUCED = false
SCIENTIFIC_LOCK_PRODUCED = false
MIRROR_BRANCH_COINCIDENCE_ASSUMED = false
NEW_SCIENCE_ATTEMPTED = false
RIEMANN_HYPOTHESIS_PROVED = false
```

Arrête-toi après ce rapport.
